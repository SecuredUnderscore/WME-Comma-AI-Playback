// ==UserScript==
// @name         WME Comma AI Playback
// @namespace    https://github.com/SecuredUnderscore/WME-Comma-AI-Playback
// @version      2026.12.25.01
// @description  Plays back a public comma connect drive inside the Waze Map Editor: the camera video, the GPS track on the map, and a draggable playback bar.
// @author       ThatVictoriaGuy (Discord: Secured_)
// @match        https://www.waze.com/editor*
// @match        https://www.waze.com/*/editor*
// @match        https://beta.waze.com/editor*
// @match        https://beta.waze.com/*/editor*
// @grant        GM_xmlhttpRequest
// @grant        unsafeWindow
// @connect      api.comma.ai
// @connect      blob.core.windows.net
// @run-at       document-idle
// @license      MIT
// ==/UserScript==
 
/* global unsafeWindow, GM_xmlhttpRequest, GM_info, VideoDecoder, EncodedVideoChunk */
 
(function () {
  "use strict";
 
  // Under a userscript manager the SDK globals live on the page window, which
  // the GM sandbox exposes as `unsafeWindow`.
  const PAGE = typeof unsafeWindow !== "undefined" && unsafeWindow ? unsafeWindow : window;
 
  const SCRIPT_ID = "wme-comma-ai-playback";
  const SCRIPT_NAME = "WME Comma AI Playback";
  const SCRIPT_VERSION = typeof GM_info !== "undefined" && GM_info && GM_info.script ? GM_info.script.version : "";
  const LOG = "[WME Comma AI Playback]";
 
  // ---------------------------------------------------------------------------
  // Constants
  // ---------------------------------------------------------------------------
  const API = "https://api.comma.ai/v1";
  const SEGMENT_SECONDS = 60; // comma stores a drive as one-minute segments
  const FPS = 20; // every comma camera records 20 frames per second
 
  const CHUNK_BYTES = 4 * 1024 * 1024; // size of one ranged download
  const CHUNK_PARALLEL = 3; // ranged downloads running at once, per segment
  const SEGMENT_CACHE = 3; // downloaded segments kept in memory
  const FRAMES_AHEAD = 16; // frames in the decoder or decoded and waiting to be shown
  const SCRUB_DELAY_MS = 120; // while dragging, the video follows after this pause
  const COORDS_PARALLEL = 6; // GPS files fetched at once
  const GPS_GAP_SECONDS = 5; // a longer gap between fixes breaks the track line
  const MAP_UPDATE_MS = 100; // the car marker moves at most this often
  const MAP_CENTER_MS = 250; // the map is re-centred at most this often
  const FOLLOW_MARGIN = 0.25; // re-centre when the car is this close to the edge
 
  const LAYER_NAME = "wme_comma_ai_playback";
  const STORE_KEY = "wme-comma-ai-playback";
  const BAR_ABOVE_MAP_BOTTOM = 28; // keeps the bar clear of the editor's map footer
  const LOAD_ZOOM = 17; // a drive opens at this zoom when the map is zoomed out further than LOAD_ZOOM_BELOW
  const LOAD_ZOOM_BELOW = 16;
 
  // `list` is the key in the comma `/files` answer. The first one is the default.
  const CAMERAS = [
    { id: "wide", label: "Wide road camera", list: "ecameras", format: "hevc" },
    { id: "road", label: "Road camera", list: "cameras", format: "hevc" },
    { id: "driver", label: "Driver camera", list: "dcameras", format: "hevc" },
    { id: "qroad", label: "Road camera (low resolution)", list: "qcameras", format: "h264ts" },
  ];
 
  // ---------------------------------------------------------------------------
  // State
  // ---------------------------------------------------------------------------
  let sdk = null;
  let drive = null; // the loaded drive, see loadDrive()
  let loadToken = 0; // cancels a load that was replaced by a newer one
  let settings = { follow: true, panel: null };
 
  const play = { time: 0, videoTime: 0, playing: false, last: 0, raf: 0 };
  const ui = {};
 
  // ---------------------------------------------------------------------------
  // Small helpers
  // ---------------------------------------------------------------------------
  function el(tag, props, children) {
    const node = document.createElement(tag);
    for (const [k, v] of Object.entries(props || {})) {
      if (k === "text") node.textContent = v;
      else if (k === "class") node.className = v;
      else if (k === "style") node.style.cssText = v;
      else if (k.startsWith("on")) node.addEventListener(k.slice(2), v);
      else if (k in node) node[k] = v;
      else node.setAttribute(k, v);
    }
    for (const c of [].concat(children || [])) node.append(c);
    return node;
  }
 
  function clock(seconds) {
    const s = Math.max(0, Math.floor(seconds));
    const h = Math.floor(s / 3600);
    const m = Math.floor((s % 3600) / 60);
    const ss = String(s % 60).padStart(2, "0");
    return h ? `${h}:${String(m).padStart(2, "0")}:${ss}` : `${m}:${ss}`;
  }
 
  function loadSettings() {
    try {
      const saved = JSON.parse(localStorage.getItem(STORE_KEY) || "{}");
      if (typeof saved.follow === "boolean") settings.follow = saved.follow;
      if (saved.panel && typeof saved.panel === "object") settings.panel = saved.panel;
    } catch (e) {}
  }
 
  function saveSettings() {
    try {
      localStorage.setItem(STORE_KEY, JSON.stringify(settings));
    } catch (e) {}
  }
 
  // ---------------------------------------------------------------------------
  // Network. The editor's Content Security Policy does not allow the page to
  // contact comma, so every request goes through the userscript manager.
  // ---------------------------------------------------------------------------
  function abortError() {
    const e = new Error("Aborted");
    e.name = "AbortError";
    return e;
  }
 
  function httpError(status, what) {
    const e = new Error(`${what}: comma answered ${status}`);
    e.status = status;
    return e;
  }
 
  function gmFetch(url, { responseType = "text", headers = {}, signal } = {}) {
    return new Promise((resolve, reject) => {
      if (signal && signal.aborted) return reject(abortError());
      const req = GM_xmlhttpRequest({
        method: "GET",
        url,
        headers,
        responseType,
        anonymous: true, // public links only: never send the user's comma session
        onload: (r) => resolve({ status: r.status, headers: r.responseHeaders || "", body: r.response }),
        onerror: () => reject(new Error("Network error")),
        ontimeout: () => reject(new Error("The request timed out")),
        onabort: () => reject(abortError()),
      });
      if (signal) {
        signal.addEventListener(
          "abort",
          () => {
            try {
              req.abort();
            } catch (e) {}
            reject(abortError());
          },
          { once: true }
        );
      }
    });
  }
 
  async function getJson(url, what) {
    const r = await gmFetch(url);
    if (r.status !== 200) throw httpError(r.status, what);
    return JSON.parse(r.body);
  }
 
  // ---------------------------------------------------------------------------
  // comma connect
  // ---------------------------------------------------------------------------
 
  // Finds "<dongle id>/<route id>" (or "<dongle id>|<route id>") anywhere in the
  // pasted text, with the optional "/<start second>/<end second>" that connect
  // adds when part of a drive is selected.
  function parseLink(text) {
    let s = String(text || "").trim();
    try {
      s = decodeURIComponent(s);
    } catch (e) {}
    const m = /(?:^|[^0-9a-f])([0-9a-f]{16})[|/]([0-9a-f]{8}--[0-9a-f]{10}|\d{4}-\d{2}-\d{2}--\d{2}-\d{2}-\d{2})(?:\/(\d+)(?:\/\d+)?)?/i.exec(s);
    if (!m) return null;
    return { dongle: m[1].toLowerCase(), route: m[2], start: m[3] ? Number(m[3]) : 0 };
  }
 
  function listFiles(answer) {
    const files = {};
    for (const cam of CAMERAS) {
      const bySegment = new Map();
      for (const url of answer[cam.list] || []) {
        const m = /\/(\d+)\/[a-z]+\.(?:hevc|ts)(?:\?|$)/.exec(url || "");
        if (m) bySegment.set(Number(m[1]), url);
      }
      files[cam.id] = bySegment;
    }
    return files;
  }
 
  async function fetchCoords(baseUrl, segments) {
    const points = [];
    let next = 0;
    const worker = async () => {
      while (next < segments) {
        const seg = next++;
        try {
          const r = await gmFetch(`${baseUrl}/${seg}/coords.json`);
          if (r.status !== 200) continue; // a segment with no GPS fix has no file
          for (const p of JSON.parse(r.body)) {
            if (Number.isFinite(p.t) && Number.isFinite(p.lat) && Number.isFinite(p.lng)) points.push(p);
          }
        } catch (e) {}
      }
    };
    await Promise.all(Array.from({ length: COORDS_PARALLEL }, worker));
    points.sort((a, b) => a.t - b.t);
    return points;
  }
 
  function bearing(lat1, lon1, lat2, lon2) {
    const rad = Math.PI / 180;
    const y = Math.sin((lon2 - lon1) * rad) * Math.cos(lat2 * rad);
    const x = Math.cos(lat1 * rad) * Math.sin(lat2 * rad) - Math.sin(lat1 * rad) * Math.cos(lat2 * rad) * Math.cos((lon2 - lon1) * rad);
    return (Math.atan2(y, x) / rad + 360) % 360;
  }
 
  // Gives every GPS point the direction of travel. A point where the car has
  // not moved keeps the direction of the point before it.
  function addHeadings(points) {
    let last = null;
    for (let i = 0; i < points.length; i++) {
      const a = points[i];
      const b = points[i + 1];
      if (b && (Math.abs(b.lat - a.lat) > 1e-5 || Math.abs(b.lng - a.lng) > 1e-5)) last = bearing(a.lat, a.lng, b.lat, b.lng);
      a.heading = last;
    }
    const first = points.find((p) => p.heading !== null);
    for (const p of points) {
      if (p.heading !== null) break;
      p.heading = first ? first.heading : 0;
    }
  }
 
  // ---------------------------------------------------------------------------
  // Video bitstreams
  // ---------------------------------------------------------------------------
 
  // Builds the WebCodecs codec string from the start of an HEVC sequence
  // parameter set. `at` is the first byte of the NAL unit header.
  function hevcCodec(buf, at, end) {
    const r = [];
    let zeros = 0;
    for (let i = at + 2; i < end && r.length < 13; i++) {
      const v = buf[i];
      if (zeros >= 2 && v === 3) {
        zeros = 0; // emulation prevention byte
        continue;
      }
      zeros = v === 0 ? zeros + 1 : 0;
      r.push(v);
    }
    if (r.length < 13) return null;
    const space = ["", "A", "B", "C"][r[1] >> 6];
    const tier = (r[1] >> 5) & 1 ? "H" : "L";
    const profile = r[1] & 0x1f;
    let compat = ((r[2] << 24) | (r[3] << 16) | (r[4] << 8) | r[5]) >>> 0;
    let reversed = 0;
    for (let i = 0; i < 32; i++) {
      reversed = ((reversed << 1) | (compat & 1)) >>> 0;
      compat >>>= 1;
    }
    const constraints = r.slice(6, 12);
    while (constraints.length && constraints[constraints.length - 1] === 0) constraints.pop();
    return `hev1.${space}${profile}.${reversed.toString(16).toUpperCase()}.${tier}${r[12]}` + constraints.map((c) => "." + c.toString(16).toUpperCase()).join("");
  }
 
  // The parameter set NAL units at the start of a frame. comma writes them only
  // at the start of a file, and a decoder that starts on a later key frame
  // needs them first.
  function parameterSets(buf, from, to, hevc) {
    let start = -1;
    for (let i = from; i + 4 < to; i++) {
      if (buf[i] !== 0 || buf[i + 1] !== 0 || buf[i + 2] !== 1) continue;
      const type = hevc ? (buf[i + 3] >> 1) & 0x3f : buf[i + 3] & 0x1f;
      const isSet = hevc ? type >= 32 && type <= 34 : type === 7 || type === 8;
      const at = i > from && buf[i - 1] === 0 ? i - 1 : i;
      if (isSet) {
        if (start < 0) start = at;
      } else if (start >= 0) {
        return buf.slice(start, at);
      } else if (hevc ? type < 32 : type === 1 || type === 5) {
        break; // picture data with no parameter sets before it
      }
      i += 2;
    }
    return new Uint8Array(0);
  }
 
  function hex2(v) {
    return v.toString(16).padStart(2, "0");
  }
 
  // Takes the H.264 video out of an MPEG transport stream (qcamera.ts). Each
  // PES packet holds one frame. Returns the frames packed into one buffer.
  function demuxTs(ts) {
    const out = new Uint8Array(ts.length);
    const bounds = [];
    let w = 0;
    let pid = -1;
    let p = 0;
    while (p + 188 <= ts.length) {
      if (ts[p] !== 0x47) {
        p++; // lost sync: look for the next packet start
        continue;
      }
      const end = p + 188;
      const start = ts[p + 1] & 0x40;
      const id = ((ts[p + 1] & 0x1f) << 8) | ts[p + 2];
      const adaptation = (ts[p + 3] >> 4) & 3;
      let q = p + 4;
      if (adaptation & 2) q += 1 + ts[p + 4];
      p = end;
      if (!(adaptation & 1) || q >= end) continue;
      if (start) {
        const pes = q + 9 <= end && ts[q] === 0 && ts[q + 1] === 0 && ts[q + 2] === 1;
        if (pid < 0 && pes && (ts[q + 3] & 0xf0) === 0xe0) pid = id;
        if (id !== pid || !pes) continue;
        bounds.push(w);
        q += 9 + ts[q + 8];
      } else if (id !== pid || !bounds.length) {
        continue;
      }
      if (q < end) {
        out.set(ts.subarray(q, end), w);
        w += end - q;
      }
    }
    if (bounds.length) bounds.push(w);
 
    // A frame is a key frame when its first slice is an IDR slice.
    const key = [];
    let codec = null;
    for (let f = 0; f + 1 < bounds.length; f++) {
      let isKey = false;
      for (let i = bounds[f]; i + 4 < bounds[f + 1]; i++) {
        if (out[i] !== 0 || out[i + 1] !== 0 || out[i + 2] !== 1) continue;
        const type = out[i + 3] & 0x1f;
        if (type === 7 && !codec && i + 7 < bounds[f + 1]) codec = `avc1.${hex2(out[i + 4])}${hex2(out[i + 5])}${hex2(out[i + 6])}`;
        if (type === 1 || type === 5) {
          isKey = type === 5;
          break;
        }
        i += 3;
      }
      key.push(isKey);
    }
    const header = bounds.length > 1 ? parameterSets(out, bounds[0], bounds[1], false) : new Uint8Array(0);
    return { buf: out.subarray(0, w), bounds, key, codec, header };
  }
 
  // One camera file for one minute of the drive. It downloads itself in ranged
  // pieces and lists the frames it holds as the data arrives, so playback can
  // start before the download ends.
  class Segment {
    constructor(camera, index, url) {
      this.camera = camera;
      this.index = index;
      this.url = url;
      this.buf = null;
      this.total = 0;
      this.loaded = 0;
      this.bounds = []; // frame i is buf[bounds[i] .. bounds[i + 1]]
      this.key = []; // one entry per complete frame
      this.codec = null;
      this.header = null; // parameter sets, see parameterSets()
      this.complete = false;
      this.error = null;
      this.status = 0;
      this.used = 0;
      this.ctrl = new AbortController();
      // HEVC frame scan
      this.scan = 0;
      this.seenSlice = false;
      this.openKey = false;
      this.spsAt = -1;
      this.load().catch((e) => {
        this.ctrl.abort();
        if (e.name === "AbortError") return;
        this.error = e.message;
        this.status = e.status || 0;
        console.warn(LOG, `segment ${index} of ${camera.id} failed:`, e.message);
      });
    }
 
    get count() {
      return this.key.length;
    }
 
    get progress() {
      return this.total ? this.loaded / this.total : 0;
    }
 
    frame(i) {
      return this.buf.subarray(this.bounds[i], this.bounds[i + 1]);
    }
 
    // Frame i with the parameter sets in front, for the first frame given to a
    // newly set up decoder.
    frameWithHeader(i) {
      const frame = this.frame(i);
      if (i === 0 || !this.header || !this.header.length) return frame;
      const data = new Uint8Array(this.header.length + frame.length);
      data.set(this.header, 0);
      data.set(frame, this.header.length);
      return data;
    }
 
    // The newest key frame at or before frame i, or -1.
    keyBefore(i) {
      for (let k = Math.min(i, this.count - 1); k >= 0; k--) if (this.key[k]) return k;
      return -1;
    }
 
    abort() {
      this.ctrl.abort();
    }
 
    range(from, to) {
      return gmFetch(this.url, { responseType: "arraybuffer", headers: { Range: `bytes=${from}-${to}` }, signal: this.ctrl.signal });
    }
 
    async load() {
      const what = "Video download";
      const first = await this.range(0, CHUNK_BYTES - 1);
      if (first.status !== 200 && first.status !== 206) throw httpError(first.status, what);
      const head = new Uint8Array(first.body);
      const m = /content-range:\s*bytes\s+\d+-\d+\/(\d+)/i.exec(first.headers);
 
      if (first.status === 200 || !m) {
        // The server sent the whole file, or did not say how long it is.
        let all = head;
        if (first.status === 206) {
          const r = await gmFetch(this.url, { responseType: "arraybuffer", signal: this.ctrl.signal });
          if (r.status !== 200) throw httpError(r.status, what);
          all = new Uint8Array(r.body);
        }
        this.total = this.loaded = all.length;
        this.buf = all;
      } else {
        this.total = Number(m[1]);
        this.buf = new Uint8Array(this.total);
        this.buf.set(head.subarray(0, this.total), 0);
        this.loaded = Math.min(head.length, this.total);
        const chunks = Math.ceil(this.total / CHUNK_BYTES);
        const done = new Array(chunks).fill(false);
        done[0] = true;
        let whole = 1; // chunks received without a gap, from the start
        this.scanHevc(Math.min(this.total, CHUNK_BYTES));
        let next = 1;
        const worker = async () => {
          while (next < chunks) {
            const c = next++;
            const from = c * CHUNK_BYTES;
            const to = Math.min(this.total, from + CHUNK_BYTES) - 1;
            const r = await this.range(from, to);
            if (r.status !== 206) throw httpError(r.status, what);
            const part = new Uint8Array(r.body);
            if (part.length !== to - from + 1) throw new Error("Video download: a piece came back with the wrong size");
            this.buf.set(part, from);
            this.loaded += part.length;
            done[c] = true;
            while (whole < chunks && done[whole]) whole++;
            this.scanHevc(Math.min(this.total, whole * CHUNK_BYTES));
          }
        };
        await Promise.all(Array.from({ length: CHUNK_PARALLEL }, worker));
      }
 
      if (this.camera.format === "h264ts") {
        const video = demuxTs(this.buf);
        this.buf = video.buf;
        this.bounds = video.bounds;
        this.key = video.key;
        this.codec = video.codec;
        this.header = video.header;
      } else {
        this.scanHevc(this.total);
        if (this.seenSlice) {
          this.bounds.push(this.total);
          this.key.push(this.openKey);
        }
      }
      if (!this.count || !this.codec) throw new Error("No video frames were found in this file");
      this.complete = true;
    }
 
    // Looks through buf[scan .. end) for NAL units and records where each frame
    // (access unit) starts. Raw .hevc files are an Annex B byte stream.
    scanHevc(end) {
      if (this.camera.format !== "hevc") return;
      const b = this.buf;
      const limit = end - 6;
      let i = this.scan;
      while (i <= limit) {
        const c = b[i + 2];
        if (c > 1) {
          i += 3;
        } else if (c === 0) {
          i += 1;
        } else if (b[i] !== 0 || b[i + 1] !== 0) {
          i += 3;
        } else {
          const type = (b[i + 3] >> 1) & 0x3f;
          const at = i > 0 && b[i - 1] === 0 ? i - 1 : i; // include a four-byte start code
          const slice = type < 32;
          let startsFrame;
          if (slice) {
            startsFrame = (b[i + 5] & 0x80) !== 0; // first_slice_segment_in_pic_flag
          } else {
            startsFrame = (type >= 32 && type <= 35) || type === 39 || (type >= 41 && type <= 44) || (type >= 48 && type <= 55);
            if (type === 33 && this.spsAt < 0) this.spsAt = i + 3;
          }
          if (!this.bounds.length) {
            this.bounds.push(at);
          } else if (this.seenSlice && startsFrame) {
            this.bounds.push(at);
            this.key.push(this.openKey);
            this.seenSlice = false;
            this.openKey = false;
          }
          if (slice) {
            this.seenSlice = true;
            if (type >= 16 && type <= 23) this.openKey = true;
          }
          i += 3;
        }
      }
      this.scan = Math.max(this.scan, i);
      if (!this.codec && this.spsAt >= 0 && end >= this.spsAt + 32) this.codec = hevcCodec(b, this.spsAt, end);
      if (!this.header && this.bounds.length > 1) this.header = parameterSets(b, this.bounds[0], this.bounds[1], true);
    }
  }
 
  // ---------------------------------------------------------------------------
  // Video player: decodes frames with WebCodecs and draws them on the canvas.
  // ---------------------------------------------------------------------------
  const video = {
    camera: CAMERAS[0],
    segments: new Map(),
    support: new Map(), // codec string -> true, false, or "checking"
    decoder: null,
    active: false, // a chain of frames is being decoded
    generation: 0,
    stamp: 0,
    pending: new Map(), // chunk timestamp -> which frame it is
    ready: [], // decoded frames waiting for their time, in order
    feed: { seg: 0, idx: 0 }, // the next frame to hand to the decoder
    first: { seg: 0, idx: 0 }, // the key frame the chain started on
    shown: null, // the frame on the canvas
    fresh: false,
    flushed: false,
    failure: null,
    refreshedAt: 0,
    refreshing: false,
    useCount: 0,
  };
 
  function compare(a, b) {
    return a.seg - b.seg || a.idx - b.idx;
  }
 
  function dropFrames() {
    for (const f of video.ready) f.frame.close();
    video.ready.length = 0;
    video.pending.clear();
  }
 
  function stopChain() {
    video.active = false;
    video.generation++;
    dropFrames();
    if (video.decoder && video.decoder.state === "configured") {
      try {
        video.decoder.reset();
      } catch (e) {}
    }
  }
 
  function resetVideo() {
    stopChain();
    if (video.decoder && video.decoder.state !== "closed") {
      try {
        video.decoder.close();
      } catch (e) {}
    }
    video.decoder = null;
    for (const s of video.segments.values()) s.abort();
    video.segments.clear();
    video.shown = null;
    video.failure = null;
    if (ui.canvas) ui.canvas.getContext("2d").clearRect(0, 0, ui.canvas.width, ui.canvas.height);
  }
 
  function getSegment(index, keep) {
    let s = video.segments.get(index);
    if (!s) {
      s = new Segment(video.camera, index, drive.files[video.camera.id].get(index));
      video.segments.set(index, s);
      // Stop downloads nobody is waiting for, and forget the oldest segments.
      const idle = [];
      for (const [i, other] of video.segments) {
        if (keep.includes(i)) continue;
        if (other.complete) idle.push(other);
        else {
          other.abort();
          video.segments.delete(i);
        }
      }
      idle.sort((a, b) => b.used - a.used);
      for (const old of idle.slice(Math.max(0, SEGMENT_CACHE - new Set(keep).size))) video.segments.delete(old.index);
    }
    s.used = ++video.useCount;
    return s;
  }
 
  function onFrame(frame) {
    const meta = video.pending.get(frame.timestamp);
    video.pending.delete(frame.timestamp);
    if (!meta || meta.generation !== video.generation) {
      frame.close();
      return;
    }
    video.ready.push({ seg: meta.seg, idx: meta.idx, frame });
  }
 
  function onDecodeError(e) {
    console.warn(LOG, "decoder error:", e);
    video.failure = `The video could not be decoded (${e.message || e.name}).`;
    video.active = false;
    dropFrames();
    video.decoder = null;
  }
 
  function startChain(codec, seg, idx) {
    stopChain();
    if (!video.decoder || video.decoder.state === "closed") video.decoder = new VideoDecoder({ output: onFrame, error: onDecodeError });
    video.decoder.configure({ codec, optimizeForLatency: true });
    video.active = true;
    video.fresh = true; // the decoder has seen no parameter sets yet
    video.flushed = false;
    video.feed = { seg, idx };
    video.first = { seg, idx };
    video.shown = null;
  }
 
  // True when the chain being decoded cannot reach the wanted frame, or would
  // take longer to reach it than starting again from a key frame.
  function needsNewChain(want, s) {
    if (!video.active) return true;
    if (compare(want, video.shown || video.first) < 0) return true;
    const feed = video.feed;
    if (want.seg !== feed.seg) return want.seg > feed.seg;
    if (want.idx < feed.idx || want.idx >= s.count) return false;
    return s.keyBefore(want.idx) > feed.idx;
  }
 
  function feedDecoder() {
    const files = drive.files[video.camera.id];
    while (video.active && video.ready.length + video.pending.size < FRAMES_AHEAD) {
      const feed = video.feed;
      const s = video.segments.get(feed.seg);
      if (!s || s.error) return;
      if (feed.idx >= s.count) {
        if (!s.complete) return;
        const following = feed.seg + 1;
        if (following < drive.segments && files.has(following)) {
          const next = video.segments.get(following);
          if (!next) return; // not asked for yet; update() does that
          video.feed = { seg: following, idx: 0 };
          continue;
        }
        if (!video.flushed) {
          // Nothing follows: make the decoder give back the frames it holds.
          video.flushed = true;
          video.decoder.flush().catch(() => {});
        }
        return;
      }
      const stamp = ++video.stamp;
      video.pending.set(stamp, { generation: video.generation, seg: feed.seg, idx: feed.idx });
      const data = video.fresh ? s.frameWithHeader(feed.idx) : s.frame(feed.idx);
      video.fresh = false;
      video.decoder.decode(new EncodedVideoChunk({ type: s.key[feed.idx] ? "key" : "delta", timestamp: stamp, data }));
      feed.idx++;
    }
  }
 
  function showFrames(want) {
    let best = null;
    while (video.ready.length && compare(video.ready[0], want) <= 0) {
      if (best) best.frame.close();
      best = video.ready.shift();
    }
    if (!best) return;
    const f = best.frame;
    const c = ui.canvas;
    if (c.width !== f.displayWidth || c.height !== f.displayHeight) {
      c.width = f.displayWidth;
      c.height = f.displayHeight;
    }
    c.getContext("2d").drawImage(f, 0, 0, c.width, c.height);
    f.close();
    video.shown = { seg: best.seg, idx: best.idx };
  }
 
  async function refreshFiles() {
    video.refreshing = true;
    video.refreshedAt = Date.now();
    try {
      const fresh = listFiles(await getJson(`${drive.api}/files`, "File list"));
      if (drive) drive.files = fresh;
    } catch (e) {
      console.warn(LOG, "could not refresh the file links:", e.message);
    }
    for (const [i, s] of video.segments) if (s.error) video.segments.delete(i);
    video.refreshing = false;
  }
 
  // Brings the canvas to drive time `t`. Returns { state, text }:
  //   "ok"        the frame for t is on the canvas
  //   "buffering" it is not there yet (the clock waits for it)
  //   "none"      there is no video for this part of the drive
  //   "error"     the video cannot be shown
  function updateVideo(t) {
    const cam = video.camera;
    const files = drive.files[cam.id];
    const seg = Math.min(Math.floor(t / SEGMENT_SECONDS), drive.segments - 1);
    if (!files.has(seg)) {
      if (video.active) stopChain();
      return { state: "none", text: files.size ? "This camera was not uploaded for this minute of the drive." : "This camera was not uploaded for this drive." };
    }
    if (typeof VideoDecoder === "undefined") return { state: "error", text: "This browser has no video decoder (WebCodecs) for userscripts to use." };
    if (video.failure) return { state: "error", text: video.failure };
    if (video.refreshing) return { state: "buffering", text: "Getting new download links…" };
 
    const following = seg + 1 < drive.segments && files.has(seg + 1) ? seg + 1 : -1;
    const keep = [seg, video.active ? video.feed.seg : seg];
    const s = getSegment(seg, keep);
    if (s.error) {
      // The download links stop working after about an hour. Ask for new ones once.
      if (s.status === 403 && Date.now() - video.refreshedAt > 60000) {
        refreshFiles();
        return { state: "buffering", text: "Getting new download links…" };
      }
      return { state: "error", text: s.error };
    }
    if (s.complete && following >= 0) getSegment(following, keep.concat(following));
 
    let idx = Math.floor((t - seg * SEGMENT_SECONDS) * FPS + 1e-6);
    if (s.complete) idx = Math.min(idx, s.count - 1);
    const want = { seg, idx };
 
    if (s.codec) {
      const support = video.support.get(s.codec);
      if (support === undefined) {
        video.support.set(s.codec, "checking");
        VideoDecoder.isConfigSupported({ codec: s.codec, optimizeForLatency: true }).then(
          (r) => video.support.set(s.codec, !!r.supported),
          () => video.support.set(s.codec, false)
        );
      }
      if (video.support.get(s.codec) === false) {
        const kind = cam.format === "hevc" ? "HEVC" : "H.264";
        return { state: "error", text: `This browser cannot decode ${kind} video (${s.codec}).` + (cam.format === "hevc" ? " Try the low resolution road camera." : "") };
      }
      if (video.support.get(s.codec) === true) {
        if (needsNewChain(want, s) && idx < s.count) {
          const k = s.keyBefore(idx);
          if (k < 0) return { state: "error", text: "This video does not start with a key frame." };
          try {
            startChain(s.codec, seg, k);
          } catch (e) {
            onDecodeError(e);
            return { state: "error", text: video.failure };
          }
        }
        try {
          feedDecoder();
        } catch (e) {
          onDecodeError(e);
          return { state: "error", text: video.failure };
        }
        showFrames(want);
      }
    }
 
    if (video.shown && compare(video.shown, want) === 0) return { state: "ok", text: "" };
    const waitingForData = !s.complete && idx >= s.count;
    return { state: "buffering", text: waitingForData ? `Loading video… ${Math.round(s.progress * 100)}%` : "Loading video…" };
  }
 
  // ---------------------------------------------------------------------------
  // Map: the GPS track and the car marker, on an SDK layer.
  // ---------------------------------------------------------------------------
  const CAR_ICON =
    "data:image/svg+xml;base64," +
    btoa(
      '<svg xmlns="http://www.w3.org/2000/svg" width="32" height="32" viewBox="0 0 32 32">' +
        '<circle cx="16" cy="16" r="13" fill="#ffffff" stroke="#0b57d0" stroke-width="2.5"/>' +
        '<path d="M16 6.5 L23 22 L16 18.5 L9 22 Z" fill="#0b57d0"/></svg>'
    );
 
  const map = { ready: false, busy: false, queue: Promise.resolve(), carAt: 0, centredAt: 0, lastKey: "", recentre: false };
 
  // The SDK is used in its async mode, where every call returns a promise. Map
  // changes run one after another, in the order they were asked for.
  function mapOp(what, fn) {
    map.queue = map.queue.then(fn).catch((e) => console.warn(LOG, `${what} failed:`, e));
    return map.queue;
  }
 
  async function setupLayer() {
    try {
      await sdk.Map.addLayer({
        layerName: LAYER_NAME,
        styleContext: {
          heading: ({ feature }) => (feature && feature.properties && Number(feature.properties.heading)) || 0,
        },
        styleRules: [
          {
            predicate: (properties) => properties.kind === "track",
            style: { strokeColor: "#0b57d0", strokeWidth: 5, strokeOpacity: 0.7, strokeLinecap: "round", fill: false },
          },
          {
            predicate: (properties) => properties.kind === "car",
            style: { externalGraphic: CAR_ICON, graphicWidth: 32, graphicHeight: 32, graphicOpacity: 1, rotation: "${heading}", fillOpacity: 1 },
          },
        ],
      });
      map.ready = true;
    } catch (e) {
      console.error(LOG, "could not add the map layer:", e);
    }
  }
 
  function clearMap() {
    if (!map.ready) return;
    mapOp("clearing the map layer", async () => {
      map.lastKey = "";
      await sdk.Map.removeAllFeaturesFromLayer({ layerName: LAYER_NAME });
    });
  }
 
  function drawTrack(points) {
    if (!map.ready) return;
    const features = [];
    let run = [];
    const close = () => {
      if (run.length > 1) {
        features.push({ id: `track_${features.length}`, type: "Feature", geometry: { type: "LineString", coordinates: run }, properties: { kind: "track" } });
      }
      run = [];
    };
    for (let i = 0; i < points.length; i++) {
      if (i && points[i].t - points[i - 1].t > GPS_GAP_SECONDS) close();
      run.push([points[i].lng, points[i].lat]);
    }
    close();
    mapOp("drawing the track", () => sdk.Map.addFeaturesToLayer({ layerName: LAYER_NAME, features }));
  }
 
  // Where the car was at drive time t, or null when the drive has no GPS.
  function positionAt(t) {
    const pts = drive.coords;
    if (!pts.length) return null;
    let lo = 0;
    let hi = pts.length - 1;
    if (t <= pts[0].t) return { lon: pts[0].lng, lat: pts[0].lat, heading: pts[0].heading };
    while (lo < hi) {
      const mid = (lo + hi + 1) >> 1;
      if (pts[mid].t <= t) lo = mid;
      else hi = mid - 1;
    }
    const a = pts[lo];
    const b = pts[lo + 1];
    if (!b || b.t - a.t > GPS_GAP_SECONDS) return { lon: a.lng, lat: a.lat, heading: a.heading };
    const f = (t - a.t) / (b.t - a.t);
    return { lon: a.lng + (b.lng - a.lng) * f, lat: a.lat + (b.lat - a.lat) * f, heading: a.heading };
  }
 
  function updateMap(t, now) {
    if (!map.ready || map.busy || now - map.carAt < MAP_UPDATE_MS) return;
    const pos = positionAt(t);
    if (!pos) return;
    const key = `${pos.lon.toFixed(7)},${pos.lat.toFixed(7)},${Math.round(pos.heading)}`;
    // The map only follows a car that moved, so it can be panned freely while
    // playback is paused. Ticking the follow box asks for one re-centre.
    if (key === map.lastKey && !map.recentre) return;
    map.carAt = now;
    map.busy = true;
    mapOp("moving the car marker", async () => {
      if (key !== map.lastKey) {
        if (map.lastKey) {
          try {
            await sdk.Map.removeFeatureFromLayer({ layerName: LAYER_NAME, featureId: "car" });
          } catch (e) {}
        }
        await sdk.Map.addFeatureToLayer({
          layerName: LAYER_NAME,
          feature: { id: "car", type: "Feature", geometry: { type: "Point", coordinates: [pos.lon, pos.lat] }, properties: { kind: "car", heading: Math.round(pos.heading) } },
        });
        map.lastKey = key;
      }
      if (settings.follow && now - map.centredAt >= MAP_CENTER_MS) {
        map.recentre = false;
        const [left, bottom, right, top] = await sdk.Map.getMapExtent();
        const mx = (right - left) * FOLLOW_MARGIN;
        const my = (top - bottom) * FOLLOW_MARGIN;
        if (pos.lon < left + mx || pos.lon > right - mx || pos.lat < bottom + my || pos.lat > top - my) {
          map.centredAt = now;
          await sdk.Map.setMapCenter({ lonLat: { lon: pos.lon, lat: pos.lat } });
        }
      }
    }).finally(() => (map.busy = false));
  }
 
  // ---------------------------------------------------------------------------
  // Playback clock
  // ---------------------------------------------------------------------------
  function setPlaying(on) {
    if (on && drive && play.time >= drive.duration) seek(0);
    play.playing = !!on && !!drive;
    ui.playButton.textContent = play.playing ? "❚❚" : "▶";
    ui.playButton.title = play.playing ? "Pause" : "Play";
  }
 
  function seek(t) {
    if (!drive) return;
    play.time = play.videoTime = Math.max(0, Math.min(drive.duration, t));
    video.failure = null; // a new position is a new try
    map.carAt = 0;
  }
 
  function tick(now) {
    if (!drive) return;
    play.raf = requestAnimationFrame(tick);
    const dt = Math.min(0.1, Math.max(0, (now - play.last) / 1000));
    play.last = now;
 
    const advancing = play.playing && !ui.dragging;
    let t = play.time;
    if (advancing) t = Math.min(drive.duration, t + dt);
 
    const status = updateVideo(ui.dragging ? play.videoTime : t);
    // While the next frame is not ready the clock waits, so video and GPS stay together.
    if (advancing && status.state === "buffering") t = play.time;
    play.time = t;
    if (!ui.dragging) play.videoTime = t;
 
    // The real length of the drive is known once its last minute is downloaded.
    const last = video.segments.get(drive.segments - 1);
    if (last && last.complete) {
      const exact = (drive.segments - 1) * SEGMENT_SECONDS + last.count / FPS;
      if (Math.abs(exact - drive.duration) > 0.01) {
        drive.duration = exact;
        ui.slider.max = String(exact);
        play.time = Math.min(play.time, exact);
      }
    }
    if (play.playing && play.time >= drive.duration) setPlaying(false);
 
    updateMap(play.time, now);
    renderPlayback(status, now);
  }
 
  // ---------------------------------------------------------------------------
  // User interface
  // ---------------------------------------------------------------------------
  // ==UI KIT 1== Copied from WME-Script-Studio/templates/ui-kit.js. Edit it there, not here.
  // `prefix` starts every class name, so scripts running side by side cannot restyle each other.
  function createUiKit(prefix) {
    const c = (name) => `${prefix}-${name}`;

    const CSS = `
      .${c("ui")} {
        --text: var(--content_default, #202124); --muted: var(--content_p2, #55595e);
        --border: var(--hairline, #d5d7db); --surface: var(--background_default, #ffffff);
        --subtle: var(--background_variant, #f2f4f7); --hover: var(--surface_variant, #e8eaed);
        --accent: var(--primary_variant, #0075e3); --go: var(--safe_variant, #118742);
        --danger: var(--alarming_variant, #e42828); --on: var(--on_primary, #ffffff);
        font-size: 12px; line-height: 1.4; color: var(--text);
      }
      .${c("tabpane")} { padding: 6px 4px 40px; }
      .${c("ui")} h2 { font-family: inherit; letter-spacing: normal; font-size: 15px; font-weight: 700; line-height: 1.4; margin: 0 0 8px; padding: 0 !important; color: var(--text); }
      .${c("ui")} h2 span { font-size: 13px; font-weight: 400; margin-left: 6px; color: var(--muted); }
      .${c("ui")} h3 { font-family: inherit; font-size: 11px; font-weight: 700; line-height: 1.4; text-transform: uppercase; letter-spacing: .04em; color: var(--muted); margin: 0 0 8px; padding: 0 !important; }

      .${c("tabs")} { display: flex; gap: 4px; margin-bottom: 10px; border-bottom: 1px solid var(--border); }
      .${c("tab")} { flex: 1; font: inherit; font-weight: 600; text-align: center; cursor: pointer; padding: 7px 4px; margin: 0 0 -1px;
        color: var(--muted); background: none; border: 1px solid transparent; border-radius: 6px 6px 0 0; }
      .${c("tab")}:hover { color: var(--text); }
      .${c("tab")}[aria-selected="true"] { color: var(--text); background: var(--surface); border-color: var(--border); border-bottom-color: var(--surface); }

      .${c("status")} { padding: 6px 8px; margin-bottom: 10px; border: 1px solid var(--border); border-radius: 5px; background: var(--subtle); overflow-wrap: anywhere; }
      .${c("status")}.${c("error")} { color: var(--danger); }
      .${c("section")} { padding: 10px; margin-bottom: 10px; border: 1px solid var(--border); border-radius: 6px; background: var(--surface); }
      .${c("help")} { font-size: 11px; color: var(--muted); }

      .${c("ui")} .${c("field")} { display: flex; flex-direction: column; margin: 0 0 8px; font: inherit; color: inherit; }
      .${c("field")} > span:first-child { font-weight: 600; margin-bottom: 3px; }
      .${c("field")} > input, .${c("field")} > select, .${c("field")} > textarea { width: 100%; height: auto; box-sizing: border-box; margin: 0; padding: 5px 7px;
        font: inherit; color: var(--text); background: var(--surface); border: 1px solid var(--border); border-radius: 4px; box-shadow: none; }
      .${c("field")} > input:focus, .${c("field")} > select:focus, .${c("field")} > textarea:focus { outline: none; border-color: var(--accent); }
      .${c("field")} > .${c("help")} { margin-top: 3px; }
      .${c("ui")} .${c("check")} { display: flex; align-items: center; gap: 7px; margin: 0; padding: 5px 4px; font: inherit; color: inherit; cursor: pointer; }
      .${c("check")} > input { width: auto; margin: 0; }

      .${c("buttons")} { display: flex; flex-wrap: wrap; align-items: center; gap: 6px; }
      .${c("button")} { margin: 0; padding: 6px 12px; font: inherit; font-weight: 600; cursor: pointer;
        color: var(--on); background: var(--accent); border: 1px solid transparent; border-radius: 5px; }
      .${c("button")}.${c("go")} { background: var(--go); }
      .${c("button")}.${c("danger")} { background: var(--danger); }
      .${c("button")}.${c("secondary")} { color: var(--text); background: var(--hover); border-color: var(--border); }
      .${c("button")}:disabled { opacity: .45; cursor: not-allowed; }
      .${c("button")}:focus-visible, .${c("tab")}:focus-visible { outline: 2px solid var(--accent); outline-offset: 1px; }

      .${c("popup")} { padding: 10px; background: var(--surface); border: 1px solid var(--border); border-radius: 6px; box-shadow: 0 4px 16px rgba(0, 0, 0, .25); }
    `;

    // el("div", { class, text, onclick, any attribute }, [nodes or strings])
    function el(tag, props = {}, children = []) {
      const node = document.createElement(tag);
      for (const [key, value] of Object.entries(props)) {
        if (value == null || value === false) continue;
        if (key === "text") node.textContent = value;
        else if (key.startsWith("on") && typeof value === "function") node.addEventListener(key.slice(2), value);
        else node.setAttribute(key, value === true ? "" : value);
      }
      node.append(...[].concat(children).filter((child) => child != null && child !== false));
      return node;
    }

    return {
      c,
      el,

      // Call once at startup. `extra` is the script's own CSS.
      addStyles(extra = "") {
        const id = c("styles");
        document.getElementById(id)?.remove();
        document.head.append(el("style", { id, text: CSS + extra }));
      },

      // Outer wrapper for everything in the sidebar tab.
      tabPane: (children) => el("div", { class: `${c("ui")} ${c("tabpane")}` }, children),

      header: (name, version) => el("h2", {}, [name, el("span", { text: `v${version}` })]),

      // items: [[id, label], ...]. onSelect gets the id of the tab that was clicked.
      tabs(items, activeId, onSelect) {
        const buttons = items.map(([id, label]) =>
          el("button", {
            type: "button", role: "tab", class: c("tab"), "aria-selected": String(id === activeId), text: label,
            onclick: (e) => {
              for (const b of buttons) b.setAttribute("aria-selected", String(b === e.currentTarget));
              onSelect(id);
            },
          })
        );
        return el("div", { class: c("tabs"), role: "tablist" }, buttons);
      },

      status(text = "", isError = false) {
        const node = el("div", { class: c("status"), role: "status" });
        const set = (newText, error = false) => {
          node.textContent = newText;
          node.classList.toggle(c("error"), error);
        };
        set(text, isError);
        return { node, set };
      },

      section: (title, children) => el("div", { class: c("section") }, [title && el("h3", { text: title }), ...[].concat(children)]),

      help: (text) => el("div", { class: c("help"), text }),

      // control: an input, select or textarea.
      field: (label, control, help) =>
        el("label", { class: c("field") }, [el("span", { text: label }), control, help && el("span", { class: c("help"), text: help })]),

      check: (label, checked, onChange) =>
        el("label", { class: c("check") }, [
          el("input", { type: "checkbox", checked, onchange: (e) => onChange(e.target.checked) }),
          el("span", { text: label }),
        ]),

      // kind: "primary", "secondary", "go" or "danger".
      button: (text, kind, onClick, props = {}) =>
        el("button", { type: "button", ...props, class: `${c("button")} ${c(kind)}`, text, onclick: onClick }),

      buttons: (children) => el("div", { class: c("buttons") }, children),

      // Look only. The script places it on screen and handles dragging.
      popup: (children) => el("div", { class: `${c("ui")} ${c("popup")}` }, children),
    };
  }
  // ==/UI KIT==

  const kit = createUiKit("wcap");

  const STYLE = `
    .wcap-tabpane .wcap-status { white-space: pre-line; }
    .wcap-tabpane .wcap-status:empty { display: none; }

    .wcap-bar, .wcap-panel {
      position: fixed; z-index: 1000; box-sizing: border-box; font-family: inherit; font-size: 13px;
      color: var(--content_default, #202124); background: var(--background_default, #fff);
      border: 1px solid var(--hairline, #d5d7db); box-shadow: 0 2px 10px rgba(0, 0, 0, 0.3);
    }
    .wcap-bar {
      display: none; align-items: center; gap: 10px; height: 44px; padding: 0 10px; border-radius: 22px;
    }
    .wcap-bar.wcap-open { display: flex; }
    .wcap-bar button {
      flex: none; width: 30px; height: 30px; padding: 0; border: 0; border-radius: 50%; cursor: pointer;
      font-size: 13px; line-height: 30px; text-align: center;
      background: var(--background_variant, #f2f4f7); color: inherit;
    }
    .wcap-bar button.wcap-play { background: var(--primary, #0099ff); color: #fff; }
    .wcap-bar .wcap-time { flex: none; min-width: 92px; text-align: center; font-variant-numeric: tabular-nums; }
    .wcap-bar input[type="range"] { flex: 1; min-width: 60px; margin: 0; height: 24px; cursor: pointer; accent-color: var(--primary, #0099ff); }
 
    .wcap-panel {
      display: none; flex-direction: column; min-width: 220px; min-height: 150px;
      border-radius: 8px; overflow: hidden; resize: both;
    }
    .wcap-panel.wcap-open { display: flex; }
    .wcap-panel .wcap-head {
      flex: none; height: 26px; line-height: 26px; padding: 0 10px; cursor: move; user-select: none;
      font-weight: 500; white-space: nowrap; overflow: hidden; text-overflow: ellipsis;
      background: var(--background_variant, #f2f4f7);
    }
    .wcap-panel .wcap-stage { position: relative; flex: 1; min-height: 0; background: #000; }
    .wcap-panel canvas { position: absolute; inset: 0; width: 100%; height: 100%; object-fit: contain; }
    .wcap-panel .wcap-note {
      position: absolute; left: 0; right: 0; bottom: 0; padding: 6px 10px; display: none;
      color: #fff; background: rgba(0, 0, 0, 0.65); text-align: center; line-height: 1.35;
    }
  `;
 
  function buildTab(tabLabel, tabPane) {
    tabLabel.textContent = "Comma";
    tabLabel.title = SCRIPT_NAME;
 
    ui.link = el("input", { type: "text", id: "wcap-link", placeholder: "https://connect.comma.ai/…", spellcheck: false, autocomplete: "off" });
    ui.link.addEventListener("keydown", (e) => {
      e.stopPropagation(); // keep the editor's keyboard shortcuts out of the text box
      if (e.key === "Enter") loadDrive();
    });
    ui.loadButton = kit.button("Load drive", "primary", () => loadDrive());
    ui.closeButton = kit.button("Close drive", "secondary", () => closeDrive(""), { disabled: true });
 
    ui.camera = el(
      "select",
      { id: "wcap-camera", onchange: () => setCamera(ui.camera.value) },
      CAMERAS.map((c) => el("option", { value: c.id, text: c.label }))
    );
    ui.camera.value = video.camera.id;
 
    const follow = kit.check("Keep the car in view on the map", settings.follow, (checked) => {
      settings.follow = checked;
      map.recentre = checked;
      saveSettings();
    });
    ui.status = kit.status();

    tabPane.append(
      kit.tabPane([
        kit.header(SCRIPT_NAME, SCRIPT_VERSION),
        ui.status.node,
        kit.section("Drive", [
          kit.field("Public comma connect link", ui.link),
          kit.buttons([ui.loadButton, ui.closeButton]),
        ]),
        kit.section("Playback", [kit.field("Camera", ui.camera), follow]),
      ])
    );
    if (typeof GM_xmlhttpRequest !== "function") {
      setStatus("This script needs a userscript manager that provides GM_xmlhttpRequest.", true);
      ui.loadButton.disabled = true;
    }
  }
 
  function setStatus(text, isError) {
    if (!ui.status) return;
    ui.status.set(text, !!isError);
  }
 
  function buildOverlays() {
    // Playback bar
    ui.playButton = el("button", { class: "wcap-play", type: "button", text: "▶", title: "Play", onclick: () => setPlaying(!play.playing) });
    ui.time = el("div", { class: "wcap-time", text: "0:00 / 0:00" });
    ui.slider = el("input", { type: "range", min: "0", max: "1", step: "0.05", value: "0", title: "Drag to move through the drive" });
    ui.slider.addEventListener("input", () => {
      if (!drive) return;
      ui.dragging = true;
      play.time = Math.max(0, Math.min(drive.duration, Number(ui.slider.value)));
      video.failure = null;
      map.carAt = 0;
      // The map follows the handle at once; the video waits for a short pause.
      clearTimeout(ui.scrubTimer);
      ui.scrubTimer = setTimeout(() => (play.videoTime = play.time), SCRUB_DELAY_MS);
    });
    const release = () => {
      if (!ui.dragging) return;
      clearTimeout(ui.scrubTimer);
      ui.dragging = false;
      play.videoTime = play.time;
      play.last = performance.now();
    };
    ui.slider.addEventListener("change", release);
    ui.slider.addEventListener("pointerup", release);
    ui.slider.addEventListener("keyup", release);
    ui.slider.addEventListener("blur", release);
    const closeX = el("button", { type: "button", text: "✕", title: "Close drive", onclick: () => closeDrive("") });
    ui.bar = el("div", { class: "wcap-bar" }, [ui.playButton, ui.time, ui.slider, closeX]);
 
    // Video panel
    ui.head = el("div", { class: "wcap-head", text: "" });
    ui.canvas = el("canvas", { width: 16, height: 9 });
    ui.note = el("div", { class: "wcap-note" });
    ui.panel = el("div", { class: "wcap-panel" }, [ui.head, el("div", { class: "wcap-stage" }, [ui.canvas, ui.note])]);
 
    // Neither should let its mouse, wheel and key events reach the editor underneath.
    for (const box of [ui.bar, ui.panel]) {
      for (const type of ["mousedown", "dblclick", "wheel", "contextmenu", "keydown", "keyup", "keypress"]) box.addEventListener(type, (e) => e.stopPropagation());
    }
    document.body.append(ui.panel, ui.bar);
 
    // Drag the panel by its header.
    ui.head.addEventListener("pointerdown", (e) => {
      if (e.button !== 0) return;
      const box = ui.panel.getBoundingClientRect();
      const dx = e.clientX - box.left;
      const dy = e.clientY - box.top;
      ui.head.setPointerCapture(e.pointerId);
      const move = (ev) => placePanel(ev.clientX - dx, ev.clientY - dy);
      const up = () => {
        ui.head.removeEventListener("pointermove", move);
        ui.head.removeEventListener("pointerup", up);
        ui.head.removeEventListener("pointercancel", up);
        savePanel();
      };
      ui.head.addEventListener("pointermove", move);
      ui.head.addEventListener("pointerup", up);
      ui.head.addEventListener("pointercancel", up);
    });
    new ResizeObserver(() => {
      clearTimeout(ui.panelSaveTimer);
      ui.panelSaveTimer = setTimeout(savePanel, 300);
    }).observe(ui.panel);
 
    // The bar stays along the bottom of the map as the map area changes size.
    if (ui.viewport) new ResizeObserver(placeBar).observe(ui.viewport);
    window.addEventListener("resize", () => {
      placeBar();
      if (drive) {
        const box = ui.panel.getBoundingClientRect();
        placePanel(box.left, box.top);
      }
    });
  }
 
  function mapBox() {
    const r = ui.viewport ? ui.viewport.getBoundingClientRect() : null;
    if (r && r.width > 0) return r;
    return { left: 0, top: 0, right: window.innerWidth, bottom: window.innerHeight, width: window.innerWidth, height: window.innerHeight };
  }
 
  function placeBar() {
    const r = mapBox();
    const width = Math.max(260, Math.min(r.width - 24, 900));
    ui.bar.style.width = `${width}px`;
    ui.bar.style.left = `${r.left + (r.width - width) / 2}px`;
    ui.bar.style.bottom = `${Math.max(0, window.innerHeight - r.bottom) + BAR_ABOVE_MAP_BOTTOM}px`;
  }
 
  function placePanel(left, top) {
    const box = ui.panel.getBoundingClientRect();
    const x = Math.max(0, Math.min(window.innerWidth - Math.min(box.width, 80), left));
    const y = Math.max(0, Math.min(window.innerHeight - 30, top));
    ui.panel.style.left = `${x}px`;
    ui.panel.style.top = `${y}px`;
  }
 
  function savePanel() {
    if (!drive || !ui.panel.classList.contains("wcap-open")) return;
    const box = ui.panel.getBoundingClientRect();
    if (!box.width) return;
    settings.panel = { left: Math.round(box.left), top: Math.round(box.top), width: Math.round(box.width), height: Math.round(box.height) };
    saveSettings();
  }
 
  function openOverlays() {
    placeBar();
    ui.bar.classList.add("wcap-open");
    ui.panel.classList.add("wcap-open");
    const r = mapBox();
    const saved = settings.panel;
    const width = saved ? saved.width : Math.round(Math.max(260, Math.min(480, r.width * 0.4)));
    const height = saved ? saved.height : Math.round((width * 9) / 16) + 26;
    ui.panel.style.width = `${width}px`;
    ui.panel.style.height = `${height}px`;
    if (saved) placePanel(saved.left, saved.top);
    else placePanel(r.left + 12, r.bottom - BAR_ABOVE_MAP_BOTTOM - 44 - 12 - height);
  }
 
  function renderPlayback(status, now) {
    if (!ui.dragging) ui.slider.value = String(play.time);
    ui.time.textContent = `${clock(play.time)} / ${clock(drive.duration)}`;
    ui.head.textContent = video.camera.label;
    // A short wait for a frame is normal after a jump; only say so when it lasts.
    if (status.state !== "buffering") ui.waitingSince = 0;
    else if (!ui.waitingSince) ui.waitingSince = now;
    const show = status.state === "none" || status.state === "error" || (status.state === "buffering" && now - ui.waitingSince > 400);
    ui.note.style.display = show ? "block" : "none";
    if (show && ui.note.textContent !== status.text) ui.note.textContent = status.text;
  }
 
  function setCamera(id) {
    const cam = CAMERAS.find((c) => c.id === id) || CAMERAS[0];
    if (cam === video.camera) return;
    resetVideo();
    video.camera = cam;
  }
 
  // ---------------------------------------------------------------------------
  // Loading and closing a drive
  // ---------------------------------------------------------------------------
  async function loadDrive() {
    if (ui.loadButton.disabled) return; // a load is already running
    const link = parseLink(ui.link.value);
    if (!link) {
      setStatus("No drive was found in that link. It should look like\nhttps://connect.comma.ai/<device>/<drive>", true);
      return;
    }
    closeDrive("Loading drive…");
    const token = ++loadToken;
    ui.loadButton.disabled = true;
    try {
      const name = `${link.dongle}|${link.route}`;
      const api = `${API}/route/${encodeURIComponent(name)}`;
      let info;
      try {
        info = await getJson(`${api}/`, "Drive");
      } catch (e) {
        if (e.status === 401 || e.status === 403) throw new Error("comma did not allow access to this drive (answer " + e.status + "). Only drives set to public in comma connect can be played.");
        if (e.status === 404) throw new Error("comma has no drive with this link (answer 404).");
        throw e;
      }
      const files = listFiles(await getJson(`${api}/files`, "File list"));
      let segments = Number.isInteger(info.maxqlog) ? info.maxqlog + 1 : 0;
      for (const bySegment of Object.values(files)) for (const seg of bySegment.keys()) segments = Math.max(segments, seg + 1);
      if (!segments) throw new Error("comma lists no uploaded files for this drive.");
 
      setStatus("Loading GPS…");
      const coords = info.url ? await fetchCoords(info.url, segments) : [];
      addHeadings(coords);
      if (token !== loadToken) return;
 
      // Length: the drive's own start and end time when they fit the number of
      // segments, otherwise whole minutes. tick() corrects it from the video.
      let duration = segments * SEGMENT_SECONDS;
      const span = (Date.parse(info.end_time + "Z") - Date.parse(info.start_time + "Z")) / 1000;
      if (span > (segments - 1) * SEGMENT_SECONDS && span <= duration) duration = span;
 
      drive = { name, api, info, files, segments, duration, coords };
 
      // Camera list: say how much of the drive each camera covers.
      for (const option of ui.camera.options) {
        const cam = CAMERAS.find((c) => c.id === option.value);
        const have = files[cam.id].size;
        option.textContent = have === segments ? cam.label : `${cam.label} (${have ? `${have} of ${segments} min` : "not uploaded"})`;
        option.disabled = !have;
      }
      let cam = CAMERAS.find((c) => c.id === ui.camera.value);
      if (!files[cam.id].size) cam = CAMERAS.find((c) => files[c.id].size) || cam;
      ui.camera.value = cam.id;
      resetVideo();
      video.camera = cam;
 
      drawTrack(coords);
      play.time = play.videoTime = Math.max(0, Math.min(duration, link.start));
      ui.slider.max = String(duration);
      ui.slider.value = String(play.time);
      ui.closeButton.disabled = false;
      openOverlays();
 
      const start = positionAt(play.time);
      if (start) {
        mapOp("moving the map to the drive", async () => {
          const lonLat = { lon: start.lon, lat: start.lat };
          if ((await sdk.Map.getZoomLevel()) < LOAD_ZOOM_BELOW) await sdk.Map.setMapCenter({ lonLat, zoomLevel: LOAD_ZOOM });
          else await sdk.Map.setMapCenter({ lonLat });
        });
      }
      const lines = [`Loaded ${name}`, `${clock(duration)} long` + (info.start_time ? `, started ${String(info.start_time).replace("T", " ")} UTC` : "")];
      if (!coords.length) lines.push("This drive has no GPS data, so nothing is drawn on the map.");
      if (cam.id !== CAMERAS[0].id && !files[CAMERAS[0].id].size) lines.push(`The wide road camera was not uploaded. Showing: ${cam.label}.`);
      setStatus(lines.join("\n"));
 
      setPlaying(false);
      play.last = performance.now();
      play.raf = requestAnimationFrame(tick);
    } catch (e) {
      if (token !== loadToken) return;
      console.warn(LOG, "load failed:", e);
      closeDrive("");
      setStatus(e.message || String(e), true);
    } finally {
      if (token === loadToken) ui.loadButton.disabled = false;
    }
  }
 
  function closeDrive(statusText) {
    loadToken++;
    cancelAnimationFrame(play.raf);
    if (drive) savePanel();
    drive = null;
    play.playing = false;
    ui.dragging = false;
    clearTimeout(ui.scrubTimer);
    resetVideo();
    clearMap();
    ui.bar.classList.remove("wcap-open");
    ui.panel.classList.remove("wcap-open");
    ui.closeButton.disabled = true;
    ui.loadButton.disabled = false;
    for (const option of ui.camera.options) {
      option.textContent = CAMERAS.find((c) => c.id === option.value).label;
      option.disabled = false;
    }
    setStatus(statusText || "");
  }
 
  // ---------------------------------------------------------------------------
  // Startup
  // ---------------------------------------------------------------------------
  async function init() {
    // Every SDK call is awaited: in the SDK's async mode each one returns a promise.
    sdk = PAGE.getWmeSdk({ scriptId: SCRIPT_ID, scriptName: SCRIPT_NAME, mode: "async" });
    if (!(await sdk.State.isReady())) await sdk.Events.once({ eventName: "wme-ready" });
    loadSettings();
    kit.addStyles(STYLE);
    await setupLayer();
    try {
      ui.viewport = await sdk.Map.getMapViewportElement();
    } catch (e) {
      console.warn(LOG, "could not find the map element:", e);
    }
    buildOverlays();
    const { tabLabel, tabPane } = await sdk.Sidebar.registerScriptTab();
    buildTab(tabLabel, tabPane);
    console.log(LOG, `v${SCRIPT_VERSION} ready`);
  }
 
  function bootstrap() {
    init().catch((e) => console.error(LOG, "startup failed:", e));
  }
 
  // `SDK_INITIALIZED` is a Promise the editor sets on the page window. It may
  // not exist yet when the script runs, so wait for it to appear.
  function whenSdkReady(cb) {
    const ready = () => PAGE.SDK_INITIALIZED && typeof PAGE.SDK_INITIALIZED.then === "function";
    if (ready()) {
      PAGE.SDK_INITIALIZED.then(cb);
      return;
    }
    const timer = setInterval(() => {
      if (ready()) {
        clearInterval(timer);
        PAGE.SDK_INITIALIZED.then(cb);
      }
    }, 150);
  }
 
  whenSdkReady(bootstrap);
})();
