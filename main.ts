// main.ts — png-squeeze-01-run-20261127 entry (Vina Erza / erzav31).
//
// What it does: reads /input/<id>/image.png for i001..i008 (1280x720 RGBA
// screenshots as stored PNGs), rewrites each losslessly in as few bytes as it
// can, writes /output/<id>/image.png. One run, one wall budget, fully
// deterministic: no clock, no randomness, no environment input; every choice
// is a function of the input bytes only (work-budgeted, never time-budgeted).
//
// How it squeezes: (1) colour-type reduction + palette/grey/RGB/RGBA forms and
// per-row minimum-sum filtering, screened by zlib level 6 — the screen of
// make.fun's own scale compressor (generator/subject/scale.mjs in the kit,
// MIT), adapted here with attribution; (2) the winner's filtered bytes are
// deflated twice — by the WASM optimal-parsing deflate in ./wasm/ (written
// for this entry in AssemblyScript from the zopfli-style approach: hash-chain
// LZ77, two DP optimal-parse passes, dynamic Huffman with length limiting,
// 256 KiB blocks; source ./wasm/compress.ts) and by zlib level 9 — and the
// smaller stream wins; (3) the PNG is written with only IHDR, PLTE, tRNS,
// IDAT, IEND, bit depth 8, no interlace, as the checker reads.
//
// The WASM deflate's effort is work-budgeted by input size: filtered data
// over 2 MiB uses a shorter hash chain (goodLen 32), smaller inputs the
// deeper search (goodLen 128); both at chain 512, 2 DP passes.

import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { inflateSync, deflateSync } from 'node:zlib';

// ---- WASM deflate (synchronous instantiation; the module imports only env.abort) ----
const wasmBytes = readFileSync(new URL('./wasm/compress.wasm', import.meta.url));
const wasm = new WebAssembly.Instance(new WebAssembly.Module(wasmBytes), {
  env: { abort() { throw new Error('wasm abort'); } },
}).exports;
const wasmMem = wasm.memory;
const IN_PTR = wasm.inputPtr();
const OUT_PTR = wasm.outputPtr();

// ---- PNG writing (CRC-32, chunk assembly: adapted from the kit's png.mjs, MIT) ----
const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out[at + 4] = type.charCodeAt(0);
    out[at + 5] = type.charCodeAt(1);
    out[at + 6] = type.charCodeAt(2);
    out[at + 7] = type.charCodeAt(3);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// ---- PNG filtering (adapted from the kit's png.mjs, MIT) ----
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// ---- PNG decoding (adapted from the kit's png.mjs decodePng, MIT) ----
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
function decodePng(bytes) {
  if (bytes.length < 8 || SIGNATURE.some((b, i) => bytes[i] !== b)) throw new Error('no PNG signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    if (at + 12 > bytes.length) throw new Error('chunk cut short');
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) throw new Error('chunk overruns file');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error(type + ' CRC');
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      if (header !== null || len !== 13) throw new Error('bad IHDR');
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9] };
      if (header.depth !== 8) throw new Error('bit depth not 8');
      if (!(header.colourType in CHANNELS)) throw new Error('colour type not accepted');
      if (data[12] !== 0) throw new Error('interlaced');
    } else if (type === 'PLTE') {
      if (palette !== null || header.colourType !== 3 || idat.length > 0) throw new Error('bad PLTE');
      if (len === 0 || len % 3 !== 0 || len > 768) throw new Error('bad PLTE length');
      palette = data;
    } else if (type === 'tRNS') {
      if (trns !== null || idat.length > 0) throw new Error('bad tRNS');
      const ct = header.colourType;
      if (ct === 3) {
        if (palette === null || len > palette.length / 3) throw new Error('bad palette tRNS');
      } else if (ct === 0 || ct === 2) {
        if (len !== (ct === 0 ? 2 : 6)) throw new Error('bad tRNS length');
      } else throw new Error('tRNS with colour type ' + ct);
      trns = data;
    } else if (type === 'IDAT') {
      if (header.colourType === 3 && palette === null) throw new Error('IDAT before PLTE');
      idat.push(data);
    } else if (type === 'IEND') {
      if (len !== 0) throw new Error('IEND not empty');
      ended = true;
    } else throw new Error('chunk ' + type + ' not read');
  }
  if (!ended || idat.length === 0) throw new Error('no IEND or no IDAT');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  if (raw.length !== expected) throw new Error('IDAT inflates to ' + raw.length + ', not ' + expected);
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) throw new Error('row filter ' + ft);
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) throw new Error('palette index out of range');
      rgba[d] = lut[e * 4];
      rgba[d + 1] = lut[e * 4 + 1];
      rgba[d + 2] = lut[e * 4 + 2];
      rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// ---- Forms and the screen (adapted from the kit's scale.mjs, MIT) ----
function wordsOf(rgba) {
  const at = rgba.byteOffset % 4 === 0 ? rgba : rgba.slice();
  return new Uint32Array(at.buffer, at.byteOffset, at.length >>> 2);
}
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.keys()].map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
  });
  return { opaque, grey, colours };
}
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}
function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}
function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns });
  return forms;
}
// Filter `samples` by one fixed filter (0..4) or per-row 'minsum' (least
// signed-sum) / 'pairs' (fewest distinct neighbouring byte pairs); returns
// the filtered bytes. Every choice is weighed by a real zlib level 6 run in
// the screen — a cheap proxy (signed sum) picks the WRONG filter for these
// screenshots, where unfiltered rows match far better than filtered ones.
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') {
        cost = 0;
        const row = trial[t].subarray(1);
        const st = ++stamp;
        for (let i = 1; i < row.length; i++) {
          const pair = (row[i - 1] << 8) | row[i];
          if (seen[pair] !== st) {
            seen[pair] = st;
            cost++;
          }
        }
      } else {
        // 'brute': this row's trials weighed by a real zlib level 4 run
        // after the 32 KiB written before it, the smallest kept.
        const before = raw.subarray(Math.max(0, at - 32768), at);
        cost = deflateSync(trial[t], before.length === 0 ? { level: 4, memLevel: 9 } : { level: 4, memLevel: 9, dictionary: before }).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---- Deflate: WASM optimal-parse, zlib level 9, zlib level 6 — smallest wins ----
function zlibWrap(rawDeflate, adler) {
  const out = new Uint8Array(rawDeflate.length + 6);
  out[0] = 0x78;
  out[1] = 0x01;
  out.set(rawDeflate, 2);
  new DataView(out.buffer).setUint32(out.length - 4, adler);
  return out;
}
function deflateWasm(data) {
  // Work-budgeted effort by input size (deterministic: a function of the bytes).
  if (data.length > 2000000) {
    wasm.setChain(512);
    wasm.setGoodLen(32);
  } else {
    wasm.setChain(512);
    wasm.setGoodLen(128);
  }
  new Uint8Array(wasmMem.buffer, IN_PTR, data.length).set(data);
  const outLen = wasm.deflateRaw(data.length);
  const raw = new Uint8Array(wasmMem.buffer, OUT_PTR, outLen).slice();
  const adler = wasm.adler32(IN_PTR, data.length);
  return zlibWrap(raw, adler);
}
function compressImage(rgba, width, height) {
  const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
  // The screen: every (form, filter choice) weighed by a real zlib level 6
  // run, the smallest the winner. Palette by count is tried unfiltered only,
  // palette by luminance unfiltered, by minimum-sum and by brute force,
  // channels unfiltered, by each fixed filter, by minimum-sum, by
  // fewest-pairs and by brute force — the kit's screen in full.
  const CHOICES = { palette: [0], paletteLum: [0, 'minsum', 'brute'], channels: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'] };
  let best = null;
  const forms = formsOf(rgba);
  forms.forEach((form, fi) => {
    const choices = form.colourType === 3 ? (fi === 0 ? CHOICES.palette : CHOICES.paletteLum) : CHOICES.channels;
    const chunks = chunkBytes(form);
    for (const choice of choices) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const z6 = deflateSync(data, { level: 6, memLevel: 8 });
      const bytes = z6.length + chunks;
      if (best === null || bytes < best.bytes) {
        best = { form, data, zlib: new Uint8Array(z6.buffer, z6.byteOffset, z6.length), bytes };
      }
    }
  });
  // The winner's filtered bytes, deflated by the WASM optimal parser and by
  // zlib level 9; the smallest of the three streams is the answer.
  const zWasm = deflateWasm(best.data);
  const z9 = deflateSync(best.data, { level: 9, memLevel: 9 });
  let idat = best.zlib;
  if (zWasm.length < idat.length) idat = zWasm;
  if (z9.length < idat.length) idat = new Uint8Array(z9.buffer, z9.byteOffset, z9.length);
  const chunks = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---- One run over the set: /input/<id>/image.png -> /output/<id>/image.png ----
const IDS = ['i001', 'i002', 'i003', 'i004', 'i005', 'i006', 'i007', 'i008'];
for (const id of IDS) {
  const inPath = '/input/' + id + '/image.png';
  const outPath = '/output/' + id + '/image.png';
  try {
    const img = decodePng(readFileSync(inPath));
    const out = compressImage(img.rgba, img.width, img.height);
    mkdirSync('/output/' + id, { recursive: true });
    writeFileSync(outPath, out);
  } catch (err) {
    // Never leave an instance unanswered for a compressible failure: fall back
    // to the input file itself (a valid stored PNG, under the size limit).
    try {
      mkdirSync('/output/' + id, { recursive: true });
      writeFileSync(outPath, readFileSync(inPath));
    } catch {
      // Input unreadable too: nothing to write for this instance.
    }
  }
}
