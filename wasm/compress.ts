// compress.ts — zopfli-class optimal-parse DEFLATE encoder, written from scratch.
// AssemblyScript -> WASM. Interface used by main.ts (JS side):
//   inputPtr()  -> pointer to a 4 MiB input scratch buffer (JS copies filtered bytes here)
//   outputPtr() -> pointer to an 8 MiB output scratch buffer (raw DEFLATE stream lands here)
//   deflateRaw(inLen: i32): i32 -> compress input[0..inLen), write raw deflate to output, return its length
//   adler32(ptr: usize, len: i32): u32
// Deterministic: fixed block size, fixed iteration counts, no clock, no randomness.

// ---- constants ----
const BLOCK: i32 = 262144; // 256 KiB per deflate block (own Huffman tree, fresh hash chains)
const MAX_MATCH: i32 = 258;
const MIN_MATCH: i32 = 3;
const WINDOW: i32 = 32768;
const HASH_BITS: i32 = 15;
const HASH_SIZE: i32 = 1 << HASH_BITS;
const HASH_MASK: i32 = HASH_SIZE - 1;
const MAX_CHAIN: i32 = 512;
const GOOD_LEN: i32 = 128; // once a match this long is found, stop the chain walk
// tuning knobs (set from JS during development; main.ts leaves the defaults)
let chainLimit: i32 = MAX_CHAIN;
let goodLen: i32 = GOOD_LEN;
let dpPasses: i32 = 2;
export function setChain(n: i32): void { chainLimit = n; }
export function setGoodLen(n: i32): void { goodLen = n; }
export function setPasses(n: i32): void { dpPasses = n; }
const MAX_BITS: i32 = 15; // max Huffman code length (lit/len + dist)
const MAX_BL_BITS: i32 = 7; // max code-length code length

// ---- DEFLATE length / distance tables (RFC 1951) ----
const LEN_BASE: StaticArray<i32> = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA: StaticArray<i32> = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE: StaticArray<i32> = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA: StaticArray<i32> = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const BL_ORDER: StaticArray<i32> = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
/** Lengths where the length symbol changes (starts of new length codes). */
const LEN_BOUNDS: StaticArray<i32> = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
// record lengths from the last findMatches call (lengths where a longer match was found)
const recArr = new Int32Array(MAX_MATCH + 1);
let recCount: i32 = 0;
// DP try-set scratch (merged candidate lengths, reused per position)
const tryArr = new Int32Array(320);

// ---- scratch buffers (allocated once, reused) ----
const inBuf = new Uint8Array(4 * 1024 * 1024);
const outBuf = new Uint8Array(8 * 1024 * 1024);
const head = new Int32Array(HASH_SIZE);
const prev = new Int32Array(BLOCK);
const costs = new Float64Array(BLOCK + 1);
const endLen = new Uint16Array(BLOCK + 1);
const endDist = new Uint16Array(BLOCK + 1);
const sublen = new Int32Array(MAX_MATCH + 1);
const tokSym = new Int32Array(BLOCK + 1);
const tokDist = new Int32Array(BLOCK + 1);
const litFreq = new Int32Array(288);
const distFreq = new Int32Array(32);
const litLen = new Uint8Array(288);
const distLen = new Uint8Array(32);
const litCode = new Uint16Array(288);
const distCode = new Uint16Array(32);
const lenSym = new Uint16Array(MAX_MATCH + 1); // length -> lit/len symbol (257..285)
const lenCost = new Float64Array(MAX_MATCH + 1); // length -> litLen cost + extra bits
const distSym = new Uint8Array(WINDOW + 1); // distance -> dist symbol (0..29)
const distCost = new Float64Array(WINDOW + 1); // distance -> distLen cost + extra bits
const blFreq = new Int32Array(19);
const blLen = new Uint8Array(19);
const blCode = new Uint16Array(19);

// per-position working state for the current block
let blkPtr: usize = 0; // input data pointer (inside inBuf region, offset by block start)
let blkLen: i32 = 0;
let blkBase: i32 = 0; // absolute offset of this block inside the whole input

// bit writer state (writes into outBuf)
let outPos: i32 = 0;
let bitBuf: u32 = 0;
let bitCnt: i32 = 0;

export function inputPtr(): usize { return inBuf.dataStart; }
export function outputPtr(): usize { return outBuf.dataStart; }

export function adler32(ptr: usize, len: i32): u32 {
  let a: u32 = 1;
  let b: u32 = 0;
  let i: i32 = 0;
  while (i < len) {
    const end = min(len, i + 5552);
    while (i < end) {
      a += load<u8>(ptr + <usize>i);
      b += a;
      i++;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

function putBits(value: u32, len: i32): void {
  bitBuf |= (value & ((len == 32 ? 0xffffffff : ((1 << len) - 1) >>> 0) as u32)) << bitCnt;
  bitCnt += len;
  while (bitCnt >= 8) {
    unchecked(outBuf[outPos++] = <u8>(bitBuf & 0xff));
    bitBuf >>>= 8;
    bitCnt -= 8;
  }
}

function alignByte(): void {
  if (bitCnt > 0) {
    unchecked(outBuf[outPos++] = <u8>(bitBuf & 0xff));
    bitBuf = 0;
    bitCnt = 0;
  }
}

function reverseBits(code: u32, len: i32): u32 {
  let r: u32 = 0;
  for (let i: i32 = 0; i < len; i++) {
    r = (r << 1) | ((code >> i) & 1);
  }
  return r;
}

/** Canonical Huffman codes from code lengths: codes[sym] (bit-reversed, ready to putBits). */
function buildCodes(lengths: Uint8Array, n: i32, codes: Uint16Array): void {
  const blCount = new Int32Array(MAX_BITS + 1);
  for (let i: i32 = 0; i < n; i++) {
    const l = unchecked(lengths[i]);
    if (l != 0) unchecked(blCount[l]++);
  }
  const nextCode = new Int32Array(MAX_BITS + 1);
  let code: i32 = 0;
  for (let bits: i32 = 1; bits <= MAX_BITS; bits++) {
    code = (code + unchecked(blCount[bits - 1])) << 1;
    unchecked(nextCode[bits] = code);
  }
  for (let i: i32 = 0; i < n; i++) {
    const l = unchecked(lengths[i]);
    if (l != 0) {
      unchecked(codes[i] = <u16>reverseBits(<u32>unchecked(nextCode[l]), l));
      unchecked(nextCode[l]++);
    } else {
      unchecked(codes[i] = 0);
    }
  }
}

/**
 * Length-limited Huffman code lengths from symbol frequencies (maxBits).
 * Tree built by repeated smallest-two merge; depths fixed to maxBits with the
 * standard overflow redistribution; symbols re-sorted by (depth, freq) to assign.
 */
function computeLengths(freq: Int32Array, n: i32, maxBits: i32, lengths: Uint8Array): void {
  for (let i: i32 = 0; i < n; i++) unchecked(lengths[i] = 0);
  // collect live symbols
  const live = new Int32Array(n);
  let liveCount: i32 = 0;
  for (let i: i32 = 0; i < n; i++) {
    if (unchecked(freq[i]) > 0) unchecked(live[liveCount++] = i);
  }
  if (liveCount == 0) {
    unchecked(lengths[0] = 1);
    return;
  }
  if (liveCount == 1) {
    unchecked(lengths[unchecked(live[0])] = 1);
    return;
  }
  // Huffman tree: nodes 0..n-1 are leaves; internal nodes n.. ; parent + weight arrays
  const total: i32 = 2 * liveCount - 1;
  const weight = new Int64Array(total);
  const parent = new Int32Array(total);
  const depth = new Int32Array(n);
  for (let i: i32 = 0; i < liveCount; i++) {
    unchecked(weight[i] = unchecked(freq[unchecked(live[i])]));
    unchecked(parent[i] = -1);
  }
  // active node list (indices into weight), kept sorted by weight via selection
  const active = new Int32Array(total);
  for (let i: i32 = 0; i < liveCount; i++) unchecked(active[i] = i);
  let activeCount: i32 = liveCount;
  let next: i32 = liveCount;
  while (activeCount > 1) {
    // find two smallest
    let m1: i32 = -1, m2: i32 = -1;
    for (let i: i32 = 0; i < activeCount; i++) {
      const a = unchecked(active[i]);
      if (m1 < 0 || unchecked(weight[a]) < unchecked(weight[m1]) || (unchecked(weight[a]) == unchecked(weight[m1]) && a < m1)) {
        m2 = m1; m1 = a;
      } else if (m2 < 0 || unchecked(weight[a]) < unchecked(weight[m2]) || (unchecked(weight[a]) == unchecked(weight[m2]) && a < m2)) {
        m2 = a;
      }
    }
    // merge m1, m2 into next
    unchecked(weight[next] = unchecked(weight[m1]) + unchecked(weight[m2]));
    unchecked(parent[m1] = next);
    unchecked(parent[m2] = next);
    unchecked(parent[next] = -1);
    // remove m1, m2 from active, add next
    let w: i32 = 0;
    for (let i: i32 = 0; i < activeCount; i++) {
      const a = unchecked(active[i]);
      if (a != m1 && a != m2) unchecked(active[w++] = a);
    }
    unchecked(active[w++] = next);
    activeCount = w;
    next++;
  }
  // depths: walk parents from each leaf (leaf id i, symbol live[i])
  let maxDepth: i32 = 0;
  for (let i: i32 = 0; i < liveCount; i++) {
    const sym = unchecked(live[i]);
    let d: i32 = 0;
    let p: i32 = unchecked(parent[i]);
    while (p >= 0) {
      d++;
      p = unchecked(parent[p]);
    }
    unchecked(depth[sym] = d);
    if (d > maxDepth) maxDepth = d;
  }
  if (maxDepth <= maxBits) {
    for (let i: i32 = 0; i < liveCount; i++) {
      const sym = unchecked(live[i]);
      unchecked(lengths[sym] = <u8>unchecked(depth[sym]));
    }
    return;
  }
  // overflow: clamp depths > maxBits, then redistribute until the Kraft sum is
  // exactly 1. Each step moves one node down from the deepest non-empty level
  // below maxBits (adding two there) and removes one from maxBits; it lowers
  // Kraft x 2^maxBits by exactly 1, so looping on the Kraft sum (not on the
  // overflow count, which only matches when every overflow leaf sits exactly
  // one level past maxBits) always lands on a complete code.
  const blCount = new Int32Array(maxBits + 2);
  for (let i: i32 = 0; i < liveCount; i++) {
    const d = unchecked(depth[unchecked(live[i])]);
    if (d > maxBits) {
      unchecked(blCount[maxBits]++);
    } else {
      unchecked(blCount[d]++);
    }
  }
  let kraft: i32 = 0;
  for (let l: i32 = 1; l <= maxBits; l++) kraft += unchecked(blCount[l]) << (maxBits - l);
  const kraftTarget: i32 = 1 << maxBits;
  while (kraft > kraftTarget) {
    let bits: i32 = maxBits - 1;
    while (bits > 0 && unchecked(blCount[bits]) == 0) bits--;
    if (bits == 0 || unchecked(blCount[maxBits]) == 0) break; // cannot happen for a real Huffman tree
    unchecked(blCount[bits]--);
    unchecked(blCount[bits + 1] += 2);
    unchecked(blCount[maxBits]--);
    kraft -= 1;
  }
  // reassign depths: sort live symbols by (depth asc, freq desc), then fill by blCount
  // simple insertion sort (liveCount <= 288)
  for (let i: i32 = 1; i < liveCount; i++) {
    const s = unchecked(live[i]);
    let j: i32 = i - 1;
    while (j >= 0) {
      const t = unchecked(live[j]);
      const ds = unchecked(depth[s]);
      const dt = unchecked(depth[t]);
      const fs = unchecked(freq[s]);
      const ft = unchecked(freq[t]);
      if (dt < ds || (dt == ds && ft >= fs)) break;
      unchecked(live[j + 1] = t);
      j--;
    }
    unchecked(live[j + 1] = s);
  }
  let k: i32 = 0;
  for (let bits: i32 = 1; bits <= maxBits; bits++) {
    const c = unchecked(blCount[bits]);
    for (let j: i32 = 0; j < c; j++) {
      unchecked(lengths[unchecked(live[k++])] = <u8>bits);
    }
  }
}

// ---- LZ77 matching ----

/** 3-byte hash. */
function hash3(p: usize): i32 {
  return ((load<u8>(p) << 10) ^ (load<u8>(p + 1) << 5) ^ load<u8>(p + 2)) & HASH_MASK;
}

/** Match length between positions cur and i (both < blk end), capped at maxLen. u32 fast path. */
function matchLenAt(cur: i32, i: i32, maxLen: i32): i32 {
  let len: i32 = 0;
  const pCur = blkPtr + <usize>cur;
  const pI = blkPtr + <usize>i;
  while (len + 4 <= maxLen) {
    if (load<u32>(pCur + <usize>len) != load<u32>(pI + <usize>len)) break;
    len += 4;
  }
  while (len < maxLen && load<u8>(pCur + <usize>len) == load<u8>(pI + <usize>len)) len++;
  return len;
}

/**
 * Find matches at block position i: walks the hash chain (most recent first),
 * fills sublen[l] = smallest distance achieving a match of length >= l, for
 * l in 3..bestLen, and returns bestLen (0 when no match of length >= 3).
 * Inserts i into the chain before returning.
 */
function findMatches(i: i32): i32 {
  const n = blkLen;
  if (i + MIN_MATCH > n) return 0;
  const h = hash3(blkPtr + <usize>i);
  const maxPossible = min(MAX_MATCH, n - i);
  let bestLen: i32 = 2;
  recCount = 0;
  let cur = unchecked(head[h]);
  let chain: i32 = 0;
  let maxChain = chainLimit;
  // the chain is most-recent-first, so distances only grow: stop past the window
  while (cur >= 0 && chain < maxChain && i - cur <= WINDOW) {
    // quick reject: the byte just past the current best must match
    if (bestLen < maxPossible && load<u8>(blkPtr + <usize>(cur + bestLen)) == load<u8>(blkPtr + <usize>(i + bestLen))) {
      const len = matchLenAt(cur, i, maxPossible);
      if (len > bestLen) {
        const dist = i - cur;
        for (let l: i32 = bestLen + 1; l <= len; l++) unchecked(sublen[l] = dist);
        unchecked(recArr[recCount++] = len);
        bestLen = len;
        if (bestLen >= goodLen) break; // a good match: further candidates rarely pay
        if (bestLen >= maxPossible) break;
      }
    }
    cur = unchecked(prev[cur]);
    chain++;
  }
  unchecked(prev[i] = unchecked(head[h]));
  unchecked(head[h] = i);
  return bestLen >= MIN_MATCH ? bestLen : 0;
}

/** Build lenSym[] and distSym[] tables (once). */
let tablesBuilt: bool = false;
function buildTables(): void {
  if (tablesBuilt) return;
  tablesBuilt = true;
  let s: i32 = 0;
  for (let l: i32 = MIN_MATCH; l <= MAX_MATCH; l++) {
    // find symbol: largest base <= l
    let sym: i32 = 0;
    for (let k: i32 = 0; k < 29; k++) {
      if (l >= unchecked(LEN_BASE[k])) sym = k;
    }
    unchecked(lenSym[l] = <u16>(257 + sym));
  }
  for (let d: i32 = 1; d <= WINDOW; d++) {
    let sym: i32 = 0;
    for (let k: i32 = 0; k < 30; k++) {
      if (d >= unchecked(DIST_BASE[k])) sym = k;
    }
    unchecked(distSym[d] = <u8>sym);
  }
}

/** Refresh lenCost[] / distCost[] from the current litLen[] / distLen[]. */
function refreshCosts(): void {
  for (let l: i32 = MIN_MATCH; l <= MAX_MATCH; l++) {
    const sym = unchecked(lenSym[l]);
    const extra = unchecked(LEN_EXTRA[sym - 257]);
    unchecked(lenCost[l] = <f64>unchecked(litLen[sym]) + <f64>extra);
  }
  for (let d: i32 = 1; d <= WINDOW; d++) {
    const sym = unchecked(distSym[d]);
    const extra = unchecked(DIST_EXTRA[sym]);
    unchecked(distCost[d] = <f64>unchecked(distLen[sym]) + <f64>extra);
  }
}

/** Fixed-Huffman cost model (RFC 1951 fixed tables) for the first DP pass. */
function fixedCosts(): void {
  for (let i: i32 = 0; i < 288; i++) {
    unchecked(litLen[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8);
  }
  for (let i: i32 = 0; i < 32; i++) unchecked(distLen[i] = 5);
  refreshCosts();
}

/**
 * Optimal-parse DP over the current block with the current cost model.
 * Writes endLen[] / endDist[] (token ending at each position), then backtracks
 * into tokSym[] / tokDist[] and returns the token count (excluding end-of-block).
 */
function optimalParse(): i32 {
  const n = blkLen;
  for (let i: i32 = 0; i < HASH_SIZE; i++) unchecked(head[i] = -1);
  unchecked(costs[0] = 0);
  for (let i: i32 = 1; i <= n; i++) unchecked(costs[i] = Infinity);
  for (let i: i32 = 0; i < n; i++) {
    const ci = unchecked(costs[i]);
    if (ci == Infinity) continue;
    // literal
    const litC = ci + <f64>unchecked(litLen[load<u8>(blkPtr + <usize>i)]);
    if (litC < unchecked(costs[i + 1])) {
      unchecked(costs[i + 1] = litC);
      unchecked(endLen[i + 1] = 1);
      unchecked(endDist[i + 1] = 0);
    }
    // matches: try only the last length of each equal-cost group.
    // cost(l) = lenCost[l] + distCost[sublen[l]] changes only where the length
    // symbol changes (LEN_BOUNDS) or the distance changes (record lengths),
    // so the group lasts are {bound-1} U {record-1} U {longest}.
    const longest = findMatches(i);
    if (longest >= MIN_MATCH) {
      let tryCount: i32 = 0;
      let bi: i32 = 0;
      let ri: i32 = 0;
      while (bi < 29 && unchecked(LEN_BOUNDS[bi]) <= MIN_MATCH) bi++;
      while (ri < recCount && unchecked(recArr[ri]) <= MIN_MATCH) ri++;
      while (bi < 29 || ri < recCount) {
        let cand: i32 = 1 << 30;
        if (bi < 29 && unchecked(LEN_BOUNDS[bi]) <= longest) cand = unchecked(LEN_BOUNDS[bi]) - 1;
        if (ri < recCount && unchecked(recArr[ri]) <= longest) {
          const rc = unchecked(recArr[ri]) - 1;
          if (rc < cand) cand = rc;
        }
        if (cand == (1 << 30)) break;
        if (tryCount == 0 || unchecked(tryArr[tryCount - 1]) != cand) {
          unchecked(tryArr[tryCount++] = cand);
        }
        while (bi < 29 && unchecked(LEN_BOUNDS[bi]) - 1 <= cand) bi++;
        while (ri < recCount && unchecked(recArr[ri]) - 1 <= cand) ri++;
      }
      if (tryCount == 0 || unchecked(tryArr[tryCount - 1]) != longest) {
        unchecked(tryArr[tryCount++] = longest);
      }
      for (let k: i32 = 0; k < tryCount; k++) {
        const l = unchecked(tryArr[k]);
        const c = ci + unchecked(lenCost[l]) + unchecked(distCost[unchecked(sublen[l])]);
        if (c < unchecked(costs[i + l])) {
          unchecked(costs[i + l] = c);
          unchecked(endLen[i + l] = <u16>l);
          unchecked(endDist[i + l] = <u16>unchecked(sublen[l]));
        }
      }
    }
  }
  // backtrack
  let count: i32 = 0;
  let p: i32 = n;
  while (p > 0) {
    const l = unchecked(endLen[p]);
    if (l == 1) {
      unchecked(tokSym[count] = load<u8>(blkPtr + <usize>(p - 1)));
      unchecked(tokDist[count] = 0);
    } else {
      unchecked(tokSym[count] = l);
      unchecked(tokDist[count] = unchecked(endDist[p]));
    }
    count++;
    p -= l;
  }
  // reverse into place
  for (let a: i32 = 0, b: i32 = count - 1; a < b; a++, b--) {
    const s = unchecked(tokSym[a]);
    const d = unchecked(tokDist[a]);
    unchecked(tokSym[a] = unchecked(tokSym[b]));
    unchecked(tokDist[a] = unchecked(tokDist[b]));
    unchecked(tokSym[b] = s);
    unchecked(tokDist[b] = d);
  }
  return count;
}

/** Count token frequencies into litFreq[] / distFreq[]. */
function countFreq(tokCount: i32): void {
  for (let i: i32 = 0; i < 288; i++) unchecked(litFreq[i] = 0);
  for (let i: i32 = 0; i < 32; i++) unchecked(distFreq[i] = 0);
  for (let t: i32 = 0; t < tokCount; t++) {
    const s = unchecked(tokSym[t]);
    if (unchecked(tokDist[t]) == 0) {
      unchecked(litFreq[s]++);
    } else {
      const ls = unchecked(lenSym[s]);
      unchecked(litFreq[ls]++);
      unchecked(distFreq[unchecked(distSym[unchecked(tokDist[t])])]++);
    }
  }
  unchecked(litFreq[256]++); // end of block
}

// ---- dynamic block encoding ----

/** RLE-encode the lit+dist code lengths into blFreq counts (for the bl tree). */
function rleBlFreq(hlit: i32, hdist: i32): void {
  for (let i: i32 = 0; i < 19; i++) unchecked(blFreq[i] = 0);
  const total: i32 = hlit + hdist;
  let i: i32 = 0;
  while (i < total) {
    const sym = i < hlit ? unchecked(litLen[i]) : unchecked(distLen[i - hlit]);
    // run length of the same symbol
    let run: i32 = 1;
    while (i + run < total) {
      const s2 = i + run < hlit ? unchecked(litLen[i + run]) : unchecked(distLen[i + run - hlit]);
      if (s2 != sym) break;
      run++;
    }
    if (sym == 0) {
      let r: i32 = run;
      while (r >= 11) {
        const take = min(r, 138);
        unchecked(blFreq[18]++);
        r -= take;
      }
      if (r >= 3) {
        unchecked(blFreq[17]++);
        r = 0;
      }
      while (r > 0) {
        unchecked(blFreq[0]++);
        r--;
      }
    } else {
      unchecked(blFreq[sym]++);
      let r: i32 = run - 1;
      while (r >= 3) {
        const take = min(r, 6);
        unchecked(blFreq[16]++);
        r -= take;
      }
      while (r > 0) {
        unchecked(blFreq[sym]++);
        r--;
      }
    }
    i += run;
  }
}

/** Write the RLE-encoded lit+dist code lengths with the bl codes. */
function writeBlRle(hlit: i32, hdist: i32): void {
  const total: i32 = hlit + hdist;
  let i: i32 = 0;
  while (i < total) {
    const sym = i < hlit ? unchecked(litLen[i]) : unchecked(distLen[i - hlit]);
    let run: i32 = 1;
    while (i + run < total) {
      const s2 = i + run < hlit ? unchecked(litLen[i + run]) : unchecked(distLen[i + run - hlit]);
      if (s2 != sym) break;
      run++;
    }
    if (sym == 0) {
      let r: i32 = run;
      while (r >= 11) {
        const take = min(r, 138);
        putBits(unchecked(blCode[18]), unchecked(blLen[18]));
        putBits(<u32>(take - 11), 7);
        r -= take;
      }
      if (r >= 3) {
        putBits(unchecked(blCode[17]), unchecked(blLen[17]));
        putBits(<u32>(r - 3), 3);
        r = 0;
      }
      while (r > 0) {
        putBits(unchecked(blCode[0]), unchecked(blLen[0]));
        r--;
      }
    } else {
      putBits(unchecked(blCode[sym]), unchecked(blLen[sym]));
      let r: i32 = run - 1;
      while (r >= 3) {
        const take = min(r, 6);
        putBits(unchecked(blCode[16]), unchecked(blLen[16]));
        putBits(<u32>(take - 3), 2);
        r -= take;
      }
      while (r > 0) {
        putBits(unchecked(blCode[sym]), unchecked(blLen[sym]));
        r--;
      }
    }
    i += run;
  }
}

/** Encode one block's tokens as a dynamic-Huffman deflate block. isLast: BFINAL. */
function encodeDynamic(tokCount: i32, isLast: bool): void {
  // trim trailing zero lengths
  let hlit: i32 = 29;
  while (hlit > 1 && unchecked(litLen[256 + hlit]) == 0) hlit--;
  hlit += 257;
  let hdist: i32 = 30;
  while (hdist > 1 && unchecked(distLen[hdist]) == 0) hdist--;
  hdist += 1;
  if (hdist < 1) hdist = 1;
  // code-length code
  rleBlFreq(hlit, hdist);
  computeLengths(blFreq, 19, MAX_BL_BITS, blLen);
  buildCodes(blLen, 19, blCode);
  let hclen: i32 = 19;
  while (hclen > 4 && unchecked(blLen[unchecked(BL_ORDER[hclen - 1])]) == 0) hclen--;
  // header
  putBits(isLast ? 1 : 0, 1);
  putBits(2, 2); // BTYPE = dynamic
  putBits(<u32>(hlit - 257), 5);
  putBits(<u32>(hdist - 1), 5);
  putBits(<u32>(hclen - 4), 4);
  for (let k: i32 = 0; k < hclen; k++) {
    putBits(unchecked(blLen[unchecked(BL_ORDER[k])]), 3);
  }
  writeBlRle(hlit, hdist);
  // tokens
  for (let t: i32 = 0; t < tokCount; t++) {
    const s = unchecked(tokSym[t]);
    const d = unchecked(tokDist[t]);
    if (d == 0) {
      putBits(unchecked(litCode[s]), unchecked(litLen[s]));
    } else {
      const ls = unchecked(lenSym[s]);
      putBits(unchecked(litCode[ls]), unchecked(litLen[ls]));
      const le = unchecked(LEN_EXTRA[ls - 257]);
      if (le > 0) putBits(<u32>(s - unchecked(LEN_BASE[ls - 257])), le);
      const ds = unchecked(distSym[d]);
      putBits(unchecked(distCode[ds]), unchecked(distLen[ds]));
      const de = unchecked(DIST_EXTRA[ds]);
      if (de > 0) putBits(<u32>(d - unchecked(DIST_BASE[ds])), de);
    }
  }
  // end of block
  putBits(unchecked(litCode[256]), unchecked(litLen[256]));
}

/** Emit the current block as a stored (uncompressed) deflate block. */
function encodeStored(isLast: bool): void {
  alignByte();
  putBits(isLast ? 1 : 0, 1);
  putBits(0, 2);
  alignByte();
  const len = blkLen;
  unchecked(outBuf[outPos++] = <u8>(len & 0xff));
  unchecked(outBuf[outPos++] = <u8>((len >> 8) & 0xff));
  unchecked(outBuf[outPos++] = <u8>((~len) & 0xff));
  unchecked(outBuf[outPos++] = <u8>(((~len) >> 8) & 0xff));
  for (let i: i32 = 0; i < len; i++) {
    unchecked(outBuf[outPos++] = load<u8>(blkPtr + <usize>i));
  }
}

/** Compress one block (blkPtr/blkLen set): dynamic with stored fallback. */
function compressBlock(isLast: bool): void {
  buildTables();
  if (blkLen == 0) {
    // empty dynamic block with just end-of-block
    for (let i: i32 = 0; i < 288; i++) unchecked(litLen[i] = 0);
    for (let i: i32 = 0; i < 32; i++) unchecked(distLen[i] = 0);
    unchecked(litLen[256] = 1);
    unchecked(distLen[0] = 1);
    buildCodes(litLen, 288, litCode);
    buildCodes(distLen, 32, distCode);
    encodeDynamic(0, isLast);
    return;
  }
  // DP passes: pass 0 with fixed costs, then refine the Huffman model each pass
  fixedCosts();
  let tokCount: i32 = 0;
  for (let pass: i32 = 0; pass < dpPasses; pass++) {
    tokCount = optimalParse();
    countFreq(tokCount);
    computeLengths(litFreq, 288, MAX_BITS, litLen);
    computeLengths(distFreq, 32, MAX_BITS, distLen);
    if (pass + 1 < dpPasses) refreshCosts();
  }
  buildCodes(litLen, 288, litCode);
  buildCodes(distLen, 32, distCode);
  // trial: encode dynamic, fall back to stored when larger
  const savePos = outPos;
  const saveBuf = bitBuf;
  const saveCnt = bitCnt;
  encodeDynamic(tokCount, isLast);
  const dynBytes = outPos - savePos + (bitCnt > 0 ? 1 : 0);
  if (dynBytes >= blkLen + 5) {
    outPos = savePos;
    bitBuf = saveBuf;
    bitCnt = saveCnt;
    encodeStored(isLast);
  }
}

/** Entry: compress input[0..inLen) as one raw DEFLATE stream into output. Returns length. */
export function deflateRaw(inLen: i32): i32 {
  outPos = 0;
  bitBuf = 0;
  bitCnt = 0;
  if (inLen == 0) {
    blkPtr = inBuf.dataStart;
    blkLen = 0;
    compressBlock(true);
    alignByte();
    return outPos;
  }
  let off: i32 = 0;
  while (off < inLen) {
    const len = min(BLOCK, inLen - off);
    blkPtr = inBuf.dataStart + <usize>off;
    blkLen = len;
    blkBase = off;
    compressBlock(off + len >= inLen);
    off += len;
  }
  alignByte();
  return outPos;
}

