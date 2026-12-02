// Two-phase Rubik's Cube solver (Kociemba): phase 1 to the subgroup <U,D,R2,F2,L2,B2>, phase 2 inside it.
// Deterministic: search budgets count nodes, never the clock. Tables are generated at runtime.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Cubie model: corners URF,UFL,ULB,UBR,DFR,DLF,DBL,DRB; edges UR,UF,UL,UB,DR,DF,DL,DB,FR,FL,BL,BR.
const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EF = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
// The six face turns U,R,F,D,L,B as [cp, co, ep, eo]: new[i] = old[perm[i]], orientation added.
const BASIC = [
  [[3, 0, 1, 2, 4, 5, 6, 7], [0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[4, 1, 2, 0, 7, 5, 6, 3], [2, 0, 0, 1, 1, 0, 0, 2], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[1, 5, 2, 3, 0, 4, 6, 7], [1, 2, 0, 0, 2, 1, 0, 0], [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0]],
  [[0, 1, 2, 3, 5, 6, 7, 4], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 2, 0, 0, 2, 1, 0], [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 1, 3, 7, 4, 5, 2, 6], [0, 0, 1, 2, 0, 0, 2, 1], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1]],
];

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const Cnk = (n, k) => {
  if (k < 0 || k > n) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
};

function parseCube(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (s[CF[i][ori]] !== 'U' && s[CF[i][ori]] !== 'D') ori++;
    cp[i] = CC.indexOf(s[CF[i][ori]] + s[CF[i][(ori + 1) % 3]] + s[CF[i][(ori + 2) % 3]]);
    co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    const j = EC.indexOf(a + b);
    if (j >= 0) { ep[i] = j; eo[i] = 0; } else { ep[i] = EC.indexOf(b + a); eo[i] = 1; }
  }
  return { cp, co, ep, eo };
}

// ---- coordinates ----
const twistGet = (co) => { let v = 0; for (let i = 0; i < 7; i++) v = v * 3 + co[i]; return v; };
const flipGet = (eo) => { let v = 0; for (let i = 0; i < 11; i++) v = v * 2 + eo[i]; return v; };
function sliceGet(ep) {
  let r = 0, k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { k++; r += Cnk(i, k); }
  return 494 - r;
}
function permRank(p, n) {
  let r = 0;
  for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++; r = r * (n - i) + c; }
  return r;
}
function permUnrank(r, n, out) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const c = (r / f) | 0; r %= f; out[i] = avail.splice(c, 1)[0]; }
}
const cornerGet = (st) => permRank(st.cp, 8);
const edgeGet = (st) => permRank(st.ep, 8);
// URFtoDLF: positions + permutation of corners 0..5 (28 * 720 = 20160).
function urfGet(st) {
  let sr = 0, k = 0;
  const seq = [0, 0, 0, 0, 0, 0];
  for (let i = 0; i < 8; i++) if (st.cp[i] <= 5) { sr += Cnk(i, k + 1); seq[k] = st.cp[i]; k++; }
  return sr * 720 + permRank(seq, 6);
}
function urfSet(st, v) {
  let r = (v / 720) | 0;
  const pos = [0, 0, 0, 0, 0, 0];
  for (let k = 6; k >= 1; k--) { let x = k - 1; while (Cnk(x + 1, k) <= r) x++; pos[k - 1] = x; r -= Cnk(x, k); }
  const seq = [0, 0, 0, 0, 0, 0];
  permUnrank(v % 720, 6, seq);
  const used = new Array(8).fill(false);
  for (let k = 0; k < 6; k++) { st.cp[pos[k]] = seq[k]; used[pos[k]] = true; }
  let c = 6;
  for (let i = 0; i < 8; i++) if (!used[i]) st.cp[i] = c++;
}
// Positions + permutation of three edges (start..start+2): C(12,3) * 6 = 1320.
function edge3Get(ep, start) {
  let sr = 0, k = 0;
  const seq = [0, 0, 0];
  for (let i = 0; i < 12; i++) if (ep[i] >= start && ep[i] <= start + 2) { sr += Cnk(i, k + 1); seq[k] = ep[i] - start; k++; }
  return sr * 6 + permRank(seq, 3);
}
function edge3Set(ep, start, v) {
  let r = (v / 6) | 0;
  const pos = [0, 0, 0];
  for (let k = 3; k >= 1; k--) { let x = k - 1; while (Cnk(x + 1, k) <= r) x++; pos[k - 1] = x; r -= Cnk(x, k); }
  const seq = [0, 0, 0];
  permUnrank(v % 6, 3, seq);
  const used = new Array(12).fill(false);
  for (let k = 0; k < 3; k++) { ep[pos[k]] = start + seq[k]; used[pos[k]] = true; }
  let c = 0;
  for (let i = 0; i < 12; i++) if (!used[i]) { while (c >= start && c <= start + 2) c++; ep[i] = c++; }
}
const slicePermGet = (st) => {
  let r = 0;
  for (let i = 0; i < 4; i++) { let c = 0; for (let j = i + 1; j < 4; j++) if (st.ep[8 + j] < st.ep[8 + i]) c++; r = r * (4 - i) + c; }
  return r;
};

function resetId(st) {
  for (let i = 0; i < 8; i++) { st.cp[i] = i; st.co[i] = 0; }
  for (let i = 0; i < 12; i++) { st.ep[i] = i; st.eo[i] = 0; }
}
const bufA = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
const bufB = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
function applyBasic(st, f) {
  const o = st === bufA ? bufB : bufA;
  const b = BASIC[f];
  for (let i = 0; i < 8; i++) { o.cp[i] = st.cp[b[0][i]]; o.co[i] = (st.co[b[0][i]] + b[1][i]) % 3; }
  for (let i = 0; i < 12; i++) { o.ep[i] = st.ep[b[2][i]]; o.eo[i] = (st.eo[b[2][i]] + b[3][i]) % 2; }
  return o;
}

function buildMoveTable(size, setFn, getFn) {
  const t = new Int32Array(size * 18);
  for (let v = 0; v < size; v++) {
    for (let f = 0; f < 6; f++) {
      let st = bufA;
      resetId(st);
      setFn(st, v);
      for (let p = 0; p < 3; p++) { st = applyBasic(st, f); t[v * 18 + f * 3 + p] = getFn(st); }
    }
  }
  return t;
}
function buildPruning(size, neigh, start = 0) {
  const dist = new Uint8Array(size).fill(255);
  dist[start] = 0;
  let frontier = [start], d = 0;
  const out = new Int32Array(18);
  while (frontier.length) {
    const next = [];
    for (const s of frontier) {
      const c = neigh(s, out);
      for (let i = 0; i < c; i++) { const t = out[i]; if (dist[t] === 255) { dist[t] = d + 1; next.push(t); } }
    }
    frontier = next;
    d++;
  }
  return dist;
}

// ---- tables ----
let twistMove, flipMove, sliceMove, cornerMove, edgeMove, slicePermMove, urfMove, urtoulMove, ubtodfMove;
let twistSlice, flipSlice, cornerSlice, edgeSlice, flipTwist, sliceURF, cornerDistAll, sliceURtoUL, sliceUBtoDF;
let cornerSliceMin, cornerSliceK = 3;
let edge6Phase2, urfPhase2;
const moveEp = [];
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN2 = new Uint8Array(18);
for (const m of MOVES2) IN2[m] = 1;
const NEXT1 = [], NEXT2 = [];
for (let last = 0; last < 7; last++) {
  const a = [];
  for (let f = 0; f < 6; f++) {
    if (last !== 6 && (f === last || f === last - 3)) continue;
    for (let p = 0; p < 3; p++) a.push(f * 3 + p);
  }
  NEXT1.push(a);
  NEXT2.push(MOVES2.filter((m) => { const f = (m / 3) | 0; return last === 6 || (f !== last && f !== last - 3); }));
}

function initTables() {
  for (let f = 0; f < 6; f++) {
    let q = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    for (let p = 0; p < 3; p++) {
      const b = BASIC[f][2];
      const nq = new Array(12);
      for (let i = 0; i < 12; i++) nq[i] = q[b[i]];
      q = nq;
      moveEp.push(q.slice());
    }
  }
  twistMove = buildMoveTable(2187, (st, v) => {
    let s = 0;
    for (let i = 6; i >= 0; i--) { st.co[i] = v % 3; s += st.co[i]; v = (v / 3) | 0; }
    st.co[7] = (3 - (s % 3)) % 3;
  }, (st) => twistGet(st.co));
  flipMove = buildMoveTable(2048, (st, v) => {
    let s = 0;
    for (let i = 10; i >= 0; i--) { st.eo[i] = v % 2; s += st.eo[i]; v = (v / 2) | 0; }
    st.eo[11] = (2 - (s % 2)) % 2;
  }, (st) => flipGet(st.eo));
  sliceMove = buildMoveTable(495, (st, v) => {
    let r = 494 - v;
    const pos = [0, 0, 0, 0];
    for (let k = 4; k >= 1; k--) { let x = k - 1; while (Cnk(x + 1, k) <= r) x++; pos[k - 1] = x; r -= Cnk(x, k); }
    const isSlice = new Array(12).fill(false);
    for (const x of pos) isSlice[x] = true;
    let u = 0, s = 8;
    for (let i = 0; i < 12; i++) st.ep[i] = isSlice[i] ? s++ : u++;
  }, (st) => sliceGet(st.ep));
  cornerMove = buildMoveTable(40320, (st, v) => permUnrank(v, 8, st.cp), cornerGet);
  edgeMove = buildMoveTable(40320, (st, v) => permUnrank(v, 8, st.ep), edgeGet);
  slicePermMove = buildMoveTable(24, (st, v) => { const p = [0, 0, 0, 0]; permUnrank(v, 4, p); for (let i = 0; i < 4; i++) st.ep[8 + i] = 8 + p[i]; }, slicePermGet);
  urfMove = buildMoveTable(20160, urfSet, urfGet);

  twistSlice = buildPruning(2187 * 495, (s, out) => {
    const twist = (s / 495) | 0, slice = s % 495;
    for (let m = 0; m < 18; m++) out[m] = twistMove[twist * 18 + m] * 495 + sliceMove[slice * 18 + m];
    return 18;
  });
  flipSlice = buildPruning(2048 * 495, (s, out) => {
    const flip = (s / 495) | 0, slice = s % 495;
    for (let m = 0; m < 18; m++) out[m] = flipMove[flip * 18 + m] * 495 + sliceMove[slice * 18 + m];
    return 18;
  });
  flipTwist = buildPruning(2187 * 2048, (s, out) => {
    const twist = (s / 2048) | 0, flip = s % 2048;
    for (let m = 0; m < 18; m++) out[m] = twistMove[twist * 18 + m] * 2048 + flipMove[flip * 18 + m];
    return 18;
  });
  // Total-length bounds: moves still needed to reach slice=0 with corners 0..5 solved, and to solve corners.
  sliceURF = buildPruning(20160 * 495, (s, out) => {
    const urf = (s / 495) | 0, slice = s % 495;
    for (let m = 0; m < 18; m++) out[m] = urfMove[urf * 18 + m] * 495 + sliceMove[slice * 18 + m];
    return 18;
  });
  cornerDistAll = buildPruning(40320, (s, out) => {
    for (let m = 0; m < 18; m++) out[m] = cornerMove[s * 18 + m];
    return 18;
  });
  cornerSlice = buildPruning(40320 * 24, (s, out) => {
    const cp = (s / 24) | 0, sp = s % 24;
    for (let i = 0; i < 10; i++) { const m = MOVES2[i]; out[i] = cornerMove[cp * 18 + m] * 24 + slicePermMove[sp * 18 + m]; }
    return 10;
  });
  edgeSlice = buildPruning(40320 * 24, (s, out) => {
    const ep = (s / 24) | 0, sp = s % 24;
    for (let i = 0; i < 10; i++) { const m = MOVES2[i]; out[i] = edgeMove[ep * 18 + m] * 24 + slicePermMove[sp * 18 + m]; }
    return 10;
  });
  // Phase-2 corner distance minimized over slice perm, plus its max change under one move:
  // an endpoint rem moves away has phase-2 length >= cornerSliceMin[cp] - K*rem.
  cornerSliceMin = new Uint8Array(40320);
  for (let cp = 0; cp < 40320; cp++) {
    let mn = 255;
    for (let sp = 0; sp < 24; sp++) { const v = cornerSlice[cp * 24 + sp]; if (v < mn) mn = v; }
    cornerSliceMin[cp] = mn;
  }
  cornerSliceK = 0;
  for (let cp = 0; cp < 40320; cp++) for (let m = 0; m < 18; m++) {
    const d = Math.abs(cornerSliceMin[cornerMove[cp * 18 + m]] - cornerSliceMin[cp]);
    if (d > cornerSliceK) cornerSliceK = d;
  }
  urtoulMove = buildMoveTable(1320, (st, v) => edge3Set(st.ep, 0, v), (st) => edge3Get(st.ep, 0));
  ubtodfMove = buildMoveTable(1320, (st, v) => edge3Set(st.ep, 3, v), (st) => edge3Get(st.ep, 3));
  sliceURtoUL = buildPruning(1320 * 495, (s, out) => {
    const u = (s / 495) | 0, slice = s % 495;
    for (let m = 0; m < 18; m++) out[m] = urtoulMove[u * 18 + m] * 495 + sliceMove[slice * 18 + m];
    return 18;
  });
  // Edges 3..5 solved sit at positions 3,4,5: subsetRank 19, so the solved UBtoDF coordinate is 114.
  sliceUBtoDF = buildPruning(1320 * 495, (s, out) => {
    const u = (s / 495) | 0, slice = s % 495;
    for (let m = 0; m < 18; m++) out[m] = ubtodfMove[u * 18 + m] * 495 + sliceMove[slice * 18 + m];
    return 18;
  }, 114 * 495);
  // Phase-2-metric distance for edges 0..5 (BFS over phase-2 moves on (URtoUL, UBtoDF)),
  // then relaxed over all moves into a 1-Lipschitz bound: any G1 endpoint rem moves away has
  // phase-2 length >= edge6Phase2[u1,u2] - rem, so remaining total >= edge6Phase2[u1,u2].
  edge6Phase2 = new Uint8Array(1320 * 1320).fill(255);
  {
    const start = 114;
    edge6Phase2[start] = 0;
    let frontier = [start];
    for (let d = 0; frontier.length; d++) {
      const next = [];
      for (const s of frontier) {
        const u1 = (s / 1320) | 0, u2 = s % 1320;
        for (let j = 0; j < 10; j++) {
          const m = MOVES2[j];
          const t = urtoulMove[u1 * 18 + m] * 1320 + ubtodfMove[u2 * 18 + m];
          if (edge6Phase2[t] === 255) { edge6Phase2[t] = d + 1; next.push(t); }
        }
      }
      frontier = next;
    }
    // Multi-source relaxation over all 18 moves (bucket queue by distance).
    const buckets = [];
    for (let s = 0; s < 1320 * 1320; s++) {
      const d = edge6Phase2[s];
      if (d !== 255) { (buckets[d] ??= []).push(s); }
    }
    for (let d = 0; d < buckets.length; d++) {
      const bucket = buckets[d];
      if (!bucket) continue;
      for (const s of bucket) {
        if (edge6Phase2[s] !== d) continue;
        const u1 = (s / 1320) | 0, u2 = s % 1320;
        for (let m = 0; m < 18; m++) {
          const t = urtoulMove[u1 * 18 + m] * 1320 + ubtodfMove[u2 * 18 + m];
          if (edge6Phase2[t] > d + 1) { edge6Phase2[t] = d + 1; (buckets[d + 1] ??= []).push(t); }
        }
      }
    }
  }
  // Phase-2-metric distance to urf=0 (corners 0..5 solved), relaxed over all moves:
  // remaining total >= urfPhase2[urf] by the same Lipschitz argument as edge6Phase2.
  urfPhase2 = new Uint8Array(20160).fill(255);
  {
    urfPhase2[0] = 0;
    let frontier = [0];
    for (let d = 0; frontier.length; d++) {
      const next = [];
      for (const s of frontier) for (let j = 0; j < 10; j++) {
        const t = urfMove[s * 18 + MOVES2[j]];
        if (urfPhase2[t] === 255) { urfPhase2[t] = d + 1; next.push(t); }
      }
      frontier = next;
    }
    const buckets = [];
    for (let s = 0; s < 20160; s++) if (urfPhase2[s] !== 255) (buckets[urfPhase2[s]] ??= []).push(s);
    for (let d = 0; d < buckets.length; d++) {
      const bucket = buckets[d];
      if (!bucket) continue;
      for (const s of bucket) {
        if (urfPhase2[s] !== d) continue;
        for (let m = 0; m < 18; m++) {
          const t = urfMove[s * 18 + m];
          if (urfPhase2[t] > d + 1) { urfPhase2[t] = d + 1; (buckets[d + 1] ??= []).push(t); }
        }
      }
    }
  }
  buildMitm(8);
}

// Phase-2 meet-in-the-middle: BFS from the solved state over phase-2 moves to depth D,
// stored in an open-addressing hash table (key -> packed optimal solving sequence).
// Packed format: v = len * 32^len + sum((moves[i]+1) * 32^i); decode by repeated %32.
let mitmHKeys, mitmHVals, mitmMask;
function mitmSlot(key) {
  const lo = key % 262144;
  const hi = Math.floor(key / 262144);
  return (Math.imul(lo, 2654435761) ^ Math.imul(hi, 40503)) & mitmMask;
}
function buildMitm(D) {
  const CAP = 1 << 23;
  mitmMask = CAP - 1;
  mitmHKeys = new Float64Array(CAP).fill(-1);
  mitmHVals = new Float64Array(CAP);
  const invMove = (m) => ((m / 3) | 0) * 3 + (2 - (m % 3));
  const pow32 = [1, 32, 1024, 32768, 1048576, 33554432, 1073741824, 34359738368, 1099511627776, 35184372088832];
  const insert = (key, val) => {
    let s = mitmSlot(key);
    while (mitmHKeys[s] !== -1) {
      if (mitmHKeys[s] === key) return false;
      s = (s + 1) & mitmMask;
    }
    mitmHKeys[s] = key;
    mitmHVals[s] = val;
    return true;
  };
  let fCp = [0], fEp = [0], fSp = [0], fVal = [0], fLen = [0];
  insert(0, 0);
  for (let d = 0; d < D; d++) {
    const nCp = [], nEp = [], nSp = [], nVal = [], nLen = [];
    for (let i = 0; i < fCp.length; i++) {
      const cp = fCp[i], ep = fEp[i], sp = fSp[i], val = fVal[i], len = fLen[i];
      const base = val - len * pow32[len];
      for (let j = 0; j < 10; j++) {
        const m = MOVES2[j];
        const cp2 = cornerMove[cp * 18 + m], ep2 = edgeMove[ep * 18 + m], sp2 = slicePermMove[sp * 18 + m];
        const key = (cp2 * 40320 + ep2) * 24 + sp2;
        const val2 = (len + 1) * pow32[len + 1] + (invMove(m) + 1) + 32 * base;
        if (insert(key, val2)) { nCp.push(cp2); nEp.push(ep2); nSp.push(sp2); nVal.push(val2); nLen.push(len + 1); }
      }
    }
    fCp = nCp; fEp = nEp; fSp = nSp; fVal = nVal; fLen = nLen;
  }
}
function mitmLookup(cp, ep, sp) {
  const key = (cp * 40320 + ep) * 24 + sp;
  let s = mitmSlot(key);
  for (;;) {
    const k = mitmHKeys[s];
    if (k === key) return mitmHVals[s];
    if (k === -1) return -1;
    s = (s + 1) & mitmMask;
  }
}

// ---- search ----
const path = new Int8Array(64);
let best = null, bestLen = 32, aborted = false;
let nodes = 0, nodeCap = Infinity, globalNodes = 0;
const NODE_BUDGET = 6000000; // search nodes per direction per cube
const GLOBAL_CAP = 135000000; // search nodes across the whole set

// Phase-2 search: single DFS at limit = cap (no IDA* re-iteration). Children are ordered by
// their phase-2 lower bound, and the meet-in-the-middle table gives exact optimal continuations
// within 7 moves of solved, so the first solution found is optimal or near it. A per-endpoint
// sub-budget caps wasted proof effort; solvePhase2 returns -2 when it is exhausted.
const P2_SUBCAP = 4000;
let p2sub = 0, p2Aborted = false;
const p2Idx = [], p2Score = [], p2Cp = [], p2Ep = [], p2Sp = [];
for (let i = 0; i < 24; i++) { p2Idx.push(new Int32Array(10)); p2Score.push(new Int32Array(10)); p2Cp.push(new Int32Array(10)); p2Ep.push(new Int32Array(10)); p2Sp.push(new Int32Array(10)); }
function phase2(depth, limit, cp, ep, sp, last, base) {
  if (++nodes > nodeCap) { aborted = true; return -1; }
  if (++p2sub > P2_SUBCAP) { p2Aborted = true; return -1; }
  const d2 = Math.max(cornerSlice[cp * 24 + sp], edgeSlice[ep * 24 + sp]);
  if (d2 === 0) return depth;
  if (depth + d2 > limit) return -1;
  const packed = mitmLookup(cp, ep, sp);
  if (packed >= 0) {
    let v = packed;
    const moves = [];
    while (v >= 32) { moves.push((v % 32) - 1); v = Math.floor(v / 32); }
    if (depth + moves.length > limit) return -1;
    for (let i = 0; i < moves.length; i++) path[base + depth + i] = moves[i];
    return depth + moves.length;
  }
  const next = NEXT2[last];
  const n = next.length;
  const idx = p2Idx[depth], score = p2Score[depth], cC = p2Cp[depth], cE = p2Ep[depth], cS = p2Sp[depth];
  for (let k = 0; k < n; k++) {
    const m = next[k];
    cC[k] = cornerMove[cp * 18 + m];
    cE[k] = edgeMove[ep * 18 + m];
    cS[k] = slicePermMove[sp * 18 + m];
    score[k] = Math.max(cornerSlice[cC[k] * 24 + cS[k]], edgeSlice[cE[k] * 24 + cS[k]]);
    idx[k] = k;
  }
  for (let i = 1; i < n; i++) {
    const v = idx[i], sv = score[v];
    let j = i - 1;
    while (j >= 0 && score[idx[j]] > sv) { idx[j + 1] = idx[j]; j--; }
    idx[j + 1] = v;
  }
  for (let ii = 0; ii < n; ii++) {
    const k = idx[ii];
    if (depth + 1 + score[k] > limit) continue;
    const m = next[k];
    path[base + depth] = m;
    const r = phase2(depth + 1, limit, cC[k], cE[k], cS[k], (m / 3) | 0, base);
    if (r >= 0) return r;
    if (aborted || p2Aborted) return -1;
  }
  return -1;
}
function solvePhase2(cp, ep, sp, last, cap, base) {
  p2sub = 0;
  p2Aborted = false;
  const r = phase2(0, cap, cp, ep, sp, last, base);
  return p2Aborted ? -2 : r;
}
// Lower bound on total moves still needed from a phase-1 node.
const totalLB = (twist, flip, slice, cp, urf, u1, u2) => Math.max(
  twistSlice[twist * 495 + slice],
  flipSlice[flip * 495 + slice],
  flipTwist[twist * 2048 + flip],
  sliceURF[urf * 495 + slice],
  cornerDistAll[cp],
  sliceURtoUL[u1 * 495 + slice],
  sliceUBtoDF[u2 * 495 + slice],
  edge6Phase2[u1 * 1320 + u2],
  urfPhase2[urf],
);
// G1 endpoints already attempted, by coordinate key -> largest phase-2 cap attempted (and failed).
let endpointMemo = new Map();
function recordSolution(total) {
  // Merge adjacent same-face moves (can occur at the meet-in-the-middle seam).
  const merged = [];
  for (let i = 0; i < total; i++) {
    const m = path[i];
    const top = merged[merged.length - 1];
    if (merged.length && ((top / 3) | 0) === ((m / 3) | 0)) {
      const combined = (top % 3) + 1 + (m % 3) + 1;
      if (combined % 4 === 0) merged.pop();
      else merged[merged.length - 1] = ((m / 3) | 0) * 3 + (combined % 4) - 1;
    } else merged.push(m);
  }
  if (merged.length < bestLen) {
    bestLen = merged.length;
    best = merged;
  }
}
// Phase-1 enumeration by length L1 (dist1 <= remaining forces progress to G1), pruned by
// depth + totalLB >= bestLen and the cornerSliceMin rem-bound, children ordered by totalLB.
// Implemented as a resumable iterative DFS so L1 levels can round-robin in node slices:
// deep levels (13-15) get explored instead of one level's proof eating the whole budget.
function makeLevel(L1v, twist0, flip0, slice0, cp0, urf0, u10, u20, ep0) {
  const F = (n) => new Int32Array(20);
  const C = () => new Int32Array(20 * 18);
  const lv = {
    L1: L1v, done: false, sp: 1,
    fTwist: F(), fFlip: F(), fSlice: F(), fCp: F(), fUrf: F(), fU1: F(), fU2: F(),
    fLast: F(), fIdx: F(), fN: F(),
    cTwist: C(), cFlip: C(), cSlice: C(), cCp: C(), cUrf: C(), cU1: C(), cU2: C(), cOrd: C(), cScore: C(),
    fMove: F(), epSt: new Int32Array(20 * 12),
  };
  for (let i = 0; i < 12; i++) lv.epSt[i] = ep0[i];
  lv.fTwist[0] = twist0; lv.fFlip[0] = flip0; lv.fSlice[0] = slice0; lv.fCp[0] = cp0;
  lv.fUrf[0] = urf0; lv.fU1[0] = u10; lv.fU2[0] = u20; lv.fLast[0] = 6; lv.fIdx[0] = -1;
  return lv;
}
// Runs one level until its slice (absolute node limit sliceEnd) is spent or it completes.
function runLevel(lv, sliceEnd, seed) {
  const L1v = lv.L1;
  while (lv.sp > 0) {
    const d = lv.sp - 1;
    if (lv.fIdx[d] === -1) {
      if (nodes >= nodeCap) { aborted = true; return; }
      if (nodes >= sliceEnd) return;
      ++nodes;
      const twist = lv.fTwist[d], flip = lv.fFlip[d], slice = lv.fSlice[d], cp = lv.fCp[d];
      const rem = L1v - d;
      const d1 = Math.max(twistSlice[twist * 495 + slice], flipSlice[flip * 495 + slice], flipTwist[twist * 2048 + flip]);
      if (d1 > rem) { lv.sp--; continue; }
      if (L1v + cornerSliceMin[cp] - cornerSliceK * rem >= bestLen) { lv.sp--; continue; }
      if (d + totalLB(twist, flip, slice, cp, lv.fUrf[d], lv.fU1[d], lv.fU2[d]) >= bestLen) { lv.sp--; continue; }
      if (rem === 0) {
        if (d === 0 || !IN2[lv.fMove[d - 1]]) {
          const epA = Array.from(lv.epSt.subarray(d * 12, d * 12 + 12));
          const epc = permRank(epA, 8);
          const spc = slicePermGet({ ep: epA });
          const key = (cp * 40320 + epc) * 24 + spc;
          const cap = bestLen - d - 1;
          // Memo: cap of a completed attempt; -(cap+1) for a sub-budget-aborted attempt
          // (retryable only at a smaller cap, where the proof is cheaper).
          const mv = endpointMemo.get(key);
          const canTry = mv === undefined || (mv >= 0 && cap > mv) || (mv < 0 && cap < -mv - 1);
          if (cap >= 0 && canTry) {
            const d2lb = Math.max(cornerSlice[cp * 24 + spc], edgeSlice[epc * 24 + spc]);
            if (d2lb > cap) {
              endpointMemo.set(key, cap);
            } else {
              for (let i = 0; i < d; i++) path[i] = lv.fMove[i];
              const r = solvePhase2(cp, epc, spc, d === 0 ? 6 : (lv.fMove[d - 1] / 3) | 0, cap, d);
              if (r === -2) endpointMemo.set(key, -(cap + 1));
              else {
                endpointMemo.set(key, cap);
                if (r >= 0) recordSolution(d + r);
              }
            }
          }
        }
        lv.sp--;
        continue;
      }
      // Compute ordered children.
      const urf = lv.fUrf[d], u1 = lv.fU1[d], u2 = lv.fU2[d];
      const next = NEXT1[lv.fLast[d]];
      const n = next.length;
      const b = d * 18;
      const cT = lv.cTwist, cF = lv.cFlip, cS = lv.cSlice, cC = lv.cCp, cU = lv.cUrf, c1 = lv.cU1, c2 = lv.cU2, idx = lv.cOrd, score = lv.cScore;
      const t18 = twist * 18, f18 = flip * 18, s18 = slice * 18, cp18 = cp * 18, u18 = urf * 18, u118 = u1 * 18, u218 = u2 * 18;
      const cornerRem = (cornerSliceK - 1) * (rem - 1);
      for (let k = 0; k < n; k++) {
        const m = next[k];
        const ct = twistMove[t18 + m], cf = flipMove[f18 + m], cs = sliceMove[s18 + m];
        const cc = cornerMove[cp18 + m], cu = urfMove[u18 + m], c1v = urtoulMove[u118 + m], c2v = ubtodfMove[u218 + m];
        cT[b + k] = ct; cF[b + k] = cf; cS[b + k] = cs; cC[b + k] = cc; cU[b + k] = cu; c1[b + k] = c1v; c2[b + k] = c2v;
        const cd1 = Math.max(twistSlice[ct * 495 + cs], flipSlice[cf * 495 + cs], flipTwist[ct * 2048 + cf]);
        let sc = cd1 > rem - 1 ? 999 : Math.max(
          cd1,
          sliceURF[cu * 495 + cs],
          cornerDistAll[cc],
          sliceURtoUL[c1v * 495 + cs],
          sliceUBtoDF[c2v * 495 + cs],
          edge6Phase2[c1v * 1320 + c2v],
          urfPhase2[cu],
          cornerSliceMin[cc] - cornerRem);
        if (seed > 0 && sc < 999) {
          const hsh = (Math.imul(ct, 73856093) ^ Math.imul(cf, 19349663) ^ Math.imul(cs, 83492791) ^ Math.imul(cc, 2971215073) ^ Math.imul(seed, 2654435761)) >>> 0;
          sc = sc * 4 + (hsh % 3);
        }
        score[b + k] = sc;
        idx[b + k] = k;
      }
      for (let i = 1; i < n; i++) {
        const v = idx[b + i], sv = score[b + v];
        let j = i - 1;
        while (j >= 0 && score[b + idx[b + j]] > sv) { idx[b + j + 1] = idx[b + j]; j--; }
        idx[b + j + 1] = v;
      }
      lv.fN[d] = n;
      lv.fIdx[d] = 0;
      continue;
    }
    if (lv.fIdx[d] < lv.fN[d]) {
      const b = d * 18;
      const k = lv.cOrd[b + lv.fIdx[d]++];
      const m = NEXT1[lv.fLast[d]][k];
      lv.fMove[d] = m;
      const q = moveEp[m];
      const eb = d * 12, nb = (d + 1) * 12;
      for (let i = 0; i < 12; i++) lv.epSt[nb + i] = lv.epSt[eb + q[i]];
      const nd = d + 1;
      lv.fTwist[nd] = lv.cTwist[b + k]; lv.fFlip[nd] = lv.cFlip[b + k]; lv.fSlice[nd] = lv.cSlice[b + k];
      lv.fCp[nd] = lv.cCp[b + k]; lv.fUrf[nd] = lv.cUrf[b + k]; lv.fU1[nd] = lv.cU1[b + k]; lv.fU2[nd] = lv.cU2[b + k];
      lv.fLast[nd] = (m / 3) | 0; lv.fIdx[nd] = -1;
      lv.sp++;
      continue;
    }
    lv.sp--;
  }
  lv.done = true;
}
function makeDirState(st) {
  const twist0 = twistGet(st.co), flip0 = flipGet(st.eo), slice0 = sliceGet(st.ep), cp0 = permRank(st.cp, 8), urf0 = urfGet(st), u10 = edge3Get(st.ep, 0), u20 = edge3Get(st.ep, 3);
  const d1min = Math.max(twistSlice[twist0 * 495 + slice0], flipSlice[flip0 * 495 + slice0], flipTwist[twist0 * 2048 + flip0]);
  const lbRoot = totalLB(twist0, flip0, slice0, cp0, urf0, u10, u20);
  return { st, twist0, flip0, slice0, cp0, urf0, u10, u20, d1min, best: null, bestLen: 32, memo: new Map(), nodesUsed: 0, proven: false, lbRoot, weight: 0, slice2: 0 };
}
// Runs one ordering pass over a direction for at most `slice` additional search nodes.
// Fresh levels per pass: a different child ordering explores a different slice of the tree
// first, while the endpoint memo and incumbent persist across passes.
function runDir(ds, slice) {
  best = ds.best;
  bestLen = ds.bestLen;
  endpointMemo = ds.memo;
  nodes = ds.nodesUsed;
  nodeCap = nodes + slice;
  aborted = false;
  let allDone = true;
  for (let L = ds.d1min; L <= 15; L++) {
    if (L >= bestLen) break;
    const lv = makeLevel(L, ds.twist0, ds.flip0, ds.slice0, ds.cp0, ds.urf0, ds.u10, ds.u20, ds.st.ep);
    runLevel(lv, nodeCap, 0);
    if (!lv.done) allDone = false;
    if (aborted) break;
  }
  ds.best = best;
  ds.bestLen = bestLen;
  ds.nodesUsed = nodes;
  if (allDone && !aborted) ds.proven = true;
  return ds;
}
function invertState(st) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) cp[st.cp[i]] = i;
  for (let i = 0; i < 8; i++) co[i] = (3 - st.co[cp[i]]) % 3;
  for (let i = 0; i < 12; i++) ep[st.ep[i]] = i;
  for (let i = 0; i < 12; i++) eo[i] = st.eo[ep[i]];
  return { cp, co, ep, eo };
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const FACES = 'URFDLB';
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
initTables();
const jobs = [];
for (const id of readdirSync(I).sort()) {
  const st = parseCube(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  // The inverse cube often admits a shorter phase split; search both directions.
  jobs.push({ id, fwd: makeDirState(st), inv: makeDirState(invertState(st)) });
}
// Sequential per-cube search: forward direction, then the inverse cube (skipped when the
// forward result already reached its root lower bound, i.e. is provably optimal).
let used = 0;
for (const j of jobs) {
  runDir(j.fwd, Math.min(NODE_BUDGET, GLOBAL_CAP - used));
  used += j.fwd.nodesUsed;
  if (j.fwd.bestLen > j.fwd.lbRoot) {
    runDir(j.inv, Math.min(NODE_BUDGET, GLOBAL_CAP - used));
    used += j.inv.nodesUsed;
  }
}
for (const j of jobs) {
  const invSol = (j.inv.best ?? []).slice().reverse().map((m) => ((m / 3) | 0) * 3 + (2 - (m % 3)));
  const sol = invSol.length && invSol.length < (j.fwd.best ?? []).length ? invSol : (j.fwd.best ?? []);
  mkdirSync(join(O, j.id), { recursive: true });
  writeFileSync(join(O, j.id, 'solution.txt'), sol.map(moveName).join(' ') + '\n');
}
