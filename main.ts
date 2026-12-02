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
function buildPruning(size, neigh) {
  const dist = new Uint8Array(size).fill(255);
  dist[0] = 0;
  let frontier = [0], d = 0;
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
let twistMove, flipMove, sliceMove, cornerMove, edgeMove, slicePermMove;
let twistSlice, flipSlice, cornerSlice, edgeSlice;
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
}

// ---- search ----
const path = new Int8Array(64);
const epStack = [];
for (let i = 0; i < 32; i++) epStack.push(new Array(12));
let best = null, bestLen = 32, d1Target = 0, aborted = false;
const firstOnly = true;

function phase2(depth, limit, cp, ep, sp, last, base) {
  const d2 = Math.max(cornerSlice[cp * 24 + sp], edgeSlice[ep * 24 + sp]);
  if (d2 === 0) return depth;
  if (depth + d2 > limit) return -1;
  const next = NEXT2[last];
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    path[base + depth] = m;
    const r = phase2(depth + 1, limit, cornerMove[cp * 18 + m], edgeMove[ep * 18 + m], slicePermMove[sp * 18 + m], (m / 3) | 0, base);
    if (r >= 0) return r;
  }
  return -1;
}
function solvePhase2(cp, ep, sp, last, cap, base) {
  const d2lb = Math.max(cornerSlice[cp * 24 + sp], edgeSlice[ep * 24 + sp]);
  for (let limit = d2lb; limit <= cap; limit++) {
    const r = phase2(0, limit, cp, ep, sp, last, base);
    if (r >= 0) return r;
  }
  return -1;
}
function phase1(depth, twist, flip, slice, cp, last) {
  const rem = d1Target - depth;
  const d1 = Math.max(twistSlice[twist * 495 + slice], flipSlice[flip * 495 + slice]);
  if (d1 > rem) return;
  if (depth === d1Target) {
    if (depth === 0 || !IN2[path[depth - 1]]) {
      const epA = epStack[depth];
      const epc = permRank(epA, 8);
      const spc = slicePermGet({ ep: epA });
      const d2lb = Math.max(cornerSlice[cp * 24 + spc], edgeSlice[epc * 24 + spc]);
      if (depth + d2lb < bestLen) {
        const r = solvePhase2(cp, epc, spc, depth === 0 ? 6 : (path[depth - 1] / 3) | 0, bestLen - depth - 1, depth);
        if (r >= 0) {
          bestLen = depth + r;
          best = Array.from(path.subarray(0, bestLen));
          if (firstOnly) aborted = true;
        }
      }
    }
    return;
  }
  const next = NEXT1[last];
  const epCur = epStack[depth], epNext = epStack[depth + 1];
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    path[depth] = m;
    const q = moveEp[m];
    for (let i = 0; i < 12; i++) epNext[i] = epCur[q[i]];
    phase1(depth + 1, twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], cornerMove[cp * 18 + m], (m / 3) | 0);
    if (aborted) return;
  }
}
function solveCube(st) {
  const twist0 = twistGet(st.co), flip0 = flipGet(st.eo), slice0 = sliceGet(st.ep), cp0 = permRank(st.cp, 8);
  for (let i = 0; i < 12; i++) epStack[0][i] = st.ep[i];
  const d1min = Math.max(twistSlice[twist0 * 495 + slice0], flipSlice[flip0 * 495 + slice0]);
  for (const cap of [23, 32]) {
    best = null;
    bestLen = cap;
    aborted = false;
    for (d1Target = d1min; d1Target < bestLen && !aborted; d1Target++) phase1(0, twist0, flip0, slice0, cp0, 6);
    if (best !== null) return best;
  }
  return [];
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const FACES = 'URFDLB';
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
initTables();
for (const id of readdirSync(I).sort()) {
  const st = parseCube(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  const sol = solveCube(st);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), sol.map(moveName).join(' ') + '\n');
}
