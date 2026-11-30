// V5 six-axis NISS two-phase solver — Builder V5.
// Pure TypeScript (erasable syntax only), stdlib only, no network.
// Builds on the V4-A Kociemba optimal-mode design (own code) with three
// upgrades: (1) ALL THREE phase-1 pair tables are symmetry-maximised
// — (slice, twist) over all 16 UD-axis symmetries, (slice, flip) and
// the combined corner-orientation x edge-orientation (twist x flip)
// table over the 8 non-x/z-swapping symmetries (flip is only a
// function of flip alone under those 8); (2) the sweep is node-capped
// so it only secures a solution, and the bulk of the budget goes to
// total-length-targeted improvement rounds (IDA* on total length,
// phase-1 depth <= 13, first solution <= target) — the cheap way to
// reach the deep phase-1 depths the hardest cubes need, which the old
// enumerate-every-G1-state deepen phase could not afford.
// Node-count budgets only — no clock, no environment variation.
// Strategy: full Kociemba optimal search — iterative-deepening-free single
// pass over total length with a strictly-decreasing best bound, pruning
// tables built at startup by BFS (slice/twist, slice/flip for phase 1;
// corner/slice, edge/slice for phase 2), 6 whole-cube orientations + NISS
// (inverse scramble) for finding short solutions early. Node-count budgets
// only — no clock, no environment variation — so two runs are byte-identical.
// Phase-1 search stops at first G1 hit (standard Kociemba optimal solver);
// phase-2 search per G1 state returns that state's exact optimal length
// (cached across cubes) when it runs to completion.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const MOVE_NAMES = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) MOVE_NAMES.push(FACES[f] + ['', '2', "'"][p]);
const moveName = (m) => MOVE_NAMES[m];
const faceOf = (m) => (m / 3) | 0;
// Phase-2 moves: U,U2,U', D,D2,D', R2, L2, F2, B2
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

// ---- Cube model (cubie form). Quarter-turn tables are the published
// face-turn definitions (generator/subject/cube.mjs header): corners
// URF,UFL,ULB,UBR,DFR,DLF,DBL,DRB; edges UR,UF,UL,UB,DR,DF,DL,DB,FR,FL,BL,BR.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const ID_CP = [0, 1, 2, 3, 4, 5, 6, 7];
const ID_EP = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
const ZERO8 = [0, 0, 0, 0, 0, 0, 0, 0];
const ZERO12 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];

// Multiply cubie state (cp,co,ep,eo) by a quarter-turn move table m.
function mulMove(cp, co, ep, eo, m) {
  const ncp = new Array(8); const nco = new Array(8);
  const nep = new Array(12); const neo = new Array(12);
  for (let to = 0; to < 8; to++) { const fr = m.cp[to]; ncp[to] = cp[fr]; nco[to] = (co[fr] + m.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const fr = m.ep[to]; nep[to] = ep[fr]; neo[to] = (eo[fr] + m.eo[to]) % 2; }
  return [ncp, nco, nep, neo];
}
// The 18 moves (face*3+power) as cubie tables, by composing quarter turns.
const M_CP = []; const M_CO = []; const M_EP = []; const M_EO = [];
for (let f = 0; f < 6; f++) {
  let cp = ID_CP.slice(); let co = ZERO8.slice(); let ep = ID_EP.slice(); let eo = ZERO12.slice();
  for (let p = 0; p < 3; p++) {
    const r = mulMove(cp, co, ep, eo, BASIC[f]); cp = r[0]; co = r[1]; ep = r[2]; eo = r[3];
    M_CP.push(cp.slice()); M_CO.push(co.slice()); M_EP.push(ep.slice()); M_EO.push(eo.slice());
  }
}
// Apply move m (0..17) to a cubie state given as 4 arrays; returns new arrays.
function applyMove(cp, co, ep, eo, m) { return mulMove(cp, co, ep, eo, { cp: M_CP[m], co: M_CO[m], ep: M_EP[m], eo: M_EO[m] }); }
function applyMoves(cp, co, ep, eo, moves) {
  let s = [cp, co, ep, eo];
  for (const m of moves) s = applyMove(s[0], s[1], s[2], s[3], m);
  return s;
}
function isSolved(cp, co, ep, eo) {
  for (let i = 0; i < 8; i++) if (cp[i] !== i || co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (ep[i] !== i || eo[i] !== 0) return false;
  return true;
}

// ---- Facelet parsing (Kociemba order U,R,F,D,L,B, 54 letters).
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8); const co = new Array(8); const ep = new Array(12); const eo = new Array(12);
  const seenC = new Set(); const seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]]; const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b); let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); ep[i] = j; eo[i] = o;
  }
  const c = [cp, co, ep, eo];
  if (toFacelets(c) !== s) return null;
  return c;
}
function toFacelets(c) {
  const cp = c[0]; const co = c[1]; const ep = c[2]; const eo = c[3];
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + co[i]) % 3]] = CORNER_COLOR[cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + eo[i]) % 2]] = EDGE_COLOR[ep[i]][n];
  return out.join('');
}
function inverseCubie(c) {
  const cp = c[0]; const co = c[1]; const ep = c[2]; const eo = c[3];
  const icp = new Array(8); const ico = new Array(8); const iep = new Array(12); const ieo = new Array(12);
  for (let i = 0; i < 8; i++) { icp[cp[i]] = i; ico[cp[i]] = (3 - co[i]) % 3; }
  for (let i = 0; i < 12; i++) { iep[ep[i]] = i; ieo[ep[i]] = eo[i]; }
  return [icp, ico, iep, ieo];
}

// ---- Whole-cube rotations via 3D facelet coordinates.
// Facelet (face, r, c): position p and outward normal n. Rotations send
// U to each of the 6 faces: identity, Rx90 (U->F), Rx180 (U->D),
// Rx270 (U->B), Rz90 (U->L), Rz270 (U->R).
function faceletPN(face, r, c) {
  if (face === 0) return [[c - 1, 1, r - 1], [0, 1, 0]];
  if (face === 1) return [[1, 1 - r, 1 - c], [1, 0, 0]];
  if (face === 2) return [[c - 1, 1 - r, 1], [0, 0, 1]];
  if (face === 3) return [[c - 1, -1, 1 - r], [0, -1, 0]];
  if (face === 4) return [[-1, 1 - r, c - 1], [-1, 0, 0]];
  return [[1 - c, 1 - r, -1], [0, 0, -1]];
}
function faceFromNormal(n) {
  if (n[1] === 1) return 0; if (n[0] === 1) return 1; if (n[2] === 1) return 2;
  if (n[1] === -1) return 3; if (n[0] === -1) return 4; return 5;
}
function rcFromP(face, p) {
  if (face === 0) return [p[2] + 1, p[0] + 1];
  if (face === 1) return [1 - p[1], 1 - p[2]];
  if (face === 2) return [1 - p[1], p[0] + 1];
  if (face === 3) return [1 - p[2], p[0] + 1];
  if (face === 4) return [1 - p[1], p[2] + 1];
  return [1 - p[1], 1 - p[0]];
}
const ROT_MATS = [
  (x, y, z) => [x, y, z],
  (x, y, z) => [x, -z, y],
  (x, y, z) => [x, -y, -z],
  (x, y, z) => [x, z, -y],
  (x, y, z) => [-y, x, z],
  (x, y, z) => [y, -x, z],
];
// Returns { str, relabel } where relabel[oldFace] = newFace; the rotated
// cube's face f holds the physical face relabel^-1(f) of the original.
function rotateFacelets(s, mat) {
  const out = new Array(54);
  const relabel = new Array(6);
  for (let f = 0; f < 6; f++) {
    const pn = faceletPN(f, 1, 1)[1];
    relabel[f] = faceFromNormal(mat(pn[0], pn[1], pn[2]));
  }
  for (let face = 0; face < 6; face++) {
    for (let r = 0; r < 3; r++) {
      for (let c = 0; c < 3; c++) {
        const pn = faceletPN(face, r, c);
        const p2 = mat(pn[0][0], pn[0][1], pn[0][2]);
        const n2 = mat(pn[1][0], pn[1][1], pn[1][2]);
        const nf = faceFromNormal(n2);
        const rc = rcFromP(nf, p2);
        out[nf * 9 + rc[0] * 3 + rc[1]] = FACES[relabel[FACES.indexOf(s[face * 9 + r * 3 + c])]];
      }
    }
  }
  return { str: out.join(''), relabel };
}
function invertMoves(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    out[i] = m % 3 === 1 ? m : m + (m % 3 === 0 ? 2 : -2);
  }
  return out;
}

// ---- Coordinates ----
// twist 0..2186 (co[0..6] base 3), flip 0..2047 (eo[0..10] base 2),
// slice 0..494 (positions of the 4 slice edges FR,FL,BL,BR among 12),
// corner perm 0..40319, UD-edge perm 0..40319, slice perm 0..23.
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const COMB = [];
for (let n = 0; n <= 12; n++) { COMB.push(new Array(13).fill(0)); for (let k = 0; k <= 12; k++) COMB[n][k] = k === 0 || k === n ? 1 : k > n ? 0 : COMB[n - 1][k - 1] + COMB[n - 1][k]; }
function encodeTwist(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function decodeTwist(t) { const co = new Array(8); let s = 0; for (let i = 6; i >= 0; i--) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; } co[7] = (3 - (s % 3)) % 3; return co; }
function encodeFlip(eo) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
function decodeFlip(f) { const eo = new Array(12); let s = 0; for (let i = 10; i >= 0; i--) { eo[i] = f & 1; s += eo[i]; f >>= 1; } eo[11] = s % 2; return eo; }
function encodeSlice(ep) {
  // Slice coordinate, 0 at solved: positions of the 4 slice edges
  // (FR,FL,BL,BR) among the 12 edge slots, ranked so the solved
  // positions {8,9,10,11} give 0.
  let idx = 0; let j = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { idx += COMB[i][j + 1]; j++; }
  return 494 - idx;
}
function decodeSlice(idx) {
  idx = 494 - idx;
  const pos = new Array(4);
  for (let j = 3; j >= 0; j--) { let p = j; while (COMB[p + 1][j + 1] <= idx) p++; pos[j] = p; idx -= COMB[p][j + 1]; }
  // pos[] holds the 4 slice positions; place slice edges 8..11 there in order,
  // UD edges 0..7 in the remaining positions in order.
  const out = new Array(12); let u = 0; let s = 0;
  for (let i = 0; i < 12; i++) { if (s < 4 && pos[s] === i) { out[i] = 8 + s; s++; } else { out[i] = u; u++; } }
  return out;
}
function encodePerm(p, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++; idx += c * FACT[n - 1 - i]; }
  return idx;
}
function decodePerm(idx, n) {
  const avail = []; for (let i = 0; i < n; i++) avail.push(i);
  const out = new Array(n);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const q = (idx / f) | 0; idx -= q * f; out[i] = avail.splice(q, 1)[0]; }
  return out;
}
function coordsOf(c) {
  const cp = c[0]; const co = c[1]; const ep = c[2]; const eo = c[3];
  const ud = ep.slice(0, 8);
  const sp = ep.slice(8).map((v) => v - 8);
  return { tw: encodeTwist(co), fl: encodeFlip(eo), sl: encodeSlice(ep), cp: encodePerm(cp, 8), ep: encodePerm(ud, 8), sp: encodePerm(sp, 4) };
}

// ---- Coordinate move tables (flat Uint16Array, index coord*18+m) ----
function buildCoordTables() {
  const twM = new Uint16Array(2187 * 18); const flM = new Uint16Array(2048 * 18); const slM = new Uint16Array(495 * 18);
  const cpM = new Uint16Array(40320 * 18);
  for (let t = 0; t < 2187; t++) {
    const co = decodeTwist(t);
    for (let m = 0; m < 18; m++) { const r = applyMove(ID_CP, co, ID_EP, ZERO12, m); twM[t * 18 + m] = encodeTwist(r[1]); }
  }
  for (let f = 0; f < 2048; f++) {
    const eo = decodeFlip(f);
    for (let m = 0; m < 18; m++) { const r = applyMove(ID_CP, ZERO8, ID_EP, eo, m); flM[f * 18 + m] = encodeFlip(r[3]); }
  }
  for (let s = 0; s < 495; s++) {
    const ep = decodeSlice(s);
    for (let m = 0; m < 18; m++) { const r = applyMove(ID_CP, ZERO8, ep, ZERO12, m); slM[s * 18 + m] = encodeSlice(r[2]); }
  }
  for (let p = 0; p < 40320; p++) {
    const cp = decodePerm(p, 8);
    for (let m = 0; m < 18; m++) { const r = applyMove(cp, ZERO8, ID_EP, ZERO12, m); cpM[p * 18 + m] = encodePerm(r[0], 8); }
  }
  return { twM, flM, slM, cpM };
}
// Phase-2-only move tables (flat, index coord*10+k over P2_MOVES). The
// UD-edge and slice permutations are only closed under phase-2 moves, so
// these are built directly from representatives under P2 moves.
function buildPhase2Tables() {
  const cp2 = new Uint16Array(40320 * 10); const ep2 = new Uint16Array(40320 * 10); const sp2 = new Uint16Array(24 * 10);
  for (let p = 0; p < 40320; p++) {
    const cp = decodePerm(p, 8);
    for (let k = 0; k < 10; k++) { const r = applyMove(cp, ZERO8, ID_EP, ZERO12, P2_MOVES[k]); cp2[p * 10 + k] = encodePerm(r[0], 8); }
  }
  for (let p = 0; p < 40320; p++) {
    const ep = decodePerm(p, 8).concat([8, 9, 10, 11]);
    for (let k = 0; k < 10; k++) { const r = applyMove(ID_CP, ZERO8, ep, ZERO12, P2_MOVES[k]); ep2[p * 10 + k] = encodePerm(r[2].slice(0, 8), 8); }
  }
  for (let p = 0; p < 24; p++) {
    const ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(decodePerm(p, 4).map((v) => v + 8));
    for (let k = 0; k < 10; k++) { const r = applyMove(ID_CP, ZERO8, ep, ZERO12, P2_MOVES[k]); sp2[p * 10 + k] = encodePerm(r[2].slice(8).map((v) => v - 8), 4); }
  }
  return { cp2, ep2, sp2 };
}
// BFS pruning table over pairs (a in 0..nA-1, b in 0..nB-1), index a*nB+b.
// moveA/moveB are flat tables of width nMoves.
function bfsPrune(nA, nB, moveA, moveB, nMoves) {
  const size = nA * nB;
  const dist = new Int8Array(size);
  dist.fill(-1);
  const q = new Int32Array(size);
  dist[0] = 0; q[0] = 0;
  let head = 0; let tail = 1;
  while (head < tail) {
    const s = q[head++];
    const a = (s / nB) | 0; const b = s - a * nB;
    const d = dist[s];
    const baseA = a * nMoves; const baseB = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = moveA[baseA + m] * nB + moveB[baseB + m];
      if (dist[ns] < 0) { dist[ns] = d + 1; q[tail++] = ns; }
    }
  }
  return dist;
}
function initTables() {
  const t = buildCoordTables();
  const p2t = buildPhase2Tables();
  const p1t0 = bfsPrune(495, 2187, t.slM, t.twM, 18);  // slice x twist
  const p1f0 = bfsPrune(495, 2048, t.slM, t.flM, 18);  // slice x flip
  const pTF0 = bfsPrune(2187, 2048, t.twM, t.flM, 18);  // twist x flip
  const p2c = bfsPrune(40320, 24, p2t.cp2, p2t.sp2, 10); // corner perm x slice perm
  const p2e = bfsPrune(40320, 24, p2t.ep2, p2t.sp2, 10); // UD edge perm x slice perm
  // Symmetry-maximised phase-1 pair tables (tighter admissible bounds).
  // The 16 UD-axis symmetries preserve G1, so the phase-1 distance is
  // invariant under them, and each pair distance is likewise invariant;
  // the max over the 16 of a pair bound is therefore still a lower bound
  // on the phase-1 distance, strictly tighter than the plain bound.
  // V4-A maximised only (slice, twist); V5 maximises all three pairs —
  // the (twist, flip) pair is the combined corner-orientation +
  // edge-orientation table, and maximising it over symmetries is the
  // strongest cheap phase-1 bound available at this table size.
  const sym = buildSymMaps();
  const p1t = symMaxTable(495, 2187, p1t0, sym.symSl, sym.symTw);
  // Flip is a function of flip alone ONLY under the 8 non-x/z-swapping
  // symmetries (indices 0-3, 8-11): under an x/z swap the image flip
  // depends on the edge permutation too, so maximising over all 16
  // overestimates and prunes valid solutions (diagnosed 2026-12-01:
  // symFl mismatched exactly on symmetries 4-7, 12-15). The twist x
  // flip table is maximised over those same 8.
  const FL_SYMS = [0, 1, 2, 3, 8, 9, 10, 11];
  const p1f = symMaxTable(495, 2048, p1f0, sym.symSl, sym.symFl, FL_SYMS);
  const pTF = symMaxTable(2187, 2048, pTF0, sym.symTw, sym.symFl, FL_SYMS);
  return { ...t, ...p2t, p1t, p1f, pTF, p2c, p2e };
}

// ---- Symmetry-enhanced phase-1 bound ----
// The 16 symmetries preserving the UD axis (y -> +/-y, (x,z) any signed
// permutation) preserve G1, so the phase-1 distance is invariant under
// them. The max over the 16 of a pair bound is therefore still a lower
// bound on the phase-1 distance, and strictly tighter than the plain
// bound. We precompute symmetry-maximised pair tables so the search still
// needs only three lookups per node.
const SYM_MATS = [];
for (const ys of [1, -1]) {
  for (const [ax, az, bx, bz] of [[1, 0, 0, 1], [1, 0, 0, -1], [-1, 0, 0, 1], [-1, 0, 0, -1], [0, 1, 1, 0], [0, 1, -1, 0], [0, -1, 1, 0], [0, -1, -1, 0]]) {
    SYM_MATS.push((x, y, z) => [ax * x + az * z, ys * y, bx * x + bz * z]);
  }
}
// Facelet permutation + colour relabel for a 3D symmetry matrix.
function symPerm(mat) {
  const perm = new Array(54);
  const relabel = new Array(6);
  for (let f = 0; f < 6; f++) {
    const n = faceletPN(f, 1, 1)[1];
    relabel[f] = faceFromNormal(mat(n[0], n[1], n[2]));
  }
  for (let face = 0; face < 6; face++) {
    for (let r = 0; r < 3; r++) {
      for (let c = 0; c < 3; c++) {
        const pn = faceletPN(face, r, c);
        const p2 = mat(pn[0][0], pn[0][1], pn[0][2]);
        const n2 = mat(pn[1][0], pn[1][1], pn[1][2]);
        const nf = faceFromNormal(n2);
        const rc = rcFromP(nf, p2);
        perm[face * 9 + r * 3 + c] = nf * 9 + rc[0] * 3 + rc[1];
      }
    }
  }
  return { perm, relabel };
}
function applySym(s, perm, relabel) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[perm[i]] = FACES[relabel[FACES.indexOf(s[i])]];
  return out.join('');
}
// Lean parse of a facelet string into (twist, flip, slice) only.
function parseCoordsLight(s) {
  const co = new Array(8); const eo = new Array(12); const ep = new Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]]; const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); eo[i] = 1; } else eo[i] = 0;
    ep[i] = j;
  }
  return { tw: encodeTwist(co), fl: encodeFlip(eo), sl: encodeSlice(ep) };
}
function buildSymMaps() {
  const symTw = []; const symFl = []; const symSl = [];
  for (const mat of SYM_MATS) {
    const pr = symPerm(mat);
    const tw = new Uint16Array(2187); const fl = new Uint16Array(2048); const sl = new Uint16Array(495);
    for (let v = 0; v < 2187; v++) tw[v] = parseCoordsLight(applySym(toFacelets([ID_CP, decodeTwist(v), ID_EP, ZERO12]), pr.perm, pr.relabel)).tw;
    for (let v = 0; v < 2048; v++) fl[v] = parseCoordsLight(applySym(toFacelets([ID_CP, ZERO8, ID_EP, decodeFlip(v)]), pr.perm, pr.relabel)).fl;
    for (let v = 0; v < 495; v++) sl[v] = parseCoordsLight(applySym(toFacelets([ID_CP, ZERO8, decodeSlice(v), ZERO12]), pr.perm, pr.relabel)).sl;
    symTw.push(tw); symFl.push(fl); symSl.push(sl);
  }
  return { symTw, symFl, symSl };
}
function symMaxTable(nA, nB, tab, symA, symB, indices) {
  const idx = indices === undefined ? [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : indices;
  let tabMax = 0;
  for (let i = 0; i < nA * nB; i++) if (tab[i] > tabMax) tabMax = tab[i];
  const out = new Int8Array(nA * nB);
  for (let a = 0; a < nA; a++) {
    for (let b = 0; b < nB; b++) {
      let m = 0;
      for (let si = 0; si < idx.length; si++) {
        const s = idx[si];
        const v = tab[symA[s][a] * nB + symB[s][b]];
        if (v > m) { m = v; if (m >= tabMax) break; }
      }
      out[a * nB + b] = m;
    }
  }
  return out;
}

// ---- Optimal search ----
let T = null; // tables
const S = {
  nodes: 0, nodeLimit: 0, aborted: false, stopNow: false, stopAtFirst: false,
  bestTotal: 99, bestPath: [],
  p2best: 99, p2saved: new Int8Array(24), p2savedLen: 0,
  cache: new Map(),
  rootEp: null,
  p1n: 0, p2n: 0, g1n: 0, maxP1: 99, levelP: 99, p2StopFirst: false, p2Stop: false,
};
const path1 = new Int8Array(24);
const path2 = new Int8Array(24);
// Scratch for move ordering (single-threaded use only).
// Per-depth scratch for the DFS ordering and child coordinates. These
// MUST be per-depth (indexed by depth*width): the recursion overwrites
// them at every level, so a single shared array corrupts the parent's
// ordering and recorded path after a child returns.
const oK = new Int8Array(25 * 18); const oB = new Int8Array(25 * 18);
const cTw = new Uint16Array(25 * 18); const cFl = new Uint16Array(25 * 18); const cSl = new Uint16Array(25 * 18);
const cCp = new Uint16Array(25 * 18);
const oK2 = new Int8Array(25 * 10); const oB2 = new Int8Array(25 * 10);
const cCp2 = new Uint16Array(25 * 10); const cEp2 = new Uint16Array(25 * 10); const cSp2 = new Uint16Array(25 * 10);
// Edge-permutation replay for G1 nodes: instead of maintaining the full
// 12-edge permutation down every phase-1 branch (12 ops per child —
// measured 2026-12-01 as the main per-node cost gap vs V4-B), the
// UD-edge / slice permutations of a G1 state are derived by replaying
// the phase-1 prefix (path1[0..depth)) from the run's root edge
// permutation on ping-pong scratch buffers. G1 nodes are rare enough
// that the replay is far cheaper than maintaining the stack.
const repEpA = new Array(12);
const repEpB = new Array(12);
function g1EpSp(depth) {
  let ep = repEpA; let ep2 = repEpB;
  for (let i = 0; i < 12; i++) ep[i] = S.rootEp[i];
  for (let d = 0; d < depth; d++) {
    const mEp = M_EP[path1[d]];
    for (let to = 0; to < 12; to++) ep2[to] = ep[mEp[to]];
    const t = ep; ep = ep2; ep2 = t;
  }
  return [encodePerm(ep.slice(0, 8), 8), encodePerm(ep.slice(8).map((v) => v - 8), 4)];
}

// Phase-2 DFS: from a G1 state (cp,ep,sp), find the shortest G1-move
// sequence to solved with length < S.p2best. On clean completion the
// result is that state's exact optimal phase-2 length.
function searchP2(cp, ep, sp, depth, lastFace) {
  if (S.stopNow || S.aborted || S.p2Stop) return;
  S.nodes++; S.p2n++;
  if (S.nodes > S.nodeLimit) { S.aborted = true; return; }
  if (cp === 0 && ep === 0 && sp === 0) {
    if (depth < S.p2best) {
      S.p2best = depth;
      for (let i = 0; i < depth; i++) S.p2saved[i] = path2[i];
      S.p2savedLen = depth;
      if (S.stopAtFirst) S.stopNow = true;
      if (S.p2StopFirst) S.p2Stop = true;
    }
    return;
  }
  const b = Math.max(T.p2c[cp * 24 + sp], T.p2e[ep * 24 + sp]);
  if (depth + b >= S.p2best) return;
  const d10 = depth * 10;
  let n = 0;
  for (let k = 0; k < 10; k++) {
    const m = P2_MOVES[k]; const f = faceOf(m);
    if (f === lastFace) continue;
    if (lastFace < 3 && f === lastFace + 3) continue;
    const ncp = T.cp2[cp * 10 + k]; const nep = T.ep2[ep * 10 + k]; const nsp = T.sp2[sp * 10 + k];
    cCp2[d10 + k] = ncp; cEp2[d10 + k] = nep; cSp2[d10 + k] = nsp;
    const nb = Math.max(T.p2c[ncp * 24 + nsp], T.p2e[nep * 24 + nsp]);
    // Prune at GENERATION, before recursing: a child whose phase-2
    // completion alone reaches the incumbent cannot improve it, and
    // recursing just to prune it at entry inflates the node count ~7x
    // (measured 2026-12-01: 95k phase-2 nodes for 24 G1 nodes vs
    // V4-B's 14k — V4-B prunes at generation).
    if (depth + 1 + nb >= S.p2best) continue;
    let j = n;
    while (j > 0 && oB2[d10 + j - 1] > nb) { oK2[d10 + j] = oK2[d10 + j - 1]; oB2[d10 + j] = oB2[d10 + j - 1]; j--; }
    oK2[d10 + j] = k; oB2[d10 + j] = nb; n++;
  }
  for (let i = 0; i < n; i++) {
    if (S.stopNow || S.aborted || S.p2Stop) return;
    const k = oK2[d10 + i];
    path2[depth] = P2_MOVES[k];
    searchP2(cCp2[d10 + k], cEp2[d10 + k], cSp2[d10 + k], depth + 1, faceOf(P2_MOVES[k]));
  }
}

// Phase-1 DFS: enumerate phase-1 prefixes; at each G1 state run phase 2.
// Seeks a total solution strictly shorter than S.bestTotal. A completed
// run (no abort) proves S.bestTotal optimal for this orientation.
// ep/sp (UD-edge and slice permutations) are derived by replaying the
// phase-1 prefix (g1EpSp) at G1 nodes, where the slice edges are exactly
// in slots 8..11.
function searchP1(tw, fl, sl, cp, depth, lastFace, bound) {
  if (S.stopNow || S.aborted) return;
  S.nodes++; S.p1n++;
  if (S.nodes > S.nodeLimit) { S.aborted = true; return; }
  // The node's phase-1 bound is passed down from the parent (computed
  // once at generation), not recomputed here — recomputing it at every
  // node cost ~3 lookups per node for nothing.
  if (depth + bound > S.levelP) return;
  if (depth >= S.bestTotal) return;
  if (tw === 0 && fl === 0 && sl === 0) {
    S.g1n++;
    const epsp = g1EpSp(depth);
    const ep = epsp[0];
    const sp = epsp[1];
    const limit = S.bestTotal - depth;
    const key = (cp * 40320 + ep) * 24 + sp;
    const hit = S.cache.get(key);
    if (hit !== undefined) {
      if (hit.len < limit) {
        S.bestTotal = depth + hit.len;
        const bp = new Array(depth);
        for (let i = 0; i < depth; i++) bp[i] = path1[i];
        S.bestPath = bp.concat(hit.path);
        if (S.stopAtFirst) S.stopNow = true;
      }
    } else {
      const b2 = Math.max(T.p2c[cp * 24 + sp], T.p2e[ep * 24 + sp]);
      if (b2 < limit) {
        S.p2best = limit; S.p2savedLen = 0; S.p2Stop = false;
        searchP2(cp, ep, sp, 0, -1);
        if (!S.aborted && S.p2best < limit) {
          const p = new Array(S.p2best);
          for (let i = 0; i < S.p2best; i++) p[i] = S.p2saved[i];
          // Exact optimal phase-2 length only when the search ran to completion.
          if (!S.stopAtFirst && !S.p2StopFirst) S.cache.set(key, { len: S.p2best, path: p });
          S.bestTotal = depth + S.p2best;
          const bp = new Array(depth);
          for (let i = 0; i < depth; i++) bp[i] = path1[i];
          S.bestPath = bp.concat(p);
          if (S.stopAtFirst) S.stopNow = true;
        }
      }
    }
    // FALL THROUGH: a phase-1 prefix may pass through G1 and re-enter
    // it later, and the short split of a solution may live at that
    // re-entry, not at the first entry. Stopping here (as V4-A did)
    // misses those solutions — e.g. practice i004's optimal 15, which
    // V4-B finds because its phase 1 expands below G1 nodes. The
    // depth cap and the stopNow/abort checks below still bound this.
  }
  if (S.stopNow || S.aborted) return;
  // Phase-1 depth cap: do not extend prefixes beyond maxP1.
  if (depth >= S.maxP1) return;
  const d18 = depth * 18;
  let n = 0;
  for (let m = 0; m < 18; m++) {
    const f = faceOf(m);
    if (f === lastFace) continue;
    if (lastFace < 3 && f === lastFace + 3) continue;
    const ntw = T.twM[tw * 18 + m]; const nfl = T.flM[fl * 18 + m]; const nsl = T.slM[sl * 18 + m];
    // Twist x flip bound first: it alone prunes many children, saving
    // the other two lookups and the corner-perm lookup for them.
    const a1 = T.pTF[ntw * 2048 + nfl];
    if (depth + 1 + a1 > S.levelP) continue;
    if (depth + 1 + a1 >= S.bestTotal) continue;
    const ncp = T.cpM[cp * 18 + m];
    cTw[d18 + m] = ntw; cFl[d18 + m] = nfl; cSl[d18 + m] = nsl; cCp[d18 + m] = ncp;
    const nb = Math.max(a1, T.p1t[nsl * 2187 + ntw], T.p1f[nsl * 2048 + nfl]);
    // Prune at GENERATION (see searchP2): a child whose phase-1
    // completion alone exceeds the phase-1 cap, or reaches the
    // incumbent total, cannot improve the answer. Recursing just to
    // prune it at entry inflated the node count ~13x (measured
    // 2026-12-01: 10,106 phase-1 nodes vs V4-B's 788 for the same
    // task) and made every node cap effectively 10x smaller.
    if (depth + 1 + nb > S.levelP) continue;
    if (depth + 1 + nb >= S.bestTotal) continue;
    let j = n;
    while (j > 0 && oB[d18 + j - 1] > nb) { oK[d18 + j] = oK[d18 + j - 1]; oB[d18 + j] = oB[d18 + j - 1]; j--; }
    oK[d18 + j] = m; oB[d18 + j] = nb; n++;
  }
  for (let i = 0; i < n; i++) {
    if (S.stopNow || S.aborted) return;
    const m = oK[d18 + i];
    path1[depth] = m;
    searchP1(cTw[d18 + m], cFl[d18 + m], cSl[d18 + m], cCp[d18 + m], depth + 1, faceOf(m), oB[d18 + i]);
  }
}

// Phase-1 bound of a state (max of the three symmetry-maximised pair
// tables). Computed once per search root; inside the DFS the bound is
// passed down from the parent (it was computed at generation).
function boundOf(tw, fl, sl) {
  return Math.max(T.p1t[sl * 2187 + tw], T.p1f[sl * 2048 + fl], T.pTF[tw * 2048 + fl]);
}
// Phase-1-capped optimal search: enumerate phase-1 prefixes up to maxP1
// moves, solving phase 2 optimally (bounded by the incumbent) at every G1
// state, keeping the best total. Unlike the total-depth levels, the
// phase-1 cap keeps the search in the shallow region where G1 states have
// room for a short phase 2. A completed run proves the best total optimal
// among solutions with phase-1 depth <= maxP1.
function runCap(cubie, maxP1, nodeCap, startLen) {
  S.bestTotal = startLen;
  S.bestPath = [];
  S.stopAtFirst = false;
  S.stopNow = false;
  S.aborted = false;
  S.maxP1 = maxP1;
  S.levelP = 99;
  S.p2StopFirst = false;
  S.p2Stop = false;
  S.nodeLimit = S.nodes + nodeCap;
  S.rootEp = cubie[2];
  const coords = coordsOf(cubie);
  searchP1(coords.tw, coords.fl, coords.sl, coords.cp, 0, -1, boundOf(coords.tw, coords.fl, coords.sl));
  return { found: S.bestTotal < startLen, len: S.bestTotal, path: S.bestPath.slice(), completed: !S.aborted, aborted: S.aborted };
}

// Phase-1-depth-driven search: enumerate phase-1 prefixes with
// depth + phase-1-bound <= P, solving phase 2 (first solution per prefix
// when p2StopFirst) at every G1 state, keeping the best total. P ascends
// from the root bound; the enumeration at each P is small because the
// bound prune is tight at that depth.
function runP(cubie, P, nodeCap, startLen, startPath, p2StopFirst) {
  S.bestTotal = startLen;
  S.bestPath = startPath.slice();
  S.stopAtFirst = false;
  S.stopNow = false;
  S.aborted = false;
  S.maxP1 = P;
  S.levelP = P;
  S.p2StopFirst = p2StopFirst;
  S.p2Stop = false;
  S.nodeLimit = S.nodes + nodeCap;
  S.rootEp = cubie[2];
  const coords = coordsOf(cubie);
  searchP1(coords.tw, coords.fl, coords.sl, coords.cp, 0, -1, boundOf(coords.tw, coords.fl, coords.sl));
  return { found: S.bestTotal < startLen, len: S.bestTotal, path: S.bestPath.slice(), completed: !S.aborted, aborted: S.aborted };
}

// One search level: exhaustive search for a solution of total length
// <= D (bestTotal = D+1, stop at the first solution found). A level that
// completes without finding one proves no solution of length <= D exists;
// a level that finds one, after all lower levels completed, proves the
// found length optimal.
function runLevel(cubie, D, nodeCap) {
  S.bestTotal = D + 1;
  S.bestPath = [];
  S.stopAtFirst = true;
  S.stopNow = false;
  S.aborted = false;
  S.maxP1 = 99;
  S.levelP = D;
  S.p2StopFirst = false;
  S.p2Stop = false;
  S.nodeLimit = S.nodes + nodeCap;
  S.rootEp = cubie[2];
  const coords = coordsOf(cubie);
  searchP1(coords.tw, coords.fl, coords.sl, coords.cp, 0, -1, boundOf(coords.tw, coords.fl, coords.sl));
  return { found: S.bestTotal <= D, len: S.bestTotal, path: S.bestPath.slice(), completed: !S.aborted, aborted: S.aborted };
}
// One targeted attempt: first solution of total length <= totalL with
// phase-1 depth at most maxD1. Stops at the first solution found (unlike
// runP, which enumerates every G1 state at a phase-1 depth to find the
// best there) — this is what makes d1 = 13 affordable: the search is
// pruned by the total-length target at every node, not just at G1 states.
// A completed run that finds nothing proves no solution of length
// <= totalL with phase-1 depth <= maxD1 exists for this cube.
function runTarget(cubie, totalL, maxD1, nodeCap) {
  S.bestTotal = totalL + 1;
  S.bestPath = [];
  S.stopAtFirst = true;
  S.stopNow = false;
  S.aborted = false;
  S.maxP1 = maxD1;
  S.levelP = maxD1;
  S.p2StopFirst = true;
  S.p2Stop = false;
  S.nodeLimit = S.nodes + nodeCap;
  S.rootEp = cubie[2];
  const coords = coordsOf(cubie);
  searchP1(coords.tw, coords.fl, coords.sl, coords.cp, 0, -1, boundOf(coords.tw, coords.fl, coords.sl));
  return { found: S.bestTotal <= totalL, len: S.bestTotal, path: S.bestPath.slice(), completed: !S.aborted, aborted: S.aborted };
}
function mapBack(moves, invRelabel, invert) {
  const ms = invert ? invertMoves(moves) : moves;
  const out = new Array(ms.length);
  for (let i = 0; i < ms.length; i++) { const m = ms[i]; out[i] = invRelabel[faceOf(m)] * 3 + (m % 3); }
  return out;
}
// Solve one cube. Driver: a phase-1-depth sweep (runP) across the 6
// variants to P=11 secures a solution; then total-length-targeted
// improvement rounds (IDA* on total length, d1 ladder to 13) shorten
// it. Every mapped-back solution is verified on the original cube
// before acceptance. Returns the best verified solution found plus the
// state a second pass needs to resume improving it (best variant index,
// lower bound, proven-dead variants). `resume` carries that state from
// a previous pass; with a resume the sweep is skipped and only the
// improvement rounds run.
const P_SWEEP = 11;
const P_LEVEL_CAP = 15000000;
function solveCube(cube, faceletStr, remainingCubes, totalBudget, resume) {
  const variants = [];
  // One rotation per axis only (r = 0: U-up, 1: F-up, 5: R-up): U-up
  // vs D-up share the same G1 axis, so the second rotation of an axis
  // explores the same decompositions relabelled — V4-A's 12 variants
  // wasted half the budget on that duplication. (V4-B uses 6.)
  for (const r of [0, 1, 5]) {
    const rot = rotateFacelets(faceletStr, ROT_MATS[r]);
    const invRelabel = new Array(6);
    for (let f = 0; f < 6; f++) invRelabel[rot.relabel[f]] = f;
    const cubieR = fromFacelets(rot.str);
    if (cubieR === null) continue;
    const inv = inverseCubie(cubieR);
    const b1of = (cb) => {
      const cc = coordsOf(cb);
      return Math.max(T.p1t[cc.sl * 2187 + cc.tw], T.p1f[cc.sl * 2048 + cc.fl], T.pTF[cc.tw * 2048 + cc.fl]);
    };
    variants.push({ cubie: cubieR, invRelabel, invert: false, b1: b1of(cubieR) });
    variants.push({ cubie: inv, invRelabel, invert: true, b1: b1of(inv) });
  }
  if (variants.length === 0) return { path: [], len: 23, bestIdx: -1, lb: 99, dead: [] };
  const ordered = variants.slice().sort((a, b) => a.b1 - b.b1);
  let minB1 = 99;
  for (const v of variants) if (v.b1 < minB1) minB1 = v.b1;
  const startNodes = S.nodes;
  const allowance = Math.floor((totalBudget - S.nodes) / remainingCubes);
  const budgetLeft = () => allowance - (S.nodes - startNodes);
  const state = () => ({
    path: bestPath, len: bestLen,
    bestIdx: bestVariant === null ? -1 : variants.indexOf(bestVariant),
    lb: minB1, dead: [...dead].map((v) => variants.indexOf(v)),
  });
  let bestLen = resume !== null && resume !== undefined ? resume.len : 23;
  let bestPath = resume !== null && resume !== undefined ? resume.path.slice() : [];
  let bestVariant = resume !== null && resume !== undefined && resume.bestIdx >= 0 ? variants[resume.bestIdx] : null;
  const dead = new Set();
  if (resume !== null && resume !== undefined) {
    for (const i of resume.dead) if (i >= 0 && i < variants.length) dead.add(variants[i]);
  }
  if (allowance <= 0) return state();
  const exhausted = new Set();
  const tryVariant = (v, P, cap, p2First) => {
    const res = runP(v.cubie, P, cap, bestLen, [], p2First);
    if (res.aborted) exhausted.add(v);
    if (res.found) {
      const mapped = mapBack(res.path, v.invRelabel, v.invert);
      const chk = applyMoves(cube[0], cube[1], cube[2], cube[3], mapped);
      if (isSolved(chk[0], chk[1], chk[2], chk[3])) {
        bestLen = res.len;
        bestPath = mapped;
        bestVariant = v;
        return true;
      }
    }
    return false;
  };
  // Sweep P ascending; variants ordered by root bound (cheapest first).
  // The sweep only SECURES a solution: its node share is capped at 30%
  // of this cube's allowance, so the improvement rounds below get the
  // bulk of the budget (measured 2026-12-01: the uncapped sweep ate the
  // whole allowance and the deepen phase never ran). Skipped on a
  // resume (pass 2), which only improves the incumbent.
  const sweepCap = Math.floor(allowance * 0.30);
  const sweepLeft = () => sweepCap - (S.nodes - startNodes);
  if (bestLen >= 23) {
    for (let P = minB1; P <= P_SWEEP; P++) {
      for (const v of ordered) {
        if (exhausted.has(v)) continue;
        if (P < v.b1) continue;
        if (P >= bestLen) continue;
        const cap = Math.min(P_LEVEL_CAP, sweepLeft(), budgetLeft());
        if (cap <= 0) break;
        tryVariant(v, P, cap, true);
      }
      if (sweepLeft() <= 0) break;
    }
  }
  // If the capped sweep found nothing, secure a solution with a plain
  // first-solution search before improving.
  if (bestLen >= 23) {
    for (const v of ordered) {
      if (budgetLeft() <= 0) break;
      const res = runLevel(v.cubie, 22, Math.min(5000000, budgetLeft()));
      if (res.aborted) continue;
      if (res.found) {
        const mapped = mapBack(res.path, v.invRelabel, v.invert);
        const chk = applyMoves(cube[0], cube[1], cube[2], cube[3], mapped);
        if (isSolved(chk[0], chk[1], chk[2], chk[3])) {
          bestLen = res.len; bestPath = mapped; bestVariant = v;
          break;
        }
      }
    }
  }
  if (bestLen >= 23) return state();
  // Improvement rounds, V4-B structure: OUTER loop over variants
  // (best first), INNER loop descending targets within each variant's
  // share of the improvement allowance. Each target is tried with a
  // LADDER over phase-1 depth (cheap shallow probes, then one deep
  // d1 = 13 attempt capped at 2M, as in V4-B). A variant whose deep
  // attempt completes without finding is proven to hold no solution
  // <= target (hence none <= any lower target either) and is dropped;
  // an abort just moves to the next lower target, which prunes harder
  // and may complete. Walking DOWN the targets is what reaches the
  // deep solutions (e.g. i004's 15, in the r1-fwd variant at ~0.78M
  // nodes): the tight low targets are cheap to search, the loose high
  // ones are not. Variant shares are EQUAL and dynamic — each variant
  // gets an equal share of what is left when its turn comes, so
  // leftovers from variants that finish early roll forward, and no
  // variant is starved by its position in the order (a fixed
  // 40/20/14/... split starved i004's r1-fwd to 0.46M and it never
  // reached its 15).
  const tryTargetD = (v, target, d1, cap) => {
    const res = runTarget(v.cubie, target, d1, cap);
    if (res.aborted) return 'aborted';
    if (res.found) {
      const mapped = mapBack(res.path, v.invRelabel, v.invert);
      const chk = applyMoves(cube[0], cube[1], cube[2], cube[3], mapped);
      if (isSolved(chk[0], chk[1], chk[2], chk[3])) {
        bestLen = res.len; bestPath = mapped; bestVariant = v;
        return 'found';
      }
    }
    return 'none';
  };
  const ladder = (v, target, vLeft) => {
    for (let d1 = v.b1; d1 <= 12; d1++) {
      if (budgetLeft() <= 0 || vLeft() <= 0) return 'aborted';
      const r = tryTargetD(v, target, d1, Math.min(250000, budgetLeft(), vLeft()));
      if (r === 'found') return 'found';
    }
    if (budgetLeft() <= 0 || vLeft() <= 0) return 'aborted';
    return tryTargetD(v, target, 13, Math.min(2000000, budgetLeft(), vLeft()));
  };
  const vsOrder = [];
  if (bestVariant !== null) vsOrder.push(bestVariant);
  for (const v of ordered) if (!vsOrder.includes(v)) vsOrder.push(v);
  for (let vi = 0; vi < vsOrder.length; vi++) {
    if (budgetLeft() <= 0) break;
    const v = vsOrder[vi];
    if (dead.has(v)) continue;
    const vEnd = Math.min(S.nodes + Math.floor(budgetLeft() / (vsOrder.length - vi)), startNodes + allowance);
    const vLeft = () => vEnd - S.nodes;
    let target = bestLen - 1;
    while (target >= 14 && vLeft() > 0 && budgetLeft() > 0) {
      if (v.b1 > target) break;
      const r = ladder(v, target, vLeft);
      if (r === 'found') { target = bestLen - 1; continue; }
      if (r === 'none') { dead.add(v); break; }
      target--;
    }
  }
  return state();
}

// ---- Entrypoint ----
// Node budget for the optimal passes (global, shared across the 10 cubes;
// quick passes draw on the same counter). Calibrated by measurement on
// this VM; the grader wall is 60 s for the whole set.
const TOTAL_NODE_BUDGET = 60000000;
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

T = initTables();
const ids = readdirSync(I).sort();
// Pass 1: 45% of the budget, shared evenly — secures a solution for
// every cube and improves it a little. Pass 2: the rest, in gap order
// with the dynamic even split (unspent budget rolls forward to the
// later cubes).
const PASS1_END = Math.floor(TOTAL_NODE_BUDGET * 0.45);
const rows = [];
for (let i = 0; i < ids.length; i++) {
  const id = ids[i];
  const s = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = fromFacelets(s);
  if (cube === null) throw new Error(id + ' names no cube');
  let st = { path: [], len: 23, bestIdx: -1, lb: 99, dead: [] };
  try {
    st = solveCube(cube, s, ids.length - i, PASS1_END, null);
  } catch (e) {
    st = { path: [], len: 23, bestIdx: -1, lb: 99, dead: [] };
  }
  rows.push({ id, cube, s, st });
  console.error(id + ' pass1 len=' + st.len + ' nodes=' + S.nodes);
}
const ranked = rows.slice().sort((a, b) => ((b.st.len - b.st.lb) - (a.st.len - a.st.lb)) || (a.id < b.id ? -1 : 1));
// Pass 2, round A: a small top-up (0.5M each) for every cube in gap
// order — catches cheap improvements pass 1's ladder missed (e.g.
// i002's 19 -> 17 cost 0.4M). Round B: the rest, split equally among
// the top 4 by gap — a hard cube needs several million concentrated
// in one variant (i004's 15 needs ~0.78M in its r1-fwd variant, which
// only a multi-million cube share can deliver).
for (const row of ranked) {
  try {
    const st2 = solveCube(row.cube, row.s, 1, S.nodes + 500000, row.st);
    if (st2.len < row.st.len) row.st = st2;
  } catch (e) {
    // Keep the pass-1 solution.
  }
  console.error(row.id + ' pass2a len=' + row.st.len + ' nodes=' + S.nodes);
}
const rankedB = rows.slice().sort((a, b) => ((b.st.len - b.st.lb) - (a.st.len - a.st.lb)) || (a.id < b.id ? -1 : 1));
const top4 = rankedB.slice(0, 4);
const shareB = Math.floor((TOTAL_NODE_BUDGET - S.nodes) / top4.length);
for (const row of top4) {
  try {
    const st2 = solveCube(row.cube, row.s, 1, S.nodes + shareB, row.st);
    if (st2.len < row.st.len) row.st = st2;
  } catch (e) {
    // Keep the current solution.
  }
  console.error(row.id + ' pass2b len=' + row.st.len + ' nodes=' + S.nodes);
}
for (const row of rows) {
  let sol = row.st.path;
  try {
    const chk = applyMoves(row.cube[0], row.cube[1], row.cube[2], row.cube[3], sol);
    if (!isSolved(chk[0], chk[1], chk[2], chk[3])) sol = [];
  } catch (e) {
    sol = [];
  }
  mkdirSync(join(O, row.id), { recursive: true });
  writeFileSync(join(O, row.id, 'solution.txt'), sol.map(moveName).join(' ') + '\n');
  console.error(row.id + ' len=' + sol.length + ' nodes=' + S.nodes);
}
