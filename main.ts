// Kociemba two-phase solver — self-contained, stdlib only.
// Reads a 54-facelet cube file, writes a verified move sequence.
import * as fs from "node:fs";
import * as path from "node:path";

// ---------- faces & moves ----------
// Face order: 0=U 1=R 2=F 3=D 4=L 5=B. Facelet index = face*9 + row*3 + col.
// Move order: 0=U 1=U' 2=U2 3=R 4=R' 5=R2 6=F 7=F' 8=F2 9=D 10=D' 11=D2
//             12=L 13=L' 14=L2 15=B 16=B' 17=B2
const MOVE_NAMES = [
  "U", "U'", "U2", "R", "R'", "R2", "F", "F'", "F2",
  "D", "D'", "D2", "L", "L'", "L2", "B", "B'", "B2",
] as const;
const FACE_OF_MOVE = [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5];
const BASE_OF_MOVE = [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5];
// Quarter-turn power of each move: 0 = +90, 1 = -90, 2 = 180.
const POWER_OF_MOVE = [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2];
// Base quarter-turn move (power 0) for each face.
const BASE_MOVE = [0, 3, 6, 9, 12, 15];
// Inverse move index.
const INV_MOVE = [1, 0, 2, 4, 3, 5, 7, 6, 8, 10, 9, 11, 13, 12, 14, 16, 15, 17];

// Corner cubie positions (URF UFL ULB UBR DFR DLF DBL DRB) and their
// facelet positions in the order [primary, secondary, tertiary].
// Primary sticker: U/D face for every corner.
const CORNER_FACELETS: number[][] = [
  [8, 9, 20],   // URF: U8 R0? (facelets: U=8, R=2? see below)
  [6, 18, 38],  // UFL
  [0, 36, 47],  // ULB
  [2, 45, 11],  // UBR
  [29, 26, 15], // DFR
  [27, 44, 24], // DLF
  [33, 53, 42], // DBL
  [35, 17, 51], // DRB
];
// Facelet indices: U face 0..8, R 9..17, F 18..26, D 27..35, L 36..44, B 45..53.
// Corner cubie sticker order: [U/D, R/L, F/B] as encountered clockwise.
const CORNER_COLORS: number[][] = [
  [0, 1, 2], [0, 2, 4], [0, 4, 5], [0, 5, 1],
  [3, 2, 1], [3, 4, 2], [3, 5, 4], [3, 1, 5],
];
// Edge cubie positions (UR UF UL UB DR DF DL DB FR FL BL BR).
const EDGE_FACELETS: number[][] = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
// Edge primary sticker: U/D for UD cubies, F/B for middle cubies.
const EDGE_COLORS: number[][] = [
  [0, 1], [0, 2], [0, 4], [0, 5],
  [3, 1], [3, 2], [3, 4], [3, 5],
  [2, 1], [2, 4], [5, 4], [5, 1],
];
// Facelet index of each corner position's primary sticker, in cubie order.
const CORNER_HOME: number[] = CORNER_FACELETS.map((f) => f[0]);
const EDGE_HOME: number[] = EDGE_FACELETS.map((f) => f[0]);

// ---------- factorial / combinatorics ----------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function permToIndex(p: number[]): number {
  let idx = 0;
  const n = p.length;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function indexToPerm(idx: number, n: number): number[] {
  const p: number[] = [];
  const pool = Array.from({ length: n }, (_, i) => i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = Math.floor(idx / f);
    idx %= f;
    p.push(pool.splice(q, 1)[0]);
  }
  return p;
}
// Rank of the set of 4 slice positions, reversed ranking: slice 0 means the
// middle edges sit in the middle slice (positions 8,9,10,11).
function sliceIndex(ep: number[]): number {
  // q = positions of slice cubies counted from the top (11 - p), ascending.
  const q: number[] = [];
  for (let i = 0; i < 12; i++) if (ep[11 - i] >= 8) q.push(i);
  let idx = 0;
  for (let j = 0; j < 4; j++) idx += comb(q[j], j + 1);
  return idx;
}
function comb(n: number, k: number): number {
  if (k < 0 || k > n) return 0;
  if (k === 0 || k === n) return 1;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return Math.round(r);
}

// ---------- cubie move tables (Kociemba quarter turns U,R,F,D,L,B) ----------
interface CubieMove { cp: number[]; co: number[]; ep: number[]; eo: number[] }
const BASE_MOVES: CubieMove[] = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: new Array(12).fill(0) }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: new Array(12).fill(0) }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: new Array(12).fill(0) }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: new Array(12).fill(0) }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
function composeMove(a: CubieMove, b: CubieMove): CubieMove {
  // Apply a then b: new[i] = a[ b[i] ] with orientation added.
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = a.cp[b.cp[i]]; co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = a.ep[b.ep[i]]; eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
const MOVES: CubieMove[] = [];
for (let f = 0; f < 6; f++) {
  const q = BASE_MOVES[f];
  MOVES.push(q);
  MOVES.push(composeMove(q, composeMove(q, q))); // inverse (q^3)
  MOVES.push(composeMove(q, q)); // half turn
}

// ---------- cubie state ----------
interface Cubie { cp: number[]; co: number[]; ep: number[]; eo: number[] }
function solvedCubie(): Cubie {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0),
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: new Array(12).fill(0) };
}
function applyMoveTo(s: Cubie, m: number): void {
  const mv = MOVES[m];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = s.cp[mv.cp[i]]; co[i] = (s.co[mv.cp[i]] + mv.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = s.ep[mv.ep[i]]; eo[i] = (s.eo[mv.ep[i]] + mv.eo[i]) % 2; }
  s.cp = cp; s.co = co; s.ep = ep; s.eo = eo;
}
function applyMoves(s: Cubie, moves: number[]): void {
  for (const m of moves) applyMoveTo(s, m);
}

// ---------- facelets <-> cubie ----------
function faceletsFromCubie(s: Cubie): number[] {
  const f = new Array(54).fill(0);
  for (let i = 0; i < 8; i++) {
    const c = s.cp[i], o = s.co[i];
    for (let slot = 0; slot < 3; slot++)
      f[CORNER_FACELETS[i][slot]] = CORNER_COLORS[c][(slot - o + 3) % 3];
  }
  for (let i = 0; i < 12; i++) {
    const c = s.ep[i], o = s.eo[i];
    for (let slot = 0; slot < 2; slot++)
      f[EDGE_FACELETS[i][slot]] = EDGE_COLORS[c][(slot - o + 2) % 2];
  }
  return f;
}
function cubieFromFacelets(f: number[]): Cubie {
  const s = solvedCubie();
  for (let i = 0; i < 8; i++) {
    const cols = [f[CORNER_FACELETS[i][0]], f[CORNER_FACELETS[i][1]], f[CORNER_FACELETS[i][2]]];
    for (let c = 0; c < 8; c++) {
      const cc = CORNER_COLORS[c];
      if (cc.includes(cols[0]) && cc.includes(cols[1]) && cc.includes(cols[2])) {
        s.cp[i] = c;
        // Slot-0 color is cc[(3-o)%3]: cc[0] -> o=0, cc[2] -> o=1, cc[1] -> o=2.
        s.co[i] = cols[0] === cc[0] ? 0 : cols[0] === cc[2] ? 1 : 2;
        break;
      }
    }
  }
  for (let i = 0; i < 12; i++) {
    const col0 = f[EDGE_FACELETS[i][0]];
    const col1 = f[EDGE_FACELETS[i][1]];
    for (let c = 0; c < 12; c++) {
      const ec = EDGE_COLORS[c];
      if ((ec[0] === col0 && ec[1] === col1) || (ec[0] === col1 && ec[1] === col0)) {
        s.ep[i] = c;
        s.eo[i] = EDGE_COLORS[c][0] === col0 ? 0 : 1;
        break;
      }
    }
  }
  return s;
}

// ---------- coordinates ----------
function twistIndex(co: number[]): number {
  let idx = 0;
  for (let i = 0; i < 7; i++) idx = idx * 3 + co[i];
  return idx;
}
function flipIndex(eo: number[]): number {
  let idx = 0;
  for (let i = 0; i < 11; i++) idx = idx * 2 + eo[i];
  return idx;
}
function mepIndex(ep: number[]): number {
  return permToIndex(ep.slice(8, 12).map((v) => v - 8));
}
function udEpIndex(ep: number[]): number {
  return permToIndex(ep.slice(0, 8));
}
function slicePositions(idx: number): number[] {
  const q: number[] = [];
  for (let j = 3; j >= 0; j--) {
    let v = j;
    while (comb(v + 1, j + 1) <= idx) v++;
    q.push(v);
    idx -= comb(v, j + 1);
  }
  return q.map((v) => 11 - v).sort((a, b) => a - b);
}
function coordsOf(s: Cubie): number[] {
  return [twistIndex(s.co), flipIndex(s.eo), sliceIndex(s.ep),
    permToIndex(s.cp), udEpIndex(s.ep), mepIndex(s.ep)];
}

// ---------- coordinate move tables ----------
function buildCoordMove(size: number, makeState: (idx: number) => Cubie, getIdx: (s: Cubie) => number): Int32Array {
  const table = new Int32Array(size * 18);
  for (let idx = 0; idx < size; idx++) {
    for (let m = 0; m < 18; m++) {
      const s = makeState(idx);
      applyMoveTo(s, m);
      table[idx * 18 + m] = getIdx(s);
    }
  }
  return table;
}
function twistState(idx: number): Cubie {
  const s = solvedCubie();
  let rem = idx, sum = 0;
  for (let i = 6; i >= 0; i--) { s.co[i] = rem % 3; sum += s.co[i]; rem = Math.floor(rem / 3); }
  s.co[7] = (3 - (sum % 3)) % 3;
  return s;
}
function flipState(idx: number): Cubie {
  const s = solvedCubie();
  let rem = idx, sum = 0;
  for (let i = 10; i >= 0; i--) { s.eo[i] = rem % 2; sum += s.eo[i]; rem = Math.floor(rem / 2); }
  s.eo[11] = sum % 2;
  return s;
}
function sliceState(idx: number): Cubie {
  const s = solvedCubie();
  const pos = new Set(slicePositions(idx));
  const sliceCubies = [8, 9, 10, 11];
  const rest = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 12; i++) s.ep[i] = pos.has(i) ? sliceCubies.shift()! : rest.shift()!;
  return s;
}
function cpState(idx: number): Cubie {
  const s = solvedCubie();
  s.cp = indexToPerm(idx, 8);
  return s;
}
function udEpState(idx: number): Cubie {
  const s = solvedCubie();
  const p = indexToPerm(idx, 8);
  for (let i = 0; i < 8; i++) s.ep[i] = p[i];
  return s;
}
function mepState(idx: number): Cubie {
  const s = solvedCubie();
  const p = indexToPerm(idx, 4);
  for (let i = 0; i < 4; i++) s.ep[8 + i] = 8 + p[i];
  return s;
}
const TWIST_MOVE = buildCoordMove(2187, twistState, (s) => twistIndex(s.co));
const FLIP_MOVE = buildCoordMove(2048, flipState, (s) => flipIndex(s.eo));
const SLICE_MOVE = buildCoordMove(495, sliceState, (s) => sliceIndex(s.ep));
const CP_MOVE = buildCoordMove(40320, cpState, (s) => permToIndex(s.cp));
const UDEP_MOVE = buildCoordMove(40320, udEpState, (s) => udEpIndex(s.ep));
const MEP_MOVE = buildCoordMove(24, mepState, (s) => mepIndex(s.ep));

// ---------- pruning tables (BFS, Int8) ----------
function buildPrune(sizeA: number, sizeB: number, moveA: Int32Array, moveB: Int32Array, moves: number[]): Int8Array {
  const table = new Int8Array(sizeA * sizeB).fill(-1);
  table[0] = 0;
  const queue = new Int32Array(sizeA * sizeB);
  let head = 0, tail = 1;
  queue[0] = 0;
  while (head < tail) {
    const cur = queue[head++];
    const a = Math.floor(cur / sizeB), b = cur % sizeB;
    const d = table[cur];
    for (const m of moves) {
      const na = moveA[a * 18 + m], nb = moveB[b * 18 + m];
      const ni = na * sizeB + nb;
      if (table[ni] === -1) { table[ni] = d + 1; queue[tail++] = ni; }
    }
  }
  return table;
}
const ALL_MOVES = Array.from({ length: 18 }, (_, i) => i);
const P2_MOVES = [0, 1, 2, 9, 10, 11, 5, 14, 8, 17];
const SLICE_TWIST = buildPrune(495, 2187, SLICE_MOVE, TWIST_MOVE, ALL_MOVES);
const SLICE_FLIP = buildPrune(495, 2048, SLICE_MOVE, FLIP_MOVE, ALL_MOVES);
const CP_MEP = buildPrune(40320, 24, CP_MOVE, MEP_MOVE, P2_MOVES);
const EP_MEP = buildPrune(40320, 24, UDEP_MOVE, MEP_MOVE, P2_MOVES);

// ---------- search ----------
let NODE_BUDGET = 100_000_000;
let nodesUsed = 0;
let searchStopped = false;
let searchStart = 0;
function nodeTick(): boolean {
  nodesUsed++;
  if ((nodesUsed & 1023) === 0) {
    if (nodesUsed > NODE_BUDGET) { searchStopped = true; return false; }
    if (Date.now() - searchStart > 50000) { searchStopped = true; return false; }
  }
  return !searchStopped;
}
function mergeMoves(moves: number[]): number[] {
  const out: { face: number; pow: number }[] = [];
  for (const m of moves) {
    const face = FACE_OF_MOVE[m];
    // Quarter-turn units: +90 = 1, -90 = 3, 180 = 2. (POWER_OF_MOVE is an
    // index code, not a turn count: 0=+90, 1=-90, 2=180.)
    const qt = POWER_OF_MOVE[m] === 0 ? 1 : POWER_OF_MOVE[m] === 1 ? 3 : 2;
    if (out.length && out[out.length - 1].face === face) {
      const last = out[out.length - 1];
      last.pow = (last.pow + qt) % 4;
      if (last.pow === 0) out.pop();
    } else out.push({ face, pow: qt });
  }
  // Power 1 = +90 (base move index), 2 = half turn, 3 = -90 (inverse move).
  return out.map(({ face, pow }) => BASE_MOVE[face] + (pow === 1 ? 0 : pow === 2 ? 2 : 1));
}

// ---------- phase 2 ----------
function dfsP2(cp: number, ep: number, mep: number, depth: number, maxDepth: number, prevFace: number, path: number[]): number[] | null {
  if (!nodeTick()) return null;
  if (depth === maxDepth) return cp === 0 && ep === 0 && mep === 0 ? [...path] : null;
  const h = Math.max(CP_MEP[cp * 24 + mep], EP_MEP[ep * 24 + mep]);
  if (depth + h > maxDepth) return null;
  for (const m of P2_MOVES) {
    const face = FACE_OF_MOVE[m];
    if (face === prevFace) continue;
    path.push(m);
    const r = dfsP2(CP_MOVE[cp * 18 + m], UDEP_MOVE[ep * 18 + m], MEP_MOVE[mep * 18 + m], depth + 1, maxDepth, face, path);
    path.pop();
    if (r) return r;
    if (searchStopped) return null;
  }
  return null;
}
function searchP2(cp: number, ep: number, mep: number, maxLen: number): number[] | null {
  // Plain iterative deepening: the first solution found is the shortest.
  // (Returning null at one depth must NOT stop the search — a solution may
  // exist at a deeper limit even when none exists at exactly the heuristic.)
  const h = Math.max(CP_MEP[cp * 24 + mep], EP_MEP[ep * 24 + mep]);
  for (let limit = h; limit <= maxLen && !searchStopped; limit++) {
    const sol = dfsP2(cp, ep, mep, 0, limit, -1, []);
    if (sol) return sol;
  }
  return null;
}

// ---------- phase 1 ----------
let bestTotal = Infinity;
let bestMoves: number[] | null = null;
let p1Solutions = 0;
// Phase-2 start coordinates are recomputed by replaying the phase-1 path on
// the start cubie: the UD-EP / MEP tables are only valid once slice == 0, so
// tracking them through phase 1 would give wrong values.
let phase1Start: Cubie = solvedCubie();
function tryP2(_cp: number, _ep: number, _mep: number, p1path: number[]): void {
  p1Solutions++;
  if (p1Solutions > 30000 || searchStopped) return;
  const replay: Cubie = {
    cp: [...phase1Start.cp], co: [...phase1Start.co],
    ep: [...phase1Start.ep], eo: [...phase1Start.eo],
  };
  applyMoves(replay, p1path);
  const [, , , cp, ep, mep] = coordsOf(replay);
  const maxLen = bestTotal === Infinity ? 20 : bestTotal - p1path.length - 1;
  const h2 = Math.max(CP_MEP[cp * 24 + mep], EP_MEP[ep * 24 + mep]);
  if (maxLen < h2) return;
  const sol2 = searchP2(cp, ep, mep, maxLen);
  if (sol2) {
    const merged = mergeMoves([...p1path, ...sol2]);
    if (merged.length < bestTotal) { bestTotal = merged.length; bestMoves = merged; }
  }
}
function dfsP1(tw: number, fl: number, sl: number, cp: number, ep: number, mep: number, depth: number, maxDepth: number, prevFace: number, path: number[]): void {
  if (searchStopped || p1Solutions > 30000) return;
  if (!nodeTick()) return;
  if (depth === maxDepth) {
    if (tw === 0 && fl === 0 && sl === 0) tryP2(cp, ep, mep, path);
    return;
  }
  const h = Math.max(SLICE_TWIST[sl * 2187 + tw], SLICE_FLIP[sl * 2048 + fl]);
  if (depth + h > maxDepth) return;
  for (let m = 0; m < 18; m++) {
    const face = FACE_OF_MOVE[m];
    if (face === prevFace) continue;
    path.push(m);
    dfsP1(
      TWIST_MOVE[tw * 18 + m], FLIP_MOVE[fl * 18 + m], SLICE_MOVE[sl * 18 + m],
      CP_MOVE[cp * 18 + m], UDEP_MOVE[ep * 18 + m], MEP_MOVE[mep * 18 + m],
      depth + 1, maxDepth, face, path,
    );
    path.pop();
    if (searchStopped || p1Solutions > 30000) return;
  }
}
function solveCubie(start: Cubie): number[] | null {
  phase1Start = start;
  const [tw, fl, sl, cp, ep, mep] = coordsOf(start);
  bestTotal = Infinity; bestMoves = null; p1Solutions = 0;
  const h0 = Math.max(SLICE_TWIST[sl * 2187 + tw], SLICE_FLIP[sl * 2048 + fl]);
  if (tw === 0 && fl === 0 && sl === 0) {
    const sol2 = searchP2(cp, ep, mep, 20);
    if (sol2) return mergeMoves(sol2);
  }
  for (let d = h0; d <= 13 && !searchStopped; d++) {
    if (bestTotal !== Infinity && d >= bestTotal) break;
    p1Solutions = 0;
    dfsP1(tw, fl, sl, cp, ep, mep, 0, d, -1, []);
    if (bestMoves && bestTotal <= d + 1) break;
  }
  return bestMoves;
}

// ---------- I/O & main ----------
function isSolved(s: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (s.cp[i] !== i || s.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (s.ep[i] !== i || s.eo[i] !== 0) return false;
  return true;
}
function readInput(): string {
  const arg = process.argv[2];
  if (arg && fs.existsSync(arg)) return fs.readFileSync(arg, "utf-8");
  const dir = process.env.MAKEFUN_INPUT_DIR || "/input";
  const p = path.join(dir, "cube.txt");
  if (fs.existsSync(p)) return fs.readFileSync(p, "utf-8");
  if (fs.existsSync("cube.txt")) return fs.readFileSync("cube.txt", "utf-8");
  return fs.readFileSync(0, "utf-8");
}
function writeOutput(text: string): void {
  const outDir = process.env.MAKEFUN_OUTPUT_DIR || "/output";
  try {
    fs.mkdirSync(outDir, { recursive: true });
    for (const name of ["solution.txt", "moves.txt", "answer.txt"])
      fs.writeFileSync(path.join(outDir, name), text);
  } catch { /* stdout is the fallback */ }
  process.stdout.write(text + (text ? "\n" : ""));
}
function main(): void {
  const budget = parseInt(process.env.MAKEFUN_NODE_BUDGET || "", 10);
  if (Number.isFinite(budget) && budget > 0) NODE_BUDGET = budget;
  const raw = readInput().replace(/[^URFDLB]/g, "");
  if (raw.length !== 54) {
    console.error("warning: expected 54 facelet chars, got " + raw.length);
    writeOutput("");
    return;
  }
  const facelets = raw.split("").map((ch) => "URFDLB".indexOf(ch));
  const start = cubieFromFacelets(facelets);
  searchStart = Date.now();
  nodesUsed = 0;
  searchStopped = false;
  const moves = solveCubie(start);
  if (moves === null) {
    console.error("warning: no solution found within node budget");
    writeOutput("");
    return;
  }
  const check = cubieFromFacelets(facelets);
  applyMoves(check, moves);
  if (!isSolved(check)) {
    console.error("warning: solution failed self-verification");
    writeOutput("");
    return;
  }
  writeOutput(moves.map((m) => MOVE_NAMES[m]).join(" "));
}
main();
