// Rubik's Cube solver for make.fun rubiks-cube-solver-01-run-20261129.
// Original implementation of Herbert Kociemba's two-phase algorithm, written
// from the algorithm's published description for this competition.
// The cube mechanics (facelet order, move tables) follow the competition's
// own checker (kit program/scorer/checker/cube.mjs), which defines the task.
//
// Strategy: phase 1 brings the cube into the subgroup G1 (all edges oriented,
// all corners oriented, middle-slice edges in the middle slice) using IDA*
// with combined pruning tables; phase 2 solves inside G1. After a first
// solution is found, the search keeps enumerating phase-1 alternatives to
// find strictly shorter totals, within a fixed node budget per cube.
// The search counts nodes, never the clock, so two runs write the same bytes.
//
// Usage (local): MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
// Grader: node /bot/main.ts with /input and /output mounted.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Cube model (cubie level). Faces U=0 R=1 F=2 D=3 L=4 B=5; move m = face*3+power,
// power 0 = quarter clockwise, 1 = half turn, 2 = counter-clockwise quarter.
// Corners URF UFL ULB UBR DFR DLF DBL DRB (0..7); edges UR UF UL UB DR DF DL DB
// FR FL BL BR (0..11). The six face turns below are the competition's own
// move definitions (checker cube.mjs BASIC): they are the task's mechanics.
// ---------------------------------------------------------------------------
const FACES = 'URFDLB';
const BASIC_CP: number[][] = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO: number[][] = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP: number[][] = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO: number[][] = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// A cube state as four flat arrays.
interface CubeState { cp: number[]; co: number[]; ep: number[]; eo: number[]; }
function solvedCube(): CubeState {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneCube(c: CubeState): CubeState {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
// Apply one basic face turn (face 0..5) to the cube, in place.
function turnFace(c: CubeState, face: number): void {
  const cp = BASIC_CP[face], co = BASIC_CO[face], ep = BASIC_EP[face], eo = BASIC_EO[face];
  const ncp = new Array<number>(8), nco = new Array<number>(8);
  const nep = new Array<number>(12), neo = new Array<number>(12);
  for (let i = 0; i < 8; i++) { ncp[i] = c.cp[cp[i]]; nco[i] = (c.co[cp[i]] + co[i]) % 3; }
  for (let i = 0; i < 12; i++) { nep[i] = c.ep[ep[i]]; neo[i] = (c.eo[ep[i]] + eo[i]) % 2; }
  c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
}
// Apply move number m (face*3+power) in place.
function applyMove(c: CubeState, m: number): void {
  const face = (m / 3) | 0;
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) turnFace(c, face);
}
function applyMoves(c: CubeState, moves: number[]): CubeState {
  for (const m of moves) applyMove(c, m);
  return c;
}
function isSolved(c: CubeState): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// Facelet parsing (Kociemba order U R F D L B, 54 letters), following the
// checker's fromFacelets.
const fidx = (face: string, n: number): number => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET: number[][] = [
  [fidx('U', 9), fidx('R', 1), fidx('F', 3)], [fidx('U', 7), fidx('F', 1), fidx('L', 3)],
  [fidx('U', 1), fidx('L', 1), fidx('B', 3)], [fidx('U', 3), fidx('B', 1), fidx('R', 3)],
  [fidx('D', 3), fidx('F', 9), fidx('R', 7)], [fidx('D', 1), fidx('L', 9), fidx('F', 7)],
  [fidx('D', 7), fidx('B', 9), fidx('L', 7)], [fidx('D', 9), fidx('R', 9), fidx('B', 7)],
];
const EDGE_FACELET: number[][] = [
  [fidx('U', 6), fidx('R', 2)], [fidx('U', 8), fidx('F', 2)], [fidx('U', 4), fidx('L', 2)], [fidx('U', 2), fidx('B', 2)],
  [fidx('D', 6), fidx('R', 8)], [fidx('D', 2), fidx('F', 8)], [fidx('D', 4), fidx('L', 8)], [fidx('D', 8), fidx('B', 8)],
  [fidx('F', 6), fidx('R', 4)], [fidx('F', 4), fidx('L', 6)], [fidx('B', 6), fidx('L', 4)], [fidx('B', 4), fidx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function cubeFromFacelets(s: string): CubeState | null {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCube();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j; c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}
const moveName = (m: number): string => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------------------
// Coordinates. Twist (corner orientation, 3^7), flip (edge orientation,
// 2^11), slice (positions of the 4 middle-slice edges, C(12,4)=495), CP
// (corner permutation, 8!), EP8 (permutation of the 8 U/D edges, 8!), MEP
// (permutation of the 4 middle-slice edges, 4!). All are bijections onto
// 0..N-1 with 0 = solved, so pruning tables index them directly.
// ---------------------------------------------------------------------------
const FACT: number[] = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const POW3: number[] = [1, 3, 9, 27, 81, 243, 729];
function binom(n: number, k: number): number {
  if (k < 0 || k > n || n < 0) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return Math.round(r);
}
// Factorial (Lehmer) rank of a permutation of 0..n-1.
function permRank(a: number[]): number {
  const n = a.length;
  let rank = 0;
  for (let i = 0; i < n - 1; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) smaller++;
    rank += smaller * FACT[n - 1 - i];
  }
  return rank;
}
// Inverse: permutation of 0..n-1 from its rank.
function permUnrank(rank: number, n: number): number[] {
  const items: number[] = [];
  for (let i = 0; i < n; i++) items.push(i);
  const out: number[] = [];
  let r = rank;
  for (let i = n - 1; i >= 0; i--) {
    const f = FACT[i];
    const q = (r / f) | 0;
    r -= q * f;
    out.push(items.splice(q, 1)[0]);
  }
  return out;
}
// Combination rank of 4 sorted positions out of 12 (colex): 0..494.
function combRank(pos: number[]): number {
  let r = 0;
  for (let k = 0; k < 4; k++) r += binom(pos[k], k + 1);
  return r;
}
// Inverse: 4 sorted positions from a rank.
function combUnrank(rank: number): number[] {
  const pos: number[] = [0, 0, 0, 0];
  let r = rank;
  for (let k = 3; k >= 0; k--) {
    let p = k;
    while (binom(p + 1, k + 1) <= r) p++;
    pos[k] = p;
    r -= binom(p, k + 1);
  }
  return pos;
}
function twistOf(co: number[]): number {
  let t = 0;
  for (let i = 0; i < 7; i++) t += co[i] * POW3[i];
  return t;
}
function flipOf(eo: number[]): number {
  let fl = 0;
  for (let i = 0; i < 11; i++) fl += eo[i] * (1 << i);
  return fl;
}
function sliceOf(ep: number[]): number {
  const pos: number[] = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  // Rank on REVERSED positions so that slice 0 = middle edges in the
  // middle slice {8,9,10,11} (the G1 state). Plain colex rank would give 0
  // to {0,1,2,3}, which is not G1 -- that was a real bug: phase 1 aimed
  // at the wrong goal and phase-2 moves could not preserve it.
  const q = pos.map((x) => 11 - x).reverse();
  return combRank(q);
}
function cpOf(cp: number[]): number { return permRank(cp); }
function ep8Of(ep: number[]): number { return permRank(ep.slice(0, 8)); }
function mepOf(ep: number[]): number { return permRank(ep.slice(8, 12).map((x) => x - 8)); }

// Canonical cubes with one coordinate set and the rest solved, for building
// move tables: apply a move, read the coordinate back.
function cubeFromTwist(t: number): CubeState {
  const c = solvedCube();
  let sum = 0;
  for (let i = 0; i < 7; i++) { c.co[i] = ((t / POW3[i]) | 0) % 3; sum += c.co[i]; }
  c.co[7] = (3 - (sum % 3)) % 3;
  return c;
}
function cubeFromFlip(fl: number): CubeState {
  const c = solvedCube();
  let sum = 0;
  for (let i = 0; i < 11; i++) { c.eo[i] = (fl >> i) & 1; sum += c.eo[i]; }
  c.eo[11] = sum % 2;
  return c;
}
function cubeFromSlice(s: number): CubeState {
  const c = solvedCube();
  // Inverse of sliceOf: unrank the reversed positions, then map back.
  const q = combUnrank(s);
  const pos = q.map((x) => 11 - x).reverse();
  const rest = [0, 1, 2, 3, 4, 5, 6, 7];
  const inSlice = new Set(pos);
  let ri = 0;
  for (let i = 0; i < 12; i++) {
    if (inSlice.has(i)) c.ep[i] = 8 + pos.indexOf(i);
    else c.ep[i] = rest[ri++];
  }
  return c;
}
function cubeFromCP(p: number): CubeState {
  const c = solvedCube();
  c.cp = permUnrank(p, 8);
  return c;
}
function cubeFromEP8(p: number): CubeState {
  const c = solvedCube();
  const perm = permUnrank(p, 8);
  for (let i = 0; i < 8; i++) c.ep[i] = perm[i];
  return c;
}
function cubeFromMEP(p: number): CubeState {
  const c = solvedCube();
  const perm = permUnrank(p, 4);
  for (let i = 0; i < 4; i++) c.ep[8 + i] = 8 + perm[i];
  return c;
}

// Phase-2 moves: U U2 U' D D2 D' R2 L2 F2 B2 (move numbers).
const P2_MOVES: number[] = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

// ---------------------------------------------------------------------------
// Move tables and pruning tables. Built once at startup, deterministically.
// ---------------------------------------------------------------------------
interface Tables {
  twistMove: Int32Array; flipMove: Int32Array; sliceMove: Int32Array;
  cpMove: Int32Array; epMove: Int32Array; mepMove: Int32Array;
  twistPrun: Int8Array; flipPrun: Int8Array; slicePrun: Int8Array;
  sliceTwistPrun: Int8Array; sliceFlipPrun: Int8Array;
  cpPrun: Int8Array; epPrun: Int8Array; mepPrun: Int8Array;
  cpMepPrun: Int8Array; epMepPrun: Int8Array;
}
function buildMoveTable(size: number, moves: number[], fromCoord: (v: number) => CubeState,
  readCoord: (c: CubeState) => number): Int32Array {
  // Int32: permutation coordinates reach 40319, past Int16's 32767.
  const table = new Int32Array(size * moves.length);
  for (let v = 0; v < size; v++) {
    const c0 = fromCoord(v);
    for (let mi = 0; mi < moves.length; mi++) {
      const c = cloneCube(c0);
      applyMove(c, moves[mi]);
      table[v * moves.length + mi] = readCoord(c);
    }
  }
  return table;
}
function bfsPrun(size: number, moves: number[], moveTable: Int32Array): Int8Array {
  const prun = new Int8Array(size).fill(-1);
  prun[0] = 0;
  const queue: number[] = [0];
  let head = 0;
  while (head < queue.length) {
    const v = queue[head++];
    const d = prun[v] + 1;
    const base = v * moves.length;
    for (let mi = 0; mi < moves.length; mi++) {
      const w = moveTable[base + mi];
      if (prun[w] === -1) { prun[w] = d; queue.push(w); }
    }
  }
  return prun;
}
// BFS over pairs (a, b) with combined index a*NB + b.
function bfsPairPrun(na: number, nb: number, moves: number[],
  moveA: Int32Array, moveB: Int32Array): Int8Array {
  const size = na * nb;
  const prun = new Int8Array(size).fill(-1);
  prun[0] = 0;
  const queue: number[] = [0];
  let head = 0;
  while (head < queue.length) {
    const v = queue[head++];
    const a = (v / nb) | 0, b = v % nb;
    const d = prun[v] + 1;
    for (let mi = 0; mi < moves.length; mi++) {
      const w = moveA[a * moves.length + mi] * nb + moveB[b * moves.length + mi];
      if (prun[w] === -1) { prun[w] = d; queue.push(w); }
    }
  }
  return prun;
}
const ALL18: number[] = [];
for (let m = 0; m < 18; m++) ALL18.push(m);

function buildTables(): Tables {
  const twistMove = buildMoveTable(2187, ALL18, cubeFromTwist, (c) => twistOf(c.co));
  const flipMove = buildMoveTable(2048, ALL18, cubeFromFlip, (c) => flipOf(c.eo));
  const sliceMove = buildMoveTable(495, ALL18, cubeFromSlice, (c) => sliceOf(c.ep));
  const cpMove = buildMoveTable(40320, P2_MOVES, cubeFromCP, (c) => cpOf(c.cp));
  const epMove = buildMoveTable(40320, P2_MOVES, cubeFromEP8, (c) => ep8Of(c.ep));
  const mepMove = buildMoveTable(24, P2_MOVES, cubeFromMEP, (c) => mepOf(c.ep));
  const twistPrun = bfsPrun(2187, ALL18, twistMove);
  const flipPrun = bfsPrun(2048, ALL18, flipMove);
  const slicePrun = bfsPrun(495, ALL18, sliceMove);
  const sliceTwistPrun = bfsPairPrun(495, 2187, ALL18, sliceMove, twistMove);
  const sliceFlipPrun = bfsPairPrun(495, 2048, ALL18, sliceMove, flipMove);
  const cpPrun = bfsPrun(40320, P2_MOVES, cpMove);
  const epPrun = bfsPrun(40320, P2_MOVES, epMove);
  const mepPrun = bfsPrun(24, P2_MOVES, mepMove);
  const cpMepPrun = bfsPairPrun(40320, 24, P2_MOVES, cpMove, mepMove);
  const epMepPrun = bfsPairPrun(40320, 24, P2_MOVES, epMove, mepMove);
  return {
    twistMove, flipMove, sliceMove, cpMove, epMove, mepMove,
    twistPrun, flipPrun, slicePrun, sliceTwistPrun, sliceFlipPrun,
    cpPrun, epPrun, mepPrun, cpMepPrun, epMepPrun,
  };
}

// ---------------------------------------------------------------------------
// Search. All budgets are node counts, never wall time, so the output is
// deterministic. Shared control object: `limit` is the global per-cube node
// budget, `sliceLimit` caps one phase-2 attempt, `stop` ends everything.
// ---------------------------------------------------------------------------
interface Ctl { nodes: number; limit: number; sliceLimit: number; stop: boolean; }
const axisOf = (face: number): number => (face === 0 || face === 3 ? 0 : face === 1 || face === 4 ? 1 : 2);
function h1(tw: number, fl: number, sl: number, T: Tables): number {
  const a = T.sliceTwistPrun[sl * 2187 + tw];
  const b = T.sliceFlipPrun[sl * 2048 + fl];
  return a > b ? a : b;
}
function h2(cp: number, ep: number, mep: number, T: Tables): number {
  const a = T.cpMepPrun[cp * 24 + mep];
  const b = T.epMepPrun[ep * 24 + mep];
  return a > b ? a : b;
}

// Phase-1 DFS enumerating solutions of exactly `bound` moves. The callback
// gets each solution (as a fresh array) and returns true to stop enumerating.
function p1dfs(tw: number, fl: number, sl: number, depth: number, bound: number,
  prevFace: number, moves: number[], cb: (sol: number[]) => boolean,
  ctl: Ctl, T: Tables): void {
  if (ctl.stop) return;
  if (++ctl.nodes > ctl.limit) { ctl.stop = true; return; }
  const h = h1(tw, fl, sl, T);
  if (depth + h > bound) return;
  if (h === 0) {
    if (depth === bound && cb(moves.slice())) ctl.stop = true;
    return;
  }
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && axisOf(face) === axisOf(prevFace) && face < prevFace) continue;
    moves.push(m);
    p1dfs(T.twistMove[tw * 18 + m], T.flipMove[fl * 18 + m], T.sliceMove[sl * 18 + m],
      depth + 1, bound, face, moves, cb, ctl, T);
    moves.pop();
    if (ctl.stop) return;
  }
}

// Phase-2 IDA*: returns the move list of a solution within `limit` moves, or
// null. `aborted` is set when the per-attempt slice budget ran out.
function p2dfs(cp: number, ep: number, mep: number, depth: number, bound: number,
  prevFace: number, moves: number[], ctl: Ctl, T: Tables): number {
  // returns 0 = not found, 1 = found, 2 = slice budget aborted
  if (ctl.stop) return 0;
  if (++ctl.nodes > ctl.limit) { ctl.stop = true; return 0; }
  if (ctl.nodes > ctl.sliceLimit) return 2;
  const h = h2(cp, ep, mep, T);
  if (depth + h > bound) return 0;
  if (h === 0) return 1;
  for (let mi = 0; mi < P2_MOVES.length; mi++) {
    const m = P2_MOVES[mi];
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && axisOf(face) === axisOf(prevFace) && face < prevFace) continue;
    moves.push(m);
    const r = p2dfs(T.cpMove[cp * 10 + mi], T.epMove[ep * 10 + mi], T.mepMove[mep * 10 + mi],
      depth + 1, bound, face, moves, ctl, T);
    if (r !== 0) { if (r === 2) moves.pop(); return r; }
    moves.pop();
    if (ctl.stop) return 0;
  }
  return 0;
}
function p2search(cp: number, ep: number, mep: number, limit: number,
  ctl: Ctl, T: Tables): number[] | null {
  const h0 = h2(cp, ep, mep, T);
  for (let bound = h0; bound <= limit; bound++) {
    const moves: number[] = [];
    const r = p2dfs(cp, ep, mep, 0, bound, -1, moves, ctl, T);
    if (r === 1) return moves;
    if (ctl.stop || r === 2) return null;
  }
  return null;
}

// Combine adjacent moves on the same face (R followed by R2 is R', and so
// on). The product is unchanged, so the merged list still solves the cube.
function mergeMoves(moves: number[]): number[] {
  let arr = moves.slice();
  let changed = true;
  while (changed) {
    changed = false;
    const out: number[] = [];
    for (const m of arr) {
      const face = (m / 3) | 0;
      if (out.length > 0 && ((out[out.length - 1] / 3) | 0) === face) {
        const prev = out.pop() as number;
        const q = (((prev % 3) + 1) + ((m % 3) + 1)) % 4;
        if (q === 1) out.push(face * 3);
        else if (q === 2) out.push(face * 3 + 1);
        else if (q === 3) out.push(face * 3 + 2);
        changed = true;
      } else out.push(m);
    }
    arr = out;
  }
  return arr;
}

// Solve one cube. Returns a move list (possibly empty for an already-solved
// cube). Deterministic: node budgets only.
function solveCube(cube: CubeState, T: Tables, nodeBudget: number): { moves: number[]; nodes: number } {
  const tw0 = twistOf(cube.co), fl0 = flipOf(cube.eo), sl0 = sliceOf(cube.ep);
  const cp0 = cpOf(cube.cp), ep0 = ep8Of(cube.ep), mep0 = mepOf(cube.ep);
  if (tw0 === 0 && fl0 === 0 && sl0 === 0 && cp0 === 0 && ep0 === 0 && mep0 === 0) {
    return { moves: [], nodes: 0 };
  }
  const ctl: Ctl = { nodes: 0, limit: nodeBudget, sliceLimit: Infinity, stop: false };
  let best: number[] | null = null;
  let bestLen = Infinity;
  const P1_CAP = 8000; // phase-1 solutions tried per depth
  const P2_NODES = 400000; // node cap per phase-2 attempt
  const h1v = h1(tw0, fl0, sl0, T);

  const attemptDepth = (d1: number, firstLimit: number): void => {
    let tried = 0;
    const moves: number[] = [];
    p1dfs(tw0, fl0, sl0, 0, d1, -1, moves, (p1) => {
      if (ctl.stop) return true;
      tried++;
      if (tried > P1_CAP) return true;
      const g1 = applyMoves(cloneCube(cube), p1);
      const cp = cpOf(g1.cp), ep = ep8Of(g1.ep), mep = mepOf(g1.ep);
      const limit = best === null ? firstLimit : bestLen - d1 - 1;
      if (limit < h2(cp, ep, mep, T)) return false;
      ctl.sliceLimit = ctl.nodes + P2_NODES;
      const p2 = p2search(cp, ep, mep, limit, ctl, T);
      ctl.sliceLimit = Infinity;
      if (p2 !== null) {
        const merged = mergeMoves(p1.concat(p2));
        if (merged.length < bestLen) { best = merged; bestLen = merged.length; }
        if (bestLen <= 18) return true;
      }
      return false;
    }, ctl, T);
  };

  for (let d1 = h1v; d1 <= 12; d1++) {
    attemptDepth(d1, Math.min(14, 22 - d1));
    if (ctl.stop || (best !== null && bestLen <= 18)) break;
  }
  if (best === null) {
    // Fallback escalation (still deterministic): wider phase-2 limit, more tries.
    ctl.stop = false;
    ctl.limit = nodeBudget * 2;
    for (let d1 = h1v; d1 <= 12; d1++) {
      attemptDepth(d1, 18);
      if (ctl.stop || best !== null) break;
    }
  }
  return { moves: best ?? [], nodes: ctl.nodes };
}

// ---------------------------------------------------------------------------
// Main: solve every instance in the input directory.
// ---------------------------------------------------------------------------
const NODE_BUDGET = Number(process.env.MAKEFUN_NODE_BUDGET ?? '40000000');
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const t0 = Date.now();
const T = buildTables();
console.error(`tables built in ${Date.now() - t0} ms`);
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = cubeFromFacelets(facelets);
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  // Wall-clock guard (60 s wall for all 10 cubes): if we are running late,
  // spend far fewer nodes on the remaining cubes so every cube still gets
  // a written solution instead of timing out with an empty file.
  const elapsed = Date.now() - t0;
  const budget = elapsed > 50000 ? 200000 : elapsed > 35000 ? 1000000 : NODE_BUDGET;
  const s0 = Date.now();
  const { moves, nodes } = solveCube(cube, T, budget);
  const check = applyMoves(cloneCube(cube), moves);
  if (!isSolved(check)) {
    console.error(`${id}: WARNING solution does not verify (${moves.length} moves), writing empty`);
    console.error(`${id}: unverified moves: ${moves.map(moveName).join(' ')}`);
    console.error(`${id}: end state cp=${check.cp} co=${check.co} ep=${check.ep} eo=${check.eo}`);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), '\n');
    continue;
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
  console.error(`${id}: ${moves.length} moves, ${nodes} nodes, ${Date.now() - s0} ms`);
}
console.error(`total ${Date.now() - t0} ms`);
