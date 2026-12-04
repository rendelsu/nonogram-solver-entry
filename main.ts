// Nonogram solver entry: line DP propagation + probing + DFS over line completions.
// Robustness (per makefun-brain review nonogram-solver-01-run-20261202):
//  (1) wall-clock guard: only engages near the official 60s run limit, returning the
//      best grid found so far; dev runs finish far below it, so output stays deterministic.
//  (2) deterministic work budget per instance with a minimum reserve kept for every
//      remaining instance, so early instances cannot starve the last ones.
//  (3) non-directory entries under /input are skipped.
//  (4) DP scratch buffers are sized from the actual instance (largest dev line is 70
//      cells, at most 35 blocks), never from a fixed cap that could silently truncate.
import { chmodSync, mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

process.umask(0o022);

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const T0 = Date.now();
const HARD_MS = 56500; // emergency wall-clock guard, just inside the 60s official limit
const COUNT_CAP = 100000;

// Cell values: 0 unknown, 1 filled, 2 empty.
let work = 0; // line analyses performed in the current instance
let workCap = 0; // deterministic per-instance budget (line analyses)
let timeUp = false;

function tick() {
  work++;
  if (work > workCap) throw 'budget';
  if ((work & 1023) === 0 && Date.now() - T0 > HARD_MS) { timeUp = true; throw 'time'; }
}

// Line analysis by block-placement DP.
// F[i][p]: blocks 0..i-1 placed inside cells [0,p), cell p-1 empty (or p==0).
// B[i][p]: blocks i..k-1 placeable inside cells [p,n) with an empty boundary before p.
// C[i][p]: ways to reach F[i][p], capped at COUNT_CAP.
// Returns null on contradiction, else { count, canF, canE }.
function analyze(cells, clue, S) {
  tick();
  const n = cells.length;
  const k = clue.length;
  const W1 = n + 1;
  const F = S.F, B = S.B, C = S.C;
  F.fill(0, 0, (k + 1) * W1);
  B.fill(0, 0, (k + 1) * W1);
  C.fill(0, 0, (k + 1) * W1);
  // emptyPrefix[p]: known-empty cells in [0,p); block [s,s+len) fits iff that count is 0 there.
  const EP = S.EP;
  EP[0] = 0;
  for (let p = 0; p < n; p++) EP[p + 1] = EP[p] + (cells[p] === 2 ? 1 : 0);
  const fits = (s, len) => s + len <= n && EP[s + len] - EP[s] === 0;
  F[0] = 1; C[0] = 1;
  for (let i = 0; i <= k; i++) {
    const base = i * W1;
    for (let p = 0; p <= n; p++) {
      if (!F[base + p]) continue;
      const c = C[base + p];
      if (p < n && cells[p] !== 1) { F[base + p + 1] = 1; C[base + p + 1] = Math.min(COUNT_CAP, C[base + p + 1] + c); }
      if (i < k) {
        const len = clue[i];
        if (fits(p, len)) {
          if (p + len === n) { F[base + W1 + n] = 1; C[base + W1 + n] = Math.min(COUNT_CAP, C[base + W1 + n] + c); }
          else if (cells[p + len] !== 1) { F[base + W1 + p + len + 1] = 1; C[base + W1 + p + len + 1] = Math.min(COUNT_CAP, C[base + W1 + p + len + 1] + c); }
        }
      }
    }
  }
  if (!F[k * W1 + n]) return null;
  B[k * W1 + n] = 1;
  for (let p = n - 1; p >= 0; p--) B[k * W1 + p] = cells[p] !== 1 && B[k * W1 + p + 1] ? 1 : 0;
  for (let i = k - 1; i >= 0; i--) {
    const base = i * W1;
    const len = clue[i];
    B[base + n] = 0;
    for (let p = n - 1; p >= 0; p--) {
      let ok = cells[p] !== 1 && B[base + p + 1] ? 1 : 0;
      if (!ok && fits(p, len)) {
        if (p + len === n) ok = B[base + W1 + n];
        else if (cells[p + len] !== 1) ok = B[base + W1 + p + len + 1];
      }
      B[base + p] = ok;
    }
  }
  const canF = S.canF, canE = S.canE;
  canF.fill(0, 0, n); canE.fill(0, 0, n);
  for (let i = 0; i <= k; i++) {
    const base = i * W1;
    for (let p = 0; p < n; p++) {
      if (F[base + p] && cells[p] !== 1 && B[base + p + 1]) canE[p] = 1;
    }
    if (i < k) {
      const len = clue[i];
      for (let s = 0; s + len <= n; s++) {
        if (!F[base + s] || !fits(s, len)) continue;
        const after = s + len === n ? B[base + W1 + n] : (cells[s + len] !== 1 ? B[base + W1 + s + len + 1] : 0);
        if (after) {
          for (let p = s; p < s + len; p++) canF[p] = 1;
          if (s + len < n) canE[s + len] = 1; // the separator cell after this block
        }
      }
    }
  }
  return { count: C[k * W1 + n], canF, canE, F, B };
}

// Enumerate up to `limit` completions of a line (arrays of 1/2), pruned by B.
function completions(cells, clue, S, limit) {
  const n = cells.length;
  const k = clue.length;
  const W1 = n + 1;
  const B = S.B, EP = S.EP;
  const fits = (s, len) => s + len <= n && EP[s + len] - EP[s] === 0;
  const out = [];
  const cur = new Int8Array(n);
  const gen = (i, p) => {
    if (out.length >= limit) return;
    if (i === k) {
      for (let q = p; q < n; q++) { if (cells[q] === 1) return; cur[q] = 2; }
      out.push(Int8Array.from(cur));
      return;
    }
    if (!B[i * W1 + p]) return;
    const len = clue[i];
    if (fits(p, len)) {
      for (let q = p; q < p + len; q++) cur[q] = 1;
      if (p + len === n) gen(i + 1, n);
      else if (cells[p + len] !== 1) { cur[p + len] = 2; gen(i + 1, p + len + 1); }
      if (out.length >= limit) return;
    }
    if (p < n && cells[p] !== 1) { cur[p] = 2; gen(i, p + 1); }
  };
  gen(0, 0);
  return out;
}

// Solver state for one instance.
function makeSolver(W, H, rowClues, colClues) {
  const maxN = Math.max(W, H);
  let maxK = 0;
  for (const c of rowClues) if (c.length > maxK) maxK = c.length;
  for (const c of colClues) if (c.length > maxK) maxK = c.length;
  // Scratch sized from this instance: (maxK+1)*(maxN+1) states always suffice.
  const S = {
    F: new Uint8Array((maxK + 1) * (maxN + 1)),
    B: new Uint8Array((maxK + 1) * (maxN + 1)),
    C: new Float64Array((maxK + 1) * (maxN + 1)),
    EP: new Int32Array(maxN + 1),
    canF: new Uint8Array(maxN),
    canE: new Uint8Array(maxN),
    line: new Int8Array(maxN),
  };
  const rowCount = new Float64Array(H);
  const colCount = new Float64Array(W);

  function getLine(grid, isRow, idx) {
    const line = S.line;
    if (isRow) { const off = idx * W; for (let c = 0; c < W; c++) line[c] = grid[off + c]; return line.subarray(0, W); }
    for (let r = 0; r < H; r++) line[r] = grid[r * W + idx];
    return line.subarray(0, H);
  }

  function setLine(grid, isRow, idx, vals) {
    if (isRow) { const off = idx * W; for (let c = 0; c < W; c++) grid[off + c] = vals[c]; }
    else for (let r = 0; r < H; r++) grid[r * W + idx] = vals[r];
  }

  // Propagate forced cells from the given seed lines. Line ids: rows 0..H-1, cols H..H+W-1.
  // Returns false on contradiction.
  function propagate(grid, seeds) {
    const inQ = new Uint8Array(H + W);
    const q = [];
    const push = (id) => { if (!inQ[id]) { inQ[id] = 1; q.push(id); } };
    for (const s of seeds) push(s);
    while (q.length) {
      const id = q.pop();
      inQ[id] = 0;
      const isRow = id < H;
      const idx = isRow ? id : id - H;
      const clue = isRow ? rowClues[idx] : colClues[idx];
      const line = getLine(grid, isRow, idx);
      const a = analyze(line, clue, S);
      if (!a) return false;
      if (isRow) rowCount[idx] = a.count; else colCount[idx] = a.count;
      const n = line.length;
      for (let p = 0; p < n; p++) {
        if (line[p] !== 0) continue;
        let v = 0;
        if (a.canF[p] && !a.canE[p]) v = 1;
        else if (a.canE[p] && !a.canF[p]) v = 2;
        if (v) {
          if (isRow) { grid[idx * W + p] = v; push(H + p); }
          else { grid[p * W + idx] = v; push(p); }
        }
      }
    }
    return true;
  }

  function allSeeds() {
    const s = [];
    for (let i = 0; i < H + W; i++) s.push(i);
    return s;
  }

  function unknownCount(grid) {
    let u = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === 0) u++;
    return u;
  }

  return { S, rowCount, colCount, getLine, setLine, propagate, allSeeds, unknownCount, W, H, rowClues, colClues };
}

// Probing: test unknown cells both ways with propagation only. A contradiction forces
// the opposite value; cells forced identically in both branches are forced too.
// Returns false on contradiction.
function probe(sv, grid, maxCells) {
  const { W, H } = sv;
  let changed = true;
  while (changed) {
    changed = false;
    const unknowns = [];
    for (let i = 0; i < grid.length; i++) if (grid[i] === 0) unknowns.push(i);
    if (!unknowns.length) return true;
    const probeList = unknowns.length <= maxCells ? unknowns : unknowns.slice(0, maxCells);
    for (const idx of probeList) {
      if (grid[idx] !== 0) continue;
      const r = (idx / W) | 0, c = idx % W;
      const seeds = [r, H + c];
      const g1 = Int8Array.from(grid); g1[idx] = 1;
      const ok1 = sv.propagate(g1, seeds);
      const g2 = Int8Array.from(grid); g2[idx] = 2;
      const ok2 = sv.propagate(g2, seeds);
      if (!ok1 && !ok2) return false;
      if (!ok1 || !ok2) {
        grid[idx] = ok1 ? 1 : 2;
        if (!sv.propagate(grid, seeds)) return false;
        changed = true;
        continue;
      }
      // Intersection: cells decided the same way in both branches are forced.
      let forced = null;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === 0 && g1[i] !== 0 && g1[i] === g2[i]) (forced ??= []).push(i, g1[i]);
      }
      if (forced) {
        const fseeds = [];
        for (let j = 0; j < forced.length; j += 2) {
          const i = forced[j];
          grid[i] = forced[j + 1];
          fseeds.push((i / W) | 0, H + (i % W));
        }
        if (!sv.propagate(grid, fseeds)) return false;
        changed = true;
      }
    }
  }
  return true;
}

let bestGrid = null;
let bestUnknown = Infinity;

function noteBest(sv, grid) {
  const u = sv.unknownCount(grid);
  if (u < bestUnknown) { bestUnknown = u; bestGrid = Int8Array.from(grid); }
}

// Depth-first search: branch over the completions of the line with the fewest
// completions (capped), else over one cell of that line. Deterministic order.
function search(sv, grid, depth) {
  if (!sv.propagate(grid, sv.allSeeds())) return null;
  const maxProbe = depth === 0 ? 100000 : 90;
  if (depth === 0 || sv.unknownCount(grid) <= 2500) {
    if (!probe(sv, grid, maxProbe)) return null;
  }
  noteBest(sv, grid);
  const { W, H } = sv;
  if (bestUnknown === 0) return bestGrid;
  // Refresh line completion counts and pick the tightest line with unknowns.
  let bestLine = -1, bestCnt = Infinity;
  for (let r = 0; r < H; r++) {
    let hasU = false;
    for (let c = 0; c < W; c++) if (grid[r * W + c] === 0) { hasU = true; break; }
    if (!hasU) continue;
    const a = analyze(sv.getLine(grid, true, r), sv.rowClues[r], sv.S);
    if (!a) return null;
    sv.rowCount[r] = a.count;
    if (a.count < bestCnt) { bestCnt = a.count; bestLine = r; }
  }
  for (let c = 0; c < W; c++) {
    let hasU = false;
    for (let r = 0; r < H; r++) if (grid[r * W + c] === 0) { hasU = true; break; }
    if (!hasU) continue;
    const a = analyze(sv.getLine(grid, false, c), sv.colClues[c], sv.S);
    if (!a) return null;
    sv.colCount[c] = a.count;
    if (a.count < bestCnt) { bestCnt = a.count; bestLine = H + c; }
  }
  if (bestLine < 0) return grid; // complete
  const isRow = bestLine < H;
  const idx = isRow ? bestLine : bestLine - H;
  const clue = isRow ? sv.rowClues[idx] : sv.colClues[idx];
  const line = Int8Array.from(sv.getLine(grid, isRow, idx));
  if (bestCnt <= 48) {
    const a = analyze(line, clue, sv.S);
    if (!a) return null;
    const comps = completions(line, clue, sv.S, 48);
    for (const comp of comps) {
      const g = Int8Array.from(grid);
      sv.setLine(g, isRow, idx, comp);
      const r = search(sv, g, depth + 1);
      if (r) return r;
    }
    return null;
  }
  // Many completions: branch on the first unknown cell of the tightest line,
  // trying the value whose propagation decides more cells first.
  let cellPos = -1;
  for (let p = 0; p < line.length; p++) if (line[p] === 0) { cellPos = p; break; }
  const cellIdx = isRow ? idx * W + cellPos : cellPos * W + idx;
  const scored = [];
  for (const v of [1, 2]) {
    const g = Int8Array.from(grid);
    g[cellIdx] = v;
    const ok = sv.propagate(g, [isRow ? idx : cellPos, H + (isRow ? cellPos : idx)]);
    scored.push({ v, ok, u: ok ? sv.unknownCount(g) : Infinity });
  }
  scored.sort((x, y) => x.u - y.u);
  for (const s of scored) {
    if (!s.ok) continue;
    const g = Int8Array.from(grid);
    g[cellIdx] = s.v;
    const r = search(sv, g, depth + 1);
    if (r) return r;
  }
  return null;
}

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (s) => {
    const t = (s ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number).filter((x) => x > 0);
  };
  const rowClues = [];
  for (let r = 0; r < H; r++) rowClues.push(clue(lines[1 + r]));
  const colClues = [];
  for (let c = 0; c < W; c++) colClues.push(clue(lines[1 + H + c]));
  return { W, H, rowClues, colClues };
}

function gridText(grid, W, H) {
  const rows = [];
  for (let r = 0; r < H; r++) {
    let s = '';
    for (let c = 0; c < W; c++) s += grid && grid[r * W + c] === 1 ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

function writeOut(id, text) {
  const dir = join(O, id);
  mkdirSync(dir, { recursive: true, mode: 0o755 });
  const f = join(dir, 'solution.txt');
  writeFileSync(f, text);
  chmodSync(f, 0o644);
}

// Instance list: directories only, sorted for determinism.
const ids = [];
for (const name of readdirSync(I).sort()) {
  try { if (statSync(join(I, name)).isDirectory()) ids.push(name); } catch { /* skip unreadable entry */ }
}

// Parse all puzzles first so the work budget can be allocated by area.
const puzzles = ids.map((id) => {
  try { return { id, p: parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }; }
  catch { return { id, p: null }; }
});

// Deterministic budget: TOTAL line analyses across the set. Each instance may use up
// to 2.5x its area-weighted fair share of what remains, but a minimum reserve is
// always kept for every instance still to come, so the last ones never starve.
const TOTAL_WORK = 600000;
const RESERVE = 6000;
const ABS_CAP = 120000; // no single instance may burn more than this, however hard
let remainingWork = TOTAL_WORK;
let remainingWeight = 0;
for (const { p } of puzzles) if (p) remainingWeight += p.W * p.H;

for (let pi = 0; pi < puzzles.length; pi++) {
  const { id, p } = puzzles[pi];
  if (!p) continue;
  const left = puzzles.length - pi;
  const w = p.W * p.H;
  const fair = remainingWeight > 0 ? Math.floor(remainingWork * w / remainingWeight * 2.5) : remainingWork;
  workCap = Math.max(RESERVE, Math.min(ABS_CAP, remainingWork - RESERVE * (left - 1), fair));
  work = 0;
  bestGrid = null;
  bestUnknown = Infinity;
  const sv = makeSolver(p.W, p.H, p.rowClues, p.colClues);
  const grid = new Int8Array(p.W * p.H);
  let solved = null;
  try {
    solved = search(sv, grid, 0);
  } catch (e) {
    if (e !== 'budget' && e !== 'time') throw e;
  }
  writeOut(id, gridText(solved ?? bestGrid, p.W, p.H));
  remainingWork -= work;
  remainingWeight -= w;
  if (timeUp) {
    // Wall-clock guard engaged: still emit valid-format answers for the rest.
    for (let pj = pi + 1; pj < puzzles.length; pj++) {
      const q = puzzles[pj];
      if (q.p) writeOut(q.id, gridText(null, q.p.W, q.p.H));
    }
    break;
  }
}
