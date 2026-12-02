import { chmodSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
process.umask(0o022);

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const autoCache = new Map();

function getAuto(clue) {
  const key = clue.join(',');
  let auto = autoCache.get(key);
  if (auto) return auto;
  const m = clue.length;
  const bId = [];
  let next = m + 1;
  for (let b = 0; b < m; b++) {
    bId.push([]);
    for (let rem = 0; rem < clue[b]; rem++) bId[b].push(next++);
  }
  const S = next;
  const transE = new Int16Array(S).fill(-1);
  const transF = new Int16Array(S).fill(-1);
  const accept = new Uint8Array(S);
  for (let b = 0; b <= m; b++) {
    transE[b] = b;
    if (b < m) transF[b] = bId[b][clue[b] - 1];
  }
  accept[m] = 1;
  for (let b = 0; b < m; b++) {
    for (let rem = 0; rem < clue[b]; rem++) {
      const s = bId[b][rem];
      if (rem > 0) transF[s] = bId[b][rem - 1];
      else transE[s] = b + 1;
    }
  }
  if (m > 0) accept[bId[m - 1][0]] = 1;
  auto = { S, transE, transF, accept, start: 0 };
  autoCache.set(key, auto);
  return auto;
}

function lineBackward(values, clue) {
  const n = values.length;
  const auto = getAuto(clue);
  const S = auto.S;
  const g = new Uint8Array((n + 1) * S);
  for (let s = 0; s < S; s++) g[n * S + s] = auto.accept[s];
  for (let i = n - 1; i >= 0; i--) {
    const v = values[i];
    const base = i * S;
    const nb = (i + 1) * S;
    for (let s = 0; s < S; s++) {
      let ok = 0;
      if (v !== EMPTY) {
        const t = auto.transF[s];
        if (t >= 0 && g[nb + t]) ok = 1;
      }
      if (!ok && v !== FILLED) {
        const t = auto.transE[s];
        if (t >= 0 && g[nb + t]) ok = 1;
      }
      g[base + s] = ok;
    }
  }
  return { auto, g };
}

const fBuf = new Uint8Array(32768);
const gBuf = new Uint8Array(32768);

function lineAnalyze(values, clue) {
  const n = values.length;
  const auto = getAuto(clue);
  const S = auto.S;
  const size = (n + 1) * S;
  const f = fBuf.subarray(0, size);
  const g = gBuf.subarray(0, size);
  f.fill(0);
  g.fill(0);
  f[auto.start] = 1;
  for (let i = 0; i < n; i++) {
    const v = values[i];
    const base = i * S;
    const nb = (i + 1) * S;
    for (let s = 0; s < S; s++) {
      if (!f[base + s]) continue;
      if (v !== EMPTY) {
        const t = auto.transF[s];
        if (t >= 0) f[nb + t] = 1;
      }
      if (v !== FILLED) {
        const t = auto.transE[s];
        if (t >= 0) f[nb + t] = 1;
      }
    }
  }
  for (let s = 0; s < S; s++) g[n * S + s] = auto.accept[s];
  for (let i = n - 1; i >= 0; i--) {
    const v = values[i];
    const base = i * S;
    const nb = (i + 1) * S;
    for (let s = 0; s < S; s++) {
      let ok = 0;
      if (v !== EMPTY) {
        const t = auto.transF[s];
        if (t >= 0 && g[nb + t]) ok = 1;
      }
      if (!ok && v !== FILLED) {
        const t = auto.transE[s];
        if (t >= 0 && g[nb + t]) ok = 1;
      }
      g[base + s] = ok;
    }
  }
  if (!g[auto.start]) return null;
  const forced = new Int8Array(n);
  for (let i = 0; i < n; i++) {
    const v = values[i];
    const base = i * S;
    const nb = (i + 1) * S;
    let canF = 0;
    let canE = 0;
    for (let s = 0; s < S; s++) {
      if (!f[base + s]) continue;
      if (v !== EMPTY) {
        const t = auto.transF[s];
        if (t >= 0 && g[nb + t]) canF = 1;
      }
      if (v !== FILLED) {
        const t = auto.transE[s];
        if (t >= 0 && g[nb + t]) canE = 1;
      }
      if (canF && canE) break;
    }
    if (!canF && !canE) return null;
    if (canF && !canE) forced[i] = FILLED;
    else if (canE && !canF) forced[i] = EMPTY;
  }
  return forced;
}

function lineCount(values, clue, cap) {
  const n = values.length;
  const auto = getAuto(clue);
  const S = auto.S;
  let cur = new Float64Array(S);
  let nxt = new Float64Array(S);
  cur[auto.start] = 1;
  for (let i = 0; i < n; i++) {
    nxt.fill(0);
    const v = values[i];
    for (let s = 0; s < S; s++) {
      const c = cur[s];
      if (!c) continue;
      if (v !== EMPTY) {
        const t = auto.transF[s];
        if (t >= 0) nxt[t] = Math.min(cap + 1, nxt[t] + c);
      }
      if (v !== FILLED) {
        const t = auto.transE[s];
        if (t >= 0) nxt[t] = Math.min(cap + 1, nxt[t] + c);
      }
    }
    const tmp = cur;
    cur = nxt;
    nxt = tmp;
  }
  let total = 0;
  for (let s = 0; s < S; s++) if (auto.accept[s]) total = Math.min(cap + 1, total + cur[s]);
  return total;
}

function lineCompletions(values, clue, limit) {
  const n = values.length;
  const back = lineBackward(values, clue);
  const auto = back.auto;
  const g = back.g;
  const S = auto.S;
  const out = [];
  const cur = new Int8Array(n);
  function rec(i, s) {
    if (out.length >= limit) return;
    if (i === n) {
      if (auto.accept[s]) out.push(cur.slice());
      return;
    }
    const v = values[i];
    const nb = (i + 1) * S;
    if (v !== FILLED) {
      const t = auto.transE[s];
      if (t >= 0 && g[nb + t]) {
        cur[i] = EMPTY;
        rec(i + 1, t);
      }
    }
    if (v !== EMPTY) {
      const t = auto.transF[s];
      if (t >= 0 && g[nb + t]) {
        cur[i] = FILLED;
        rec(i + 1, t);
      }
    }
  }
  if (g[auto.start]) rec(0, auto.start);
  return out;
}

function parsePuzzle(text) {
  const lines = text.split('\n');
  const first = lines[0].trim().split(/\s+/).map(Number);
  const width = first[0];
  const height = first[1];
  const clue = (s) => {
    const t = (s ?? '').trim();
    if (!t || t === '0') return [];
    return t.split(/\s+/).map(Number).filter((x) => x > 0);
  };
  const rows = [];
  const cols = [];
  for (let r = 0; r < height; r++) rows.push(clue(lines[1 + r]));
  for (let c = 0; c < width; c++) cols.push(clue(lines[1 + height + c]));
  return { width, height, rows, cols };
}

function lineValues(p, grid, line) {
  if (line < p.height) {
    const r = line;
    const vals = new Int8Array(p.width);
    for (let c = 0; c < p.width; c++) vals[c] = grid[r * p.width + c];
    return vals;
  }
  const c = line - p.height;
  const vals = new Int8Array(p.height);
  for (let r = 0; r < p.height; r++) vals[r] = grid[r * p.width + c];
  return vals;
}

function lineClue(p, line) {
  return line < p.height ? p.rows[line] : p.cols[line - p.height];
}

function propagate(p, grid, initial, budget) {
  const totalLines = p.height + p.width;
  const inq = new Uint8Array(totalLines);
  const queue = [];
  let head = 0;
  function push(line) {
    if (!inq[line]) {
      inq[line] = 1;
      queue.push(line);
    }
  }
  for (const line of initial) push(line);
  while (head < queue.length) {
    const line = queue[head++];
    inq[line] = 0;
    if (budget.lines-- <= 0) return 'budget';
    const vals = lineValues(p, grid, line);
    const forced = lineAnalyze(vals, lineClue(p, line));
    if (!forced) return 'contradiction';
    if (line < p.height) {
      const r = line;
      for (let c = 0; c < p.width; c++) {
        const fv = forced[c];
        if (!fv) continue;
        const idx = r * p.width + c;
        if (grid[idx] === UNKNOWN) {
          grid[idx] = fv;
          push(p.height + c);
        } else if (grid[idx] !== fv) return 'contradiction';
      }
    } else {
      const c = line - p.height;
      for (let r = 0; r < p.height; r++) {
        const fv = forced[r];
        if (!fv) continue;
        const idx = r * p.width + c;
        if (grid[idx] === UNKNOWN) {
          grid[idx] = fv;
          push(r);
        } else if (grid[idx] !== fv) return 'contradiction';
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return 'solved';
}

function allLines(p) {
  const lines = [];
  for (let i = 0; i < p.height + p.width; i++) lines.push(i);
  return lines;
}

function unknownCounts(p, grid) {
  const rowU = new Int32Array(p.height);
  const colU = new Int32Array(p.width);
  for (let r = 0; r < p.height; r++) {
    for (let c = 0; c < p.width; c++) {
      if (grid[r * p.width + c] === UNKNOWN) {
        rowU[r]++;
        colU[c]++;
      }
    }
  }
  return { rowU, colU };
}

function probe(p, grid, budget) {
  for (let round = 0; round < 10; round++) {
    const { rowU, colU } = unknownCounts(p, grid);
    const cand = [];
    for (let r = 0; r < p.height; r++) {
      for (let c = 0; c < p.width; c++) {
        const idx = r * p.width + c;
        if (grid[idx] === UNKNOWN) cand.push(idx);
      }
    }
    if (!cand.length) return 'solved';
    cand.sort((a, b) => {
      const ar = Math.floor(a / p.width);
      const ac = a % p.width;
      const br = Math.floor(b / p.width);
      const bc = b % p.width;
      const am = Math.min(rowU[ar], colU[ac]);
      const bm = Math.min(rowU[br], colU[bc]);
      if (am !== bm) return am - bm;
      const as = rowU[ar] + colU[ac];
      const bs = rowU[br] + colU[bc];
      if (as !== bs) return as - bs;
      return a - b;
    });
    let progress = false;
    const limit = Math.min(cand.length, 220);
    for (let ci = 0; ci < limit; ci++) {
      const idx = cand[ci];
      if (grid[idx] !== UNKNOWN) continue;
      const r = Math.floor(idx / p.width);
      const c = idx % p.width;
      const trials = [];
      for (const val of [FILLED, EMPTY]) {
        const trial = grid.slice();
        trial[idx] = val;
        const st = propagate(p, trial, [r, p.height + c], budget);
        if (st === 'solved') {
          grid.set(trial);
          return 'solved';
        }
        trials.push({ st, trial });
        if (st === 'budget') return 'budget';
      }
      const bad0 = trials[0].st === 'contradiction';
      const bad1 = trials[1].st === 'contradiction';
      if (bad0 && bad1) return 'contradiction';
      if (bad0 !== bad1) {
        grid[idx] = bad0 ? EMPTY : FILLED;
        const st = propagate(p, grid, [r, p.height + c], budget);
        if (st !== 'stuck') return st;
        progress = true;
        break;
      }
      const affected = new Set();
      let common = 0;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const a = trials[0].trial[i];
        const b = trials[1].trial[i];
        if (a !== UNKNOWN && a === b) {
          grid[i] = a;
          common++;
          affected.add(Math.floor(i / p.width));
          affected.add(p.height + (i % p.width));
        }
      }
      if (common) {
        const st = propagate(p, grid, [...affected], budget);
        if (st !== 'stuck') return st;
        progress = true;
        break;
      }
    }
    if (!progress) return 'stuck';
  }
  return 'stuck';
}

function chooseLine(p, grid, budget, rng) {
  const cap = 32;
  const cands = [];
  for (let line = 0; line < p.height + p.width; line++) {
    const vals = lineValues(p, grid, line);
    let unk = 0;
    for (const v of vals) if (v === UNKNOWN) unk++;
    if (!unk) continue;
    if (budget.lines-- <= 0) break;
    const count = lineCount(vals, lineClue(p, line), cap);
    if (count >= 2) cands.push({ line, count, unk });
  }
  if (!cands.length) return { line: -1, count: Infinity };
  cands.sort((a, b) => (a.count - b.count) || (b.unk - a.unk) || (a.line - b.line));
  const pick = cands[Math.min(cands.length - 1, Math.floor(rng() * Math.min(3, cands.length)))];
  return { line: pick.line, count: pick.count };
}

function dfs(p, grid, budget, depth, rng) {
  if (budget.nodes-- <= 0 || depth > 240) return null;
  const chosen = chooseLine(p, grid, budget, rng);
  if (chosen.line < 0) return null;
  const line = chosen.line;
  const vals = lineValues(p, grid, line);
  if (chosen.count <= 32) {
    const completions = lineCompletions(vals, lineClue(p, line), chosen.count);
    for (const comp of completions) {
      const child = grid.slice();
      const affected = new Set([line]);
      if (line < p.height) {
        const r = line;
        for (let c = 0; c < p.width; c++) {
          const idx = r * p.width + c;
          if (child[idx] === UNKNOWN) {
            child[idx] = comp[c];
            affected.add(p.height + c);
          }
        }
      } else {
        const c = line - p.height;
        for (let r = 0; r < p.height; r++) {
          const idx = r * p.width + c;
          if (child[idx] === UNKNOWN) {
            child[idx] = comp[r];
            affected.add(r);
          }
        }
      }
      const st = propagate(p, child, [...affected], budget);
      if (st === 'solved') return child;
      if (st === 'stuck') {
        const got = dfs(p, child, budget, depth + 1, rng);
        if (got) return got;
      }
      if (budget.nodes <= 0 || budget.lines <= 0) return null;
    }
    return null;
  }
  const { rowU, colU } = unknownCounts(p, grid);
  let bestIdx = -1;
  let bestScore = Infinity;
  for (let r = 0; r < p.height; r++) {
    for (let c = 0; c < p.width; c++) {
      const idx = r * p.width + c;
      if (grid[idx] !== UNKNOWN) continue;
      const score = Math.min(rowU[r], colU[c]) * 1000 + rowU[r] + colU[c];
      if (score < bestScore) {
        bestScore = score;
        bestIdx = idx;
      }
    }
  }
  if (bestIdx < 0) return null;
  const r = Math.floor(bestIdx / p.width);
  const c = bestIdx % p.width;
  const rowVals = lineValues(p, grid, r);
  const withF = rowVals.slice();
  withF[c] = FILLED;
  const withE = rowVals.slice();
  withE[c] = EMPTY;
  const order = lineCount(withF, p.rows[r], 4096) >= lineCount(withE, p.rows[r], 4096) ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const val of order) {
    const child = grid.slice();
    child[bestIdx] = val;
    const st = propagate(p, child, [r, p.height + c], budget);
    if (st === 'solved') return child;
    if (st === 'stuck') {
      const got = dfs(p, child, budget, depth + 1, rng);
      if (got) return got;
    }
    if (budget.nodes <= 0 || budget.lines <= 0) return null;
  }
  return null;
}

function solvePuzzle(p, globalBudget) {
  const area = p.width * p.height;
  const lines = area < 700 ? 250000 : (area < 2100 ? 190000 : 80000);
  const nodes = area < 700 ? 40000 : (area < 2100 ? 22000 : 7000);
  const budget = { lines: Math.min(lines, globalBudget.lines), nodes };
  let seed = 2166136261;
  for (const cl of p.rows) for (const x of cl) { seed ^= x + 31; seed = Math.imul(seed, 16777619); }
  for (const cl of p.cols) for (const x of cl) { seed ^= x + 57; seed = Math.imul(seed, 16777619); }
  function rng() {
    seed |= 0;
    seed = seed + 0x6D2B79F5 | 0;
    let t = Math.imul(seed ^ seed >>> 15, 1 | seed);
    t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
    return ((t ^ t >>> 14) >>> 0) / 4294967296;
  }
  const grid = new Int8Array(area);
  let st = propagate(p, grid, allLines(p), budget);
  if (st === 'solved') return grid;
  if (st === 'stuck') {
    st = probe(p, grid, budget);
    if (st === 'solved') return grid;
  }
  if (st === 'stuck') {
    for (let restart = 0; restart < 6 && budget.lines > 0; restart++) {
      const slice = { lines: budget.lines, nodes: Math.max(1500, Math.floor(nodes / 6)) };
      const got = dfs(p, grid.slice(), slice, 0, rng);
      budget.lines = slice.lines;
      if (got) return got;
    }
  }
  globalBudget.lines -= Math.max(0, Math.min(lines, globalBudget.lines) - budget.lines);
  return grid;
}

function gridText(p, grid) {
  const rows = [];
  for (let r = 0; r < p.height; r++) {
    let row = '';
    for (let c = 0; c < p.width; c++) row += grid[r * p.width + c] === FILLED ? '#' : '.';
    rows.push(row);
  }
  return rows.join('\n') + '\n';
}

const globalBudget = { lines: 1000000 };
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(puzzle, globalBudget);
  const outDir = join(O, id);
  mkdirSync(outDir, { recursive: true, mode: 0o755 });
  const outFile = join(outDir, 'solution.txt');
  writeFileSync(outFile, gridText(puzzle, grid));
  chmodSync(outFile, 0o644);
}
