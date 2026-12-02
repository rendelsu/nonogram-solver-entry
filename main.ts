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
  const g = gBuf.subarray(0, (n + 1) * S);
  g.fill(0);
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

const analyzeCache = new Map();
const countCache = new Map();
const clueIds = new WeakMap();
let nextClueId = 1;

function clueIdOf(clue) {
  let id = clueIds.get(clue);
  if (id === undefined) {
    id = nextClueId++;
    clueIds.set(clue, id);
  }
  return id;
}

function lineHash(values, clue) {
  let h = 2166136261 ^ clueIdOf(clue);
  for (let i = 0; i < values.length; i++) {
    h ^= values[i] + 1;
    h = Math.imul(h, 16777619);
  }
  return clueIdOf(clue) * 4294967296 + (h >>> 0);
}

function valsEqual(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function cacheLookup(map, key, values) {
  const entry = map.get(key);
  if (entry && valsEqual(entry.vals, values)) return entry;
  return null;
}

function lineAnalyze(values, clue) {
  const key = lineHash(values, clue);
  const hit = cacheLookup(analyzeCache, key, values);
  if (hit) return hit.value;
  const forced = lineAnalyzeRaw(values, clue);
  if (analyzeCache.size < 300000) analyzeCache.set(key, { vals: values.slice(), value: forced });
  return forced;
}

function lineAnalyzeRaw(values, clue) {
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
  const key = cap * 281474976710656 + lineHash(values, clue);
  const hit = cacheLookup(countCache, key, values);
  if (hit) return hit.value;
  const total = lineCountRaw(values, clue, cap);
  if (countCache.size < 300000) countCache.set(key, { vals: values.slice(), value: total });
  return total;
}

const countBufA = new Float64Array(1024);
const countBufB = new Float64Array(1024);

function lineCountRaw(values, clue, cap) {
  const n = values.length;
  const auto = getAuto(clue);
  const S = auto.S;
  let cur = countBufA.subarray(0, S);
  let nxt = countBufB.subarray(0, S);
  cur.fill(0);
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

const valsBuf = new Int8Array(512);

function lineValues(p, grid, line) {
  if (line < p.height) {
    const r = line;
    const vals = valsBuf.subarray(0, p.width);
    for (let c = 0; c < p.width; c++) vals[c] = grid[r * p.width + c];
    return vals;
  }
  const c = line - p.height;
  const vals = valsBuf.subarray(0, p.height);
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
    const vals = lineValues(p, grid, line);
    const clue = lineClue(p, line);
    if (!cacheLookup(analyzeCache, lineHash(vals, clue), vals) && budget.lines-- <= 0) return 'budget';
    const forced = lineAnalyze(vals, clue);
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

function probe(p, grid, budget, deep) {
  for (let round = 0; round < 10; round++) {
    const lineInfo = [];
    for (let line = 0; line < p.height + p.width; line++) {
      const vals = lineValues(p, grid, line);
      let unk = 0;
      for (const v of vals) if (v === UNKNOWN) unk++;
      if (!unk) continue;
      const next = firstBlockStarts(vals, lineClue(p, line));
      const startsLen = next ? next.starts.length : Infinity;
      lineInfo.push({ line, startsLen });
    }
    if (!lineInfo.length) return 'solved';
    lineInfo.sort((a, b) => (a.startsLen - b.startsLen) || (a.line - b.line));
    const candSet = new Set();
    for (const info of lineInfo.slice(0, 16)) {
      const line = info.line;
      if (line < p.height) {
        for (let c = 0; c < p.width; c++) {
          const idx = line * p.width + c;
          if (grid[idx] === UNKNOWN) candSet.add(idx);
        }
      } else {
        const c = line - p.height;
        for (let r = 0; r < p.height; r++) {
          const idx = r * p.width + c;
          if (grid[idx] === UNKNOWN) candSet.add(idx);
        }
      }
    }
    const cand = [...candSet];
    if (!cand.length) return 'solved';
    let progress = false;
    const limit = Math.min(cand.length, 300);
    for (let ci = 0; ci < limit; ci++) {
      const idx = cand[ci];
      if (grid[idx] !== UNKNOWN) continue;
      const r = Math.floor(idx / p.width);
      const c = idx % p.width;
      const trials = [];
      for (const val of [FILLED, EMPTY]) {
        const trial = grid.slice();
        trial[idx] = val;
        let st = propagate(p, trial, [r, p.height + c], budget);
        if (deep && st === 'stuck') st = blockProbe(p, trial, budget);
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

function applyLine(p, grid, line, comp) {
  const affected = new Set([line]);
  if (line < p.height) {
    const r = line;
    for (let c = 0; c < p.width; c++) {
      const idx = r * p.width + c;
      if (grid[idx] === UNKNOWN) {
        grid[idx] = comp[c];
        affected.add(p.height + c);
      }
    }
  } else {
    const c = line - p.height;
    for (let r = 0; r < p.height; r++) {
      const idx = r * p.width + c;
      if (grid[idx] === UNKNOWN) {
        grid[idx] = comp[r];
        affected.add(r);
      }
    }
  }
  return affected;
}

function lineProbe(p, grid, budget) {
  for (let round = 0; round < 10; round++) {
    const lines = [];
    for (let line = 0; line < p.height + p.width; line++) {
      const vals = lineValues(p, grid, line);
      let unk = 0;
      for (const v of vals) if (v === UNKNOWN) unk++;
      if (!unk) continue;
      const count = lineCount(vals, lineClue(p, line), 24);
      if (count >= 2 && count <= 24) lines.push({ line, count });
    }
    if (!lines.length) return 'stuck';
    lines.sort((a, b) => (a.count - b.count) || (a.line - b.line));
    let progress = false;
    for (const cand of lines.slice(0, 48)) {
      const line = cand.line;
      const vals = lineValues(p, grid, line);
      const comps = lineCompletions(vals, lineClue(p, line), 24);
      const survivors = [];
      for (const comp of comps) {
        const child = grid.slice();
        const affected = applyLine(p, child, line, comp);
        const st = propagate(p, child, [...affected], budget);
        if (st === 'solved') {
          grid.set(child);
          return 'solved';
        }
        if (st === 'budget') return 'budget';
        if (st === 'stuck') survivors.push(child);
      }
      if (!survivors.length) return 'contradiction';
      const affected = new Set();
      let common = 0;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const v = survivors[0][i];
        if (v === UNKNOWN) continue;
        let same = true;
        for (let s = 1; s < survivors.length; s++) {
          if (survivors[s][i] !== v) { same = false; break; }
        }
        if (same) {
          grid[i] = v;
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

function blockProbe(p, grid, budget, maxStarts, maxLines, maxRounds) {
  const startsCap = maxStarts ?? 8;
  const linesCap = maxLines ?? 24;
  const roundsCap = maxRounds ?? 10;
  for (let round = 0; round < roundsCap; round++) {
    const lines = [];
    for (let line = 0; line < p.height + p.width; line++) {
      const vals = lineValues(p, grid, line);
      let unk = 0;
      for (const v of vals) if (v === UNKNOWN) unk++;
      if (!unk) continue;
      const next = firstBlockStarts(vals, lineClue(p, line));
      if (next && next.starts.length >= 2 && next.starts.length <= startsCap) lines.push({ line, next });
    }
    if (!lines.length) return 'stuck';
    lines.sort((a, b) => (a.next.starts.length - b.next.starts.length) || (a.line - b.line));
    let progress = false;
    for (const cand of lines.slice(0, linesCap)) {
      const clue = lineClue(p, cand.line);
      const survivors = [];
      for (const s of cand.next.starts) {
        const child = grid.slice();
        const affected = applyBlockStart(p, child, cand.line, s, clue[cand.next.block]);
        const st = propagate(p, child, [...affected], budget);
        if (st === 'solved') {
          grid.set(child);
          return 'solved';
        }
        if (st === 'budget') return 'budget';
        if (st === 'stuck') survivors.push(child);
      }
      if (!survivors.length) return 'contradiction';
      const affected = new Set();
      let common = 0;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const v = survivors[0][i];
        if (v === UNKNOWN) continue;
        let same = true;
        for (let s = 1; s < survivors.length; s++) {
          if (survivors[s][i] !== v) { same = false; break; }
        }
        if (same) {
          grid[i] = v;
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
  const cap = 64;
  const cands = [];
  for (let line = 0; line < p.height + p.width; line++) {
    const vals = lineValues(p, grid, line);
    let unk = 0;
    for (const v of vals) if (v === UNKNOWN) unk++;
    if (!unk) continue;
    const count = lineCount(vals, lineClue(p, line), cap);
    if (count >= 2) cands.push({ line, count, unk });
  }
  if (!cands.length) return { line: -1, count: Infinity };
  cands.sort((a, b) => (a.count - b.count) || (b.unk - a.unk) || (a.line - b.line));
  const pick = cands[Math.min(cands.length - 1, Math.floor(rng() * Math.min(3, cands.length)))];
  return { line: pick.line, count: pick.count };
}

const startsCache = new Map();

function firstBlockStarts(values, clue) {
  const key = lineHash(values, clue);
  const hit = cacheLookup(startsCache, key, values);
  if (hit) return hit.value;
  const n = values.length;
  const back = lineBackward(values, clue);
  const auto = back.auto;
  const g = back.g;
  const S = auto.S;
  const m = clue.length;
  let result = null;
  let state = auto.start;
  let i = 0;
  while (i < n && values[i] !== UNKNOWN) {
    state = values[i] === FILLED ? auto.transF[state] : auto.transE[state];
    if (state < 0) break;
    i++;
  }
  if (state >= 0 && state < m) {
    const len = clue[state];
    let afterBlock = state;
    for (let k = 0; k < len; k++) afterBlock = auto.transF[afterBlock];
    const starts = [];
    for (let s = i; s + len <= n; s++) {
      let ok = true;
      for (let j = i; j < s; j++) if (values[j] === FILLED) { ok = false; break; }
      if (!ok) break;
      for (let j = s; j < s + len; j++) if (values[j] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      if (g[(s + len) * S + afterBlock]) starts.push(s);
    }
    result = { block: state, starts };
  }
  if (startsCache.size < 300000) startsCache.set(key, { vals: values.slice(), value: result });
  return result;
}

function applyBlockStart(p, grid, line, s, len) {
  const affected = new Set([line]);
  const isRow = line < p.height;
  const lineLen = isRow ? p.width : p.height;
  for (let i = 0; i < lineLen; i++) {
    let v = UNKNOWN;
    if (i < s) v = EMPTY;
    else if (i < s + len) v = FILLED;
    else if (i === s + len) v = EMPTY;
    if (v === UNKNOWN) continue;
    const r = isRow ? line : i;
    const c = isRow ? i : line - p.height;
    const idx = r * p.width + c;
    if (grid[idx] === UNKNOWN) {
      grid[idx] = v;
      affected.add(isRow ? p.height + c : r);
    }
  }
  return affected;
}

function probeLineCells(p, grid, line, budget) {
  const isRow = line < p.height;
  const lineLen = isRow ? p.width : p.height;
  for (let i = 0; i < lineLen; i++) {
    const r = isRow ? line : i;
    const c = isRow ? i : line - p.height;
    const idx = r * p.width + c;
    if (grid[idx] !== UNKNOWN) continue;
    const trials = [];
    for (const val of [FILLED, EMPTY]) {
      const trial = grid.slice();
      trial[idx] = val;
      const st = propagate(p, trial, [r, p.height + c], budget);
      if (st === 'solved') {
        grid.set(trial);
        return 'solved';
      }
      if (st === 'budget') return 'budget';
      trials.push({ st, trial });
    }
    const bad0 = trials[0].st === 'contradiction';
    const bad1 = trials[1].st === 'contradiction';
    if (bad0 && bad1) return 'contradiction';
    if (bad0 !== bad1) {
      grid[idx] = bad0 ? EMPTY : FILLED;
      const st = propagate(p, grid, [r, p.height + c], budget);
      if (st !== 'stuck') return st;
      return 'progress';
    }
    const affected = new Set();
    let common = 0;
    for (let j = 0; j < grid.length; j++) {
      if (grid[j] !== UNKNOWN) continue;
      const a = trials[0].trial[j];
      const b = trials[1].trial[j];
      if (a !== UNKNOWN && a === b) {
        grid[j] = a;
        common++;
        affected.add(Math.floor(j / p.width));
        affected.add(p.height + (j % p.width));
      }
    }
    if (common) {
      const st = propagate(p, grid, [...affected], budget);
      if (st !== 'stuck') return st;
      return 'progress';
    }
  }
  return 'stuck';
}

function shuffleNearBest(children, rng) {
  if (children.length < 2) return;
  const limit = children[0].unk + 8;
  let k = 0;
  while (k < children.length && children[k].unk <= limit) k++;
  for (let i = k - 1; i > 0; i--) {
    const j = Math.floor(rng() * (i + 1));
    const tmp = children[i];
    children[i] = children[j];
    children[j] = tmp;
  }
}

function dfs(p, grid, budget, depth, rng) {
  if (budget.nodes-- <= 0 || depth > 400) return null;
  if (depth < 8) {
    const bst = blockProbe(p, grid, budget);
    if (bst === 'solved') return grid;
    if (bst !== 'stuck') return null;
  }
  if (depth < 4) {
    const pst = probe(p, grid, budget);
    if (pst === 'solved') return grid;
    if (pst !== 'stuck') return null;
  }
  let bestLine = -1;
  let bestCount = Infinity;
  let bestVals = null;
  const lineCap = 100000;
  const cands = [];
  for (let line = 0; line < p.height + p.width; line++) {
    const vals = lineValues(p, grid, line);
    let unk = 0;
    for (const v of vals) if (v === UNKNOWN) unk++;
    if (!unk) continue;
    const next = firstBlockStarts(vals, lineClue(p, line));
    cands.push({ line, count: Infinity, next });
  }
  if (!cands.length) return null;
  const startsLen = (cand) => (cand.next ? cand.next.starts.length : Infinity);
  let minStarts = Infinity;
  for (const cand of cands) minStarts = Math.min(minStarts, startsLen(cand));
  for (const cand of cands) {
    if (startsLen(cand) <= minStarts + 1) cand.count = lineCount(lineValues(p, grid, cand.line), lineClue(p, cand.line), lineCap);
  }
  cands.sort((a, b) => (startsLen(a) - startsLen(b)) || (a.count - b.count));
  const pick = cands[Math.min(cands.length - 1, Math.floor(rng() * Math.min(2, cands.length)))];
  bestLine = pick.line;
  bestCount = pick.count;
  bestVals = lineValues(p, grid, bestLine).slice();
  const clue = lineClue(p, bestLine);
  if (startsLen(pick) <= 16 && (depth < 24 || p.width * p.height < 2100)) {
    const pst = probeLineCells(p, grid, bestLine, budget);
    if (pst === 'solved') return grid;
    if (pst === 'progress') return dfs(p, grid, budget, depth, rng);
    if (pst !== 'stuck') return null;
  }
  if (pick.next && pick.next.starts.length >= 1 && pick.next.starts.length <= 48 && clue.length) {
    const children = [];
    for (const s of pick.next.starts) {
      const child = grid.slice();
      const affected = applyBlockStart(p, child, bestLine, s, clue[pick.next.block]);
      const st = propagate(p, child, [...affected], budget);
      if (st === 'solved') return child;
      if (st === 'stuck') {
        let unk = 0;
        for (let i = 0; i < child.length; i++) if (child[i] === UNKNOWN) unk++;
        children.push({ child, unk });
      }
      if (budget.nodes <= 0 || budget.lines <= 0) return null;
    }
    children.sort((a, b) => a.unk - b.unk);
    shuffleNearBest(children, rng);
    for (const { child } of children) {
      const got = dfs(p, child, budget, depth + 1, rng);
      if (got) return got;
      if (budget.nodes <= 0 || budget.lines <= 0) return null;
    }
    return null;
  }
  if (bestCount <= 512) {
    const completions = lineCompletions(bestVals, clue, bestCount);
    const children = [];
    for (const comp of completions) {
      const child = grid.slice();
      const affected = applyLine(p, child, bestLine, comp);
      const st = propagate(p, child, [...affected], budget);
      if (st === 'solved') return child;
      if (st === 'stuck') {
        let unk = 0;
        for (let i = 0; i < child.length; i++) if (child[i] === UNKNOWN) unk++;
        children.push({ child, unk });
      }
      if (budget.nodes <= 0 || budget.lines <= 0) return null;
    }
    children.sort((a, b) => a.unk - b.unk);
    shuffleNearBest(children, rng);
    for (const { child } of children) {
      const got = dfs(p, child, budget, depth + 1, rng);
      if (got) return got;
      if (budget.nodes <= 0 || budget.lines <= 0) return null;
    }
    return null;
  }
  let bestIdx = -1;
  let bestScore = Infinity;
  let bestOrder = [FILLED, EMPTY];
  const isRow = bestLine < p.height;
  const lineLen = bestVals.length;
  for (let i = 0; i < lineLen; i++) {
    if (bestVals[i] !== UNKNOWN) continue;
    const r = isRow ? bestLine : i;
    const c = isRow ? i : bestLine - p.height;
    const idx = r * p.width + c;
    const withF = bestVals.slice();
    withF[i] = FILLED;
    const withE = bestVals.slice();
    withE[i] = EMPTY;
    const cF = lineCount(withF, clue, 4096);
    const cE = lineCount(withE, clue, 4096);
    const crossVals = lineValues(p, grid, isRow ? p.height + c : r);
    const crossClue = isRow ? p.cols[c] : p.rows[r];
    const crossIdx = isRow ? r : c;
    const crossF = crossVals.slice();
    crossF[crossIdx] = FILLED;
    const crossE = crossVals.slice();
    crossE[crossIdx] = EMPTY;
    const xF = lineCount(crossF, crossClue, 4096);
    const xE = lineCount(crossE, crossClue, 4096);
    const score = Math.max(cF * xF, cE * xE);
    if (score < bestScore) {
      bestScore = score;
      bestIdx = idx;
      bestOrder = cF * xF >= cE * xE ? [FILLED, EMPTY] : [EMPTY, FILLED];
    }
  }
  if (bestIdx < 0) return null;
  const r = Math.floor(bestIdx / p.width);
  const c = bestIdx % p.width;
  for (const val of bestOrder) {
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

function solvePuzzle(p, globalBudget, onBest) {
  const area = p.width * p.height;
  const lines = area < 700 ? 250000 : (area < 2100 ? 400000 : 15000);
  const nodes = area < 700 ? 60000 : (area < 2100 ? 150000 : 2000);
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
  if (onBest) onBest(grid);
  if (st === 'solved') return grid;
  for (let round = 0; round < 6 && st === 'stuck'; round++) {
    let unkBefore = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unkBefore++;
    st = probe(p, grid, budget, false);
    if (st === 'solved') return grid;
    if (st !== 'stuck') break;
    st = lineProbe(p, grid, budget);
    if (st === 'solved') return grid;
    if (st !== 'stuck') break;
    st = blockProbe(p, grid, budget);
    if (onBest) onBest(grid);
    if (st === 'solved') return grid;
    let unkAfter = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unkAfter++;
    if (unkAfter >= unkBefore) break;
  }
  if (st === 'stuck') {
    let sliceNodes = 2000;
    let usedNodes = 0;
    while (usedNodes < nodes && budget.lines > 0) {
      const slice = { lines: budget.lines, nodes: Math.min(sliceNodes, nodes - usedNodes) };
      const got = dfs(p, grid.slice(), slice, 0, rng);
      budget.lines = slice.lines;
      usedNodes += sliceNodes;
      sliceNodes *= 2;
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

const globalBudget = { lines: 3000000 };
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const outDir = join(O, id);
  mkdirSync(outDir, { recursive: true, mode: 0o755 });
  const outFile = join(outDir, 'solution.txt');
  const writeBest = (g) => {
    writeFileSync(outFile, gridText(puzzle, g));
    chmodSync(outFile, 0o644);
  };
  writeBest(new Int8Array(puzzle.width * puzzle.height));
  const grid = solvePuzzle(puzzle, globalBudget, writeBest);
  writeBest(grid);
}
