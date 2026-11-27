// Fast exact line diff: returns the makefun-diff/1 patch of { old, new }.
// Same edit script as the reference rule (common prefix, then common suffix,
// then Myers greedy search preferring deletions on ties), computed with
// integer line ids and stored furthest-reaching arrays instead of path
// objects, so the search allocates almost nothing per step.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

// Line start offsets: starts[i]..starts[i+1] is line i, newline included
// when present. starts has n+1 entries, the last being text.length.
function splitLines(text) {
  const starts = [];
  const len = text.length;
  let begin = 0;
  let idx = text.indexOf('\n', 0);
  while (idx !== -1) {
    starts.push(begin);
    begin = idx + 1;
    idx = text.indexOf('\n', begin);
  }
  if (begin < len) starts.push(begin);
  starts.push(len);
  return starts;
}

function hashLine(text, s, e) {
  let h = (2166136261 ^ (e - s)) >>> 0;
  for (let i = s; i < e; i++) {
    h = Math.imul(h ^ text.charCodeAt(i), 16777619);
  }
  return h >>> 0;
}

// Exact integer id per line, shared across both texts.
function lineIds(oldText, oldStarts, newText, newStarts) {
  const oldN = oldStarts.length - 1;
  const newN = newStarts.length - 1;
  const oldIds = new Int32Array(oldN);
  const newIds = new Int32Array(newN);
  const buckets = new Map();
  let nextId = 0;
  const assign = (text, starts, ids, which) => {
    for (let i = 0; i < ids.length; i++) {
      const s = starts[i];
      const e = starts[i + 1];
      const h = hashLine(text, s, e);
      let bucket = buckets.get(h);
      let id = -1;
      if (bucket !== undefined) {
        for (let j = 0; j < bucket.length; j++) {
          const rep = bucket[j];
          const repText = rep.which === 0 ? oldText : newText;
          const repStarts = rep.which === 0 ? oldStarts : newStarts;
          const rs = repStarts[rep.idx];
          const re = repStarts[rep.idx + 1];
          if (re - rs === e - s && repText.slice(rs, re) === text.slice(s, e)) {
            id = rep.id;
            break;
          }
        }
      } else {
        bucket = [];
        buckets.set(h, bucket);
      }
      if (id === -1) {
        id = nextId++;
        bucket.push({ id, which, idx: i });
      }
      ids[i] = id;
    }
  };
  assign(oldText, oldStarts, oldIds, 0);
  assign(newText, newStarts, newIds, 1);
  return { oldIds, newIds };
}

// Myers search on id windows a[a0..a0+N), b[b0..b0+M). Returns the edit
// script as parallel arrays of kinds and counts in forward order.
function editScript(a, a0, N, b, b0, M) {
  const vs = [];
  let x = 0;
  while (x < N && x < M && a[a0 + x] === b[b0 + x]) x++;
  vs.push(Int32Array.of(x));
  let D = 0;
  if (!(x === N && x === M)) {
    let found = false;
    for (let d = 1; d <= N + M && !found; d++) {
      const prev = vs[d - 1];
      const v = new Int32Array(2 * d + 1);
      for (let k = -d; k <= d; k += 2) {
        let delX = -2;
        let insX = -2;
        if (k > -d) {
          const px = prev[k + d - 2];
          if (px !== -1 && px < N) delX = px + 1;
        }
        if (k < d) {
          const px = prev[k + d];
          if (px !== -1 && px - (k + 1) < M) insX = px;
        }
        if (delX === -2 && insX === -2) {
          v[k + d] = -1;
          continue;
        }
        let cx = delX >= insX ? delX : insX;
        let cy = cx - k;
        while (cx < N && cy < M && a[a0 + cx] === b[b0 + cy]) {
          cx++;
          cy++;
        }
        v[k + d] = cx;
        if (cx === N && cy === M) {
          D = d;
          found = true;
          break;
        }
      }
      vs.push(v);
    }
    if (!found) throw new Error('diff: search ended without reaching both ends');
  }
  // Backtrack from (N, M), replaying the same tie-break at each level.
  const revKinds = [];
  const revCounts = [];
  let cx = N;
  let cy = M;
  for (let d = D; d >= 1; d--) {
    const k = cx - cy;
    const prev = vs[d - 1];
    let delX = -2;
    let insX = -2;
    if (k > -d) {
      const px = prev[k + d - 2];
      if (px !== -1 && px < N) delX = px + 1;
    }
    if (k < d) {
      const px = prev[k + d];
      if (px !== -1 && px - (k + 1) < M) insX = px;
    }
    let prevX;
    let midX;
    let kind;
    if (delX >= insX) {
      prevX = prev[k + d - 2];
      midX = prevX + 1;
      kind = DELETE;
    } else {
      prevX = prev[k + d];
      midX = prevX;
      kind = INSERT;
    }
    const snake = cx - midX;
    if (snake > 0) {
      revKinds.push(KEEP);
      revCounts.push(snake);
    }
    revKinds.push(kind);
    revCounts.push(1);
    cx = prevX;
    cy = prevX - (kind === DELETE ? k - 1 : k + 1);
  }
  if (cx > 0) {
    revKinds.push(KEEP);
    revCounts.push(cx);
  }
  revKinds.reverse();
  revCounts.reverse();
  return { kinds: revKinds, counts: revCounts };
}

export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const oldText = input.old;
  const newText = input.new;
  const oldStarts = splitLines(oldText);
  const newStarts = splitLines(newText);
  const n = oldStarts.length - 1;
  const m = newStarts.length - 1;
  const { oldIds, newIds } = lineIds(oldText, oldStarts, newText, newStarts);

  let prefix = 0;
  while (prefix < n && prefix < m && oldIds[prefix] === newIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && oldIds[n - 1 - suffix] === newIds[m - 1 - suffix]) suffix++;

  const mid = editScript(oldIds, prefix, n - prefix - suffix, newIds, prefix, m - prefix - suffix);

  // Change runs between kept lines, in old/new line coordinates.
  const changes = [];
  let o = prefix;
  let p = prefix;
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < mid.kinds.length; i++) {
    const kind = mid.kinds[i];
    const count = mid.counts[i];
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    let c = changes.length > 0 ? changes[changes.length - 1] : undefined;
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DELETE) {
      c.dels += count;
      o += count;
      deleted += count;
    } else {
      c.ins += count;
      p += count;
      inserted += count;
    }
  }

  const CONTEXT = 3;
  const hunks = [];
  for (const c of changes) {
    const h = hunks.length > 0 ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const parts = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  const emit = (op, text, starts, i) => {
    const s = starts[i];
    const e = starts[i + 1];
    if (e > s && text.charCodeAt(e - 1) === 10) {
      parts.push(op, text.slice(s, e));
    } else {
      parts.push(op, text.slice(s, e), '\n%\n');
    }
  };
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    parts.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) emit('=', oldText, oldStarts, at);
      for (let i = 0; i < c.dels; i++) emit('-', oldText, oldStarts, c.o + i);
      for (let i = 0; i < c.ins; i++) emit('+', newText, newStarts, c.p + i);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) emit('=', oldText, oldStarts, at);
  }
  return parts.join('');
}
