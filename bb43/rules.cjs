// Four-letter program for a short two-row BM4 [1] step. A key is
// (state, character). Undefined entries cannot occur in the stated invariant.
function reductionRules() {
  const edges = new Map();
  function add(q, chars, direction, dest = q, writes = chars) {
    for (let i = 0; i < chars.length; i++) {
      const key = q + ':' + chars[i];
      if (edges.has(key)) throw Error('repeated transition ' + key);
      edges.set(key, [writes[i], direction, dest]);
    }
  }
  const left = (q, chars, dest, writes) => add(q, chars, -1, dest, writes);
  const right = (q, chars, dest, writes) => add(q, chars, 1, dest, writes);

  // Mark rank debt, ignore closed branches, and find the next real ancestor.
  left('tip', 'C', 'tip', 'Z');
  left('tip', 'O', 'plant', 'X');
  right('tip', 'Z', 'H');
  left('plant', 'C', 'plant', 'X');
  left('plant', 'O', 'search');
  left('search', 'C', 'search', 'X');
  right('search', 'O', 'poll', 'Z');
  right('search', 'Z', 'finish');
  right('poll', 'OC');
  right('poll', 'X', 'look');
  left('poll', 'Z', 'zero_back', 'X');
  left('look', 'OCX', 'restore');
  left('look', 'Z', 'positive_left', 'O');
  left('restore', 'X', 'back_odd', 'C');
  for (const [q, other, dest] of [
    ['back_even', 'back_odd', 'plant'], ['back_odd', 'back_even', 'skip_field'],
  ]) {
    left(q, 'C');
    left(q, 'O', other);
    left(q, 'Z', dest, 'O');
  }
  left('skip_field', 'C');
  left('skip_field', 'O', 'search');
  left('erase_u', 'C', 'erase_u', 'Z');
  left('erase_u', 'O', 'search', 'C');

  // Set up the positive or horizontal seam, then copy the selected substring.
  left('positive_left', 'C');
  left('positive_left', 'X', 'positive_left', 'C');
  left('positive_left', 'O', 'copy_back', 'X');
  left('zero_back', 'OC');
  left('zero_back', 'Z', 'zero_rank', 'O');
  left('zero_back', 'X', 'copy_back');
  left('zero_rank', 'C');
  right('zero_rank', 'O', 'copy_cursor');
  left('copy_back', 'OC');
  right('copy_back', 'ZX', 'copy_cursor', 'OC');
  right('copy_cursor', 'C', 'carryC', 'X');
  right('copy_cursor', 'O', 'carryO', 'Z');
  right('copy_cursor', 'X', 'finish', 'O');
  right('carryC', 'OCX');
  right('carryO', 'OCX');
  left('carryC', 'Z', 'finish_left', 'C');
  left('carryO', 'Z', 'zero_back', 'O');
  left('finish_left', 'OC');
  left('finish_left', 'X', 'copy_back');
  right('finish', 'OC');
  left('finish', 'X', 'erase_u', 'Z');
  left('finish', 'Z', 'tip');
  return Object.fromEntries(edges);
}
module.exports = { reductionRules };
