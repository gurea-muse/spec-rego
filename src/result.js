// L006-result: The result set: rows of expressions and bindings, values as JSON, the canonical text, rows sorted.

import { RegoNumber } from './core/number.js';
import { RegoObject, RegoSet, compareStrings } from './core/value.js';

function keyStringOf(key) {
  return typeof key === 'string' ? key : jsonOf(key);
}

// The stack machine's composite steps: an array's or a set's elements, and an object's entries
// sorted by their key strings (objectText's order), pushed so they pop in written order.
function pushSequence(stack, items) {
  stack.push(']');
  for (let i = items.length - 1; i >= 0; i--) {
    stack.push({ v: items[i] });
    if (i > 0) stack.push(',');
  }
  stack.push('[');
}

function pushObject(stack, value) {
  const entries = value
    .entries()
    .map(([k, v]) => ({ ks: keyStringOf(k), v }))
    .sort((a, b) => compareStrings(a.ks, b.ks));
  stack.push('}');
  for (let i = entries.length - 1; i >= 0; i--) {
    stack.push({ v: entries[i].v });
    stack.push(`${JSON.stringify(entries[i].ks)}:`);
    if (i > 0) stack.push(',');
  }
  stack.push('{');
}

// jsonOf(value): the canonical JSON text of the Rego value `value`. Built with an explicit stack
// (strings on it are text to emit, {v} a value still to write) rather than by recursion, so a value
// nested thousands of levels deep does not run out of call stack.
export function jsonOf(value) {
  const parts = [];
  const stack = [{ v: value }];
  while (stack.length > 0) {
    const item = stack.pop();
    if (typeof item === 'string') {
      parts.push(item);
      continue;
    }
    const v = item.v;
    if (v === null) parts.push('null');
    else if (v === true) parts.push('true');
    else if (v === false) parts.push('false');
    else if (v instanceof RegoNumber) parts.push(v.text);
    else if (typeof v === 'string') parts.push(JSON.stringify(v));
    else if (Array.isArray(v)) pushSequence(stack, v);
    else if (v instanceof RegoSet) pushSequence(stack, v.values());
    else if (v instanceof RegoObject) pushObject(stack, v);
    else parts.push(JSON.stringify(v));
  }
  return parts.join('');
}

function bindingsText(bindings) {
  const names = [...bindings.keys()].sort(compareStrings);
  const parts = names.map((name) => `${JSON.stringify(name)}:${jsonOf(bindings.get(name))}`);
  return `"bindings":{${parts.join(',')}}`;
}

function rowText(row) {
  const parts = [];
  if (row.bindings !== undefined && row.bindings !== null && row.bindings.size > 0) {
    parts.push(bindingsText(row.bindings));
  }
  const exprs = row.expressions.map(
    (e) => `{"text":${JSON.stringify(e.text)},"value":${jsonOf(e.value)}}`,
  );
  parts.push(`"expressions":[${exprs.join(',')}]`);
  return `{${parts.join(',')}}`;
}

// resultSet(rows): the canonical JSON text of the result set of `rows`, each {expressions: [{text, value}],
// bindings}.
export function resultSet(rows) {
  if (rows.length === 0) return '[]';
  const texts = rows.map(rowText).sort(compareStrings);
  return `[${texts.join(',')}]`;
}
