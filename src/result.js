// L006-result: The result set: rows of expressions and bindings, values as JSON, the canonical text, rows sorted.

import { RegoNumber } from './core/number.js';
import { RegoObject, RegoSet, compareStrings } from './core/value.js';

function keyStringOf(key) {
  return typeof key === 'string' ? key : jsonOf(key);
}

function objectText(value) {
  const parts = value
    .entries()
    .map(([k, v]) => ({ ks: keyStringOf(k), text: jsonOf(v) }))
    .sort((a, b) => compareStrings(a.ks, b.ks))
    .map((e) => `${JSON.stringify(e.ks)}:${e.text}`);
  return `{${parts.join(',')}}`;
}

// jsonOf(value): the canonical JSON text of the Rego value `value`.
export function jsonOf(value) {
  if (value === null) return 'null';
  if (value === true) return 'true';
  if (value === false) return 'false';
  if (value instanceof RegoNumber) return value.text;
  if (typeof value === 'string') return JSON.stringify(value);
  if (Array.isArray(value)) return `[${value.map(jsonOf).join(',')}]`;
  if (value instanceof RegoSet) return `[${value.values().map(jsonOf).join(',')}]`;
  if (value instanceof RegoObject) return objectText(value);
  return JSON.stringify(value);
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
