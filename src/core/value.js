// Rego values (DESIGN.md "Values"): null, booleans, RegoNumber, strings, arrays, RegoObject and RegoSet, all immutable.
// An object's keys and a set's elements may be any value; two are the same key or element when their values are equal
// (keyOf). compare() is OPA's total order of values (ast.Compare): by type first (null, boolean, number, string,
// array, object, set), then within the type. Objects and sets iterate in that order, as OPA's do, so every
// enumeration in this program (a ref's keys, a comprehension's outputs, a set printed or turned into an array)
// follows it.

import { InternalError } from './errors.js';
import { RegoNumber, compareNumbers, numberKey } from './number.js';

const TYPE_ORDER = { null: 0, boolean: 1, number: 2, string: 3, array: 4, object: 5, set: 6 };

const keys = new WeakMap();

/** A Rego set: elements by value, iterated in compare() order. Construct with setOf(). */
export class RegoSet {
  #items;
  #sorted = null;

  constructor(items) {
    this.#items = items;
    Object.freeze(this);
  }

  get size() {
    return this.#items.size;
  }

  has(value) {
    return this.#items.has(keyOf(value));
  }

  /** The elements in compare() order. */
  values() {
    if (this.#sorted === null) this.#sorted = Object.freeze([...this.#items.values()].sort(compare));
    return this.#sorted;
  }

  [Symbol.iterator]() {
    return this.values()[Symbol.iterator]();
  }
}

/** A Rego object: [key, value] entries by key value, iterated in compare() order of keys. Construct with objectOf(). */
export class RegoObject {
  #entries;
  #sorted = null;

  constructor(entries) {
    this.#entries = entries;
    Object.freeze(this);
  }

  get size() {
    return this.#entries.size;
  }

  has(key) {
    return this.#entries.has(keyOf(key));
  }

  /** The value under `key`, or undefined. */
  get(key) {
    return this.#entries.get(keyOf(key))?.[1];
  }

  /** The [key, value] entries in compare() order of keys. */
  entries() {
    if (this.#sorted === null) {
      this.#sorted = Object.freeze([...this.#entries.values()].sort((a, b) => compare(a[0], b[0])));
    }
    return this.#sorted;
  }

  /** The keys in compare() order. */
  keys() {
    return this.entries().map((e) => e[0]);
  }

  [Symbol.iterator]() {
    return this.entries()[Symbol.iterator]();
  }
}

/** The set of `values` (an iterable); equal values are one element. */
export function setOf(values = []) {
  const items = new Map();
  for (const v of values) {
    const k = keyOf(v);
    if (!items.has(k)) items.set(k, v);
  }
  return new RegoSet(items);
}

/** The object of `pairs` ([key, value] each); of two equal keys the later pair's value stands. */
export function objectOf(pairs = []) {
  const entries = new Map();
  for (const [k, v] of pairs) entries.set(keyOf(k), Object.freeze([k, v]));
  return new RegoObject(entries);
}

/** The frozen array of `items`. */
export function arrayOf(items = []) {
  return Object.freeze([...items]);
}

export const EMPTY_OBJECT = objectOf();
export const EMPTY_SET = setOf();

/** OPA's name of the type of `v` (ast.ValueName): null, boolean, number, string, array, object or set. */
export function typeName(v) {
  if (v === null) return 'null';
  if (v === true || v === false) return 'boolean';
  if (typeof v === 'string') return 'string';
  if (v instanceof RegoNumber) return 'number';
  if (Array.isArray(v)) return 'array';
  if (v instanceof RegoObject) return 'object';
  if (v instanceof RegoSet) return 'set';
  throw new InternalError(`not a Rego value: ${String(v)}`);
}

export const isNumber = (v) => v instanceof RegoNumber;
export const isString = (v) => typeof v === 'string';
export const isBoolean = (v) => v === true || v === false;
export const isArray = (v) => Array.isArray(v);
export const isObject = (v) => v instanceof RegoObject;
export const isSet = (v) => v instanceof RegoSet;

/** Whether `v` is a scalar: null, a boolean, a number or a string. */
export function isScalar(v) {
  return v === null || isBoolean(v) || isNumber(v) || isString(v);
}

/** Whether an expression whose value is `v` holds: every defined value but `false`. */
export function holds(v) {
  return v !== false;
}

// The key of one finished level of compositeKey: the top `item.n` texts of `out` joined into the
// level's own text (an array's, an object's over its sorted entries, a set's over its elements),
// cached for the value it came from and pushed back.
function joinKey(item, out) {
  const n = item.n;
  const parts = out.splice(out.length - n, n);
  let text;
  if (item.join === 'a') text = `a[${parts.join(',')}]`;
  else if (item.join === 'S') text = `S{${parts.join(',')}}`;
  else {
    const pairs = [];
    for (let i = 0; i < n; i += 2) pairs.push(`${parts[i]}:${parts[i + 1]}`);
    text = `o{${pairs.join(',')}}`;
  }
  if (item.cache !== undefined) keys.set(item.cache, text);
  out.push(text);
}

// The key of a composite value, built bottom-up with an explicit stack rather than by recursion, so a
// value nested thousands of levels deep does not run out of call stack. The pieces are the recursive
// reader's: an array `a[k1,k2,…]`, an object `o{k1:v1,…}` over its sorted entries, a set `S{e1,…}` over
// its sorted elements, a child's key by keyOf (cached, as the recursion cached it).
function compositeKey(root) {
  const out = [];
  const stack = [{ v: root }];
  while (stack.length > 0) {
    const item = stack.pop();
    if (item.join !== undefined) {
      joinKey(item, out);
      continue;
    }
    const v = item.v;
    if (Array.isArray(v) || v instanceof RegoObject || v instanceof RegoSet) {
      const cached = keys.get(v);
      if (cached !== undefined) {
        out.push(cached);
        continue;
      }
    }
    if (Array.isArray(v)) {
      stack.push({ join: 'a', n: v.length, cache: v });
      for (let i = v.length - 1; i >= 0; i--) stack.push({ v: v[i] });
    } else if (v instanceof RegoObject) {
      const entries = v.entries();
      stack.push({ join: 'o', n: entries.length * 2, cache: v });
      for (let i = entries.length - 1; i >= 0; i--) {
        stack.push({ v: entries[i][1] });
        stack.push({ v: entries[i][0] });
      }
    } else if (v instanceof RegoSet) {
      const values = v.values();
      stack.push({ join: 'S', n: values.length, cache: v });
      for (let i = values.length - 1; i >= 0; i--) stack.push({ v: values[i] });
    } else if (v === null) out.push('z');
    else if (v === true) out.push('t');
    else if (v === false) out.push('f');
    else if (typeof v === 'string') out.push(`s${JSON.stringify(v)}`);
    else if (v instanceof RegoNumber) out.push(`n${numberKey(v)}`);
    else throw new InternalError(`not a Rego value: ${String(v)}`);
  }
  return out[0];
}

/** The canonical key of `v`'s value: two values share it exactly when compare() says they are equal. */
export function keyOf(v) {
  if (v === null) return 'z';
  if (v === true) return 't';
  if (v === false) return 'f';
  if (typeof v === 'string') return `s${JSON.stringify(v)}`;
  if (v instanceof RegoNumber) return `n${numberKey(v)}`;
  const cached = keys.get(v);
  if (cached !== undefined) return cached;
  const k = compositeKey(v);
  keys.set(v, k);
  return k;
}

// A UTF-16 code unit mapped so that comparing mapped units orders strings by code point, as Go compares UTF-8 bytes.
function unitRank(c) {
  if (c >= 0xd800 && c <= 0xdfff) return c + 0x2000;
  if (c >= 0xe000) return c - 0x800;
  return c;
}

/** Strings in code point order (Go's string order). */
export function compareStrings(a, b) {
  const len = Math.min(a.length, b.length);
  for (let i = 0; i < len; i++) {
    const x = a.charCodeAt(i);
    const y = b.charCodeAt(i);
    if (x !== y) return unitRank(x) < unitRank(y) ? -1 : 1;
  }
  return Math.sign(a.length - b.length);
}

// -1, 0 or 1 for two values of one scalar type (the caller has already told them apart from a
// composite type, and apart from each other: a boolean pair here is one true and one false); null
// when the type is composite and the caller must walk the pair.
function compareScalar(tx, x, y) {
  if (tx === 'null') return 0;
  if (tx === 'boolean') return x ? 1 : -1;
  if (tx === 'number') return compareNumbers(x, y);
  if (tx === 'string') return compareStrings(x, y);
  return null;
}

// The comparison of two sequences (arrays, or a set's sorted elements, or an object's sorted entries
// read as key-then-value): element by element, then by length. It runs on an explicit stack of pairs
// still to compare, in the order the recursion compared them, so a value nested thousands of levels
// deep does not run out of call stack; a {len} marker under a level's pairs applies that level's
// length decision once every pair above it compared equal.
export function compare(a, b) {
  const stack = [[a, b]];
  while (stack.length > 0) {
    const item = stack.pop();
    if (!Array.isArray(item)) {
      if (item.len[0] !== item.len[1]) return item.len[0] < item.len[1] ? -1 : 1;
      continue;
    }
    const [x, y] = item;
    if (x === y) continue;
    const tx = typeName(x);
    const ty = typeName(y);
    if (tx !== ty) return TYPE_ORDER[tx] < TYPE_ORDER[ty] ? -1 : 1;
    const scalar = compareScalar(tx, x, y);
    if (scalar !== null) {
      if (scalar !== 0) return scalar;
      continue;
    }
    const xs = tx === 'object' ? x.entries() : tx === 'array' ? x : x.values();
    const ys = tx === 'object' ? y.entries() : tx === 'array' ? y : y.values();
    stack.push({ len: [xs.length, ys.length] });
    const n = Math.min(xs.length, ys.length);
    for (let i = n - 1; i >= 0; i--) {
      if (tx === 'object') {
        stack.push([xs[i][1], ys[i][1]]);
        stack.push([xs[i][0], ys[i][0]]);
      } else {
        stack.push([xs[i], ys[i]]);
      }
    }
  }
  return 0;
}

/** Whether `a` and `b` are the same value. */
export function equal(a, b) {
  return a === b || keyOf(a) === keyOf(b);
}
