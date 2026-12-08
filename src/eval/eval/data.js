// L005-eval, data: walking values (ast.Value Get) and walking the `data` document (the rule tree over the base
// document). Imported by ref.js; imports only core and the compiler's modules stage.

import { evaluate } from '../../core/eval.js';
import { InternalError } from '../../core/errors.js';
import { isInteger, num, toBigInt } from '../../core/number.js';
import { hookOf, ruleOf } from '../../core/registry.js';
import { RegoObject, RegoSet, isNumber, keyOf, objectOf } from '../../core/value.js';

/** The value at `key` in `container`, as OPA's ast.Value Get reads it, or undefined. */
export function getValue(container, key) {
  if (Array.isArray(container)) {
    if (!isNumber(key) || /[eE]/.test(key.text) || !isInteger(key)) return undefined;
    const idx = toBigInt(key);
    if (idx === null || idx < 0n || idx >= BigInt(container.length)) return undefined;
    return container[Number(idx)];
  }
  if (container instanceof RegoObject) return container.get(key);
  if (container instanceof RegoSet) return container.has(key) ? key : undefined;
  return undefined;
}

/** The keys a ref's unbound variable enumerates over `value`, in iteration order. */
export function keysOf(value) {
  if (Array.isArray(value)) return value.map((_item, i) => num(String(i)));
  if (value instanceof RegoObject) return value.keys();
  if (value instanceof RegoSet) return value.values();
  return [];
}

/** The [value, env] pairs of walking `value` through the term segments from `pos` on. */
export function* walkValue(value, segments, pos, env) {
  if (pos >= segments.length) {
    yield [value, env];
    return;
  }
  const seg = segments[pos];
  if (seg.kind === 'Var' && env.lookup(seg.name) === undefined) {
    for (const key of keysOf(value)) {
      const next = getValue(value, key);
      if (next !== undefined) yield* walkValue(next, segments, pos + 1, env.bind(seg.name, key));
    }
    return;
  }
  for (const [key, e] of evaluate(seg, env)) {
    const next = getValue(value, key);
    if (next !== undefined) yield* walkValue(next, segments, pos + 1, e);
  }
}

/** The value at `key` in the base document `base`, as OPA's store reads a path, or undefined. */
export function storeGet(base, key) {
  if (base === undefined) return undefined;
  if (Array.isArray(base)) {
    const idx = storeIndex(key);
    if (idx === null || idx < 0n || idx >= BigInt(base.length)) return undefined;
    return base[Number(idx)];
  }
  if (base instanceof RegoObject) {
    if (typeof key === 'string') return base.get(key);
    if (isNumber(key)) return base.get(key.text);
  }
  return undefined;
}

// A store index is the key's text read as a plain decimal: an optional sign, digits, and an optional
// fraction that must be all zeros (`1`, `01`, `+1`, `1.0`, `1.` index; `1e2`, `1.5`, ` 1` do not).
// A number key acts by its exact text, a string key as written.
function storeIndex(key) {
  let text;
  if (typeof key === 'string') text = key;
  else if (isNumber(key)) text = key.text;
  else return null;
  const m = /^([+-]?)([0-9]+)(?:\.([0-9]*))?$/.exec(text);
  if (m === null) return null;
  if (m[3] !== undefined && !/^0*$/.test(m[3])) return null;
  const n = BigInt(m[2]);
  return m[1] === '-' ? -n : n;
}

function childNodeOf(node, key) {
  if (node === null) return null;
  const child = node.children.get(isNumber(key) ? key.text : keyOf(key));
  return child === undefined ? null : child;
}

function baseKeys(base) {
  if (Array.isArray(base)) return base.map((_item, i) => num(String(i)));
  if (base instanceof RegoObject) return base.keys();
  return [];
}

function ruleEntryOf(ruleSet) {
  const entry = ruleOf(ruleSet.kind);
  if (entry === undefined) throw new InternalError(`no rule evaluator for ${ruleSet.kind}`);
  return entry;
}

/** The whole value of `ruleSet` under `ctx`, or undefined. */
function ruleValueOf(ruleSet, ctx) {
  const entry = ruleEntryOf(ruleSet);
  if (typeof entry === 'function') return entry(ruleSet, ctx);
  if (typeof entry.value === 'function') return entry.value(ruleSet, ctx);
  throw new InternalError(`rule kind ${ruleSet.kind} has no value evaluator`);
}

// For an object rule set and a Scalar next segment: the entry's lookup value, or undefined when it has none
// or leaves the key undefined (the caller then falls through to the children and the base document).
function objectLookup(ruleSet, seg, ctx) {
  if (ruleSet.kind !== 'object' || seg.kind !== 'Scalar') return undefined;
  const entry = ruleOf(ruleSet.kind);
  if (entry === undefined || typeof entry === 'function' || typeof entry.lookup !== 'function') return undefined;
  return entry.lookup(ruleSet, seg.value, ctx);
}

function subtreeHasRules(node) {
  if (node.rules !== null) return true;
  for (const child of node.children.values()) if (subtreeHasRules(child)) return true;
  return false;
}

// The extent of a rule-free subtree, built in place: the base value at this path (when an object) overlaid
// with each child's document value, the child's value winning.
function docValue(node, base) {
  if (node.children.size === 0) return base !== undefined ? base : objectOf();
  const pairs = [];
  if (base instanceof RegoObject) pairs.push(...base.entries());
  for (const child of node.children.values()) {
    pairs.push([child.key, docValue(child, storeGet(base, child.key))]);
  }
  return objectOf(pairs);
}

function extentOf(node, base, ctx) {
  if (subtreeHasRules(node)) {
    const hook = hookOf('extent');
    if (hook === undefined) throw new InternalError('no extent hook');
    return hook(node, ctx);
  }
  return docValue(node, base);
}

// Whether the rule set at `node` answers the walk: yields the pairs and returns true, except for an object
// rule set whose lookup leaves a Scalar segment's key undefined, which returns false (fall through).
function* walkRuleSet(node, base, segments, pos, env) {
  const ruleSet = node.rules;
  if (pos < segments.length) {
    const looked = objectLookup(ruleSet, segments[pos], env.ctx);
    if (looked !== undefined) {
      yield* walkValue(looked, segments, pos + 1, env);
      return true;
    }
    if (ruleSet.kind === 'object' && segments[pos].kind === 'Scalar') {
      const entry = ruleOf(ruleSet.kind);
      if (entry !== undefined && typeof entry !== 'function' && typeof entry.lookup === 'function') return false;
    }
  }
  const value = ruleValueOf(ruleSet, env.ctx);
  if (value !== undefined) yield* walkValue(value, segments, pos, env);
  return true;
}

function* descend(node, base, segments, pos, key, env) {
  const child = childNodeOf(node, key);
  const baseChild = storeGet(base, key);
  if (child === null && baseChild === undefined) return;
  yield* walkData(child, baseChild, segments, pos + 1, env);
}

function* walkUnboundVar(node, base, segments, pos, env) {
  const seg = segments[pos];
  const seen = new Set();
  const candidates = [];
  const add = (key) => {
    const k = keyOf(key);
    if (!seen.has(k)) {
      seen.add(k);
      candidates.push(key);
    }
  };
  if (node !== null) for (const child of node.children.values()) add(child.key);
  for (const key of baseKeys(base)) add(key);
  for (const key of candidates) yield* descend(node, base, segments, pos, key, env.bind(seg.name, key));
}

/** The [value, env] pairs of walking the `data` document: `node` the tree node (or null), `base` the base value. */
export function* walkData(node, base, segments, pos, env) {
  if (node !== null && node.rules !== null) {
    const answered = yield* walkRuleSet(node, base, segments, pos, env);
    if (answered) return;
  }
  if (pos >= segments.length) {
    if (node === null) {
      if (base !== undefined) yield [base, env];
    } else {
      yield [extentOf(node, base, env.ctx), env];
    }
    return;
  }
  const seg = segments[pos];
  if (seg.kind === 'Var' && env.lookup(seg.name) === undefined) {
    yield* walkUnboundVar(node, base, segments, pos, env);
    return;
  }
  for (const [key, e] of evaluate(seg, env)) yield* descend(node, base, segments, pos, key, e);
}

function valueAtPath(value, path, idx) {
  let current = value;
  for (let i = idx; i < path.length; i++) {
    current = getValue(current, path[i]);
    if (current === undefined) return undefined;
  }
  return current;
}

function dataValueAt(node, base, path, idx, ctx) {
  if (node !== null && node.rules !== null) {
    const ruleSet = node.rules;
    if (idx < path.length) {
      const looked = objectLookup(ruleSet, { kind: 'Scalar', value: path[idx] }, ctx);
      if (looked !== undefined) return valueAtPath(looked, path, idx + 1);
      const entry = ruleOf(ruleSet.kind);
      const hasLookup = entry !== undefined && typeof entry !== 'function' && typeof entry.lookup === 'function';
      if (!(ruleSet.kind === 'object' && hasLookup)) {
        const value = ruleValueOf(ruleSet, ctx);
        return value === undefined ? undefined : valueAtPath(value, path, idx);
      }
    } else {
      const value = ruleValueOf(ruleSet, ctx);
      return value === undefined ? undefined : valueAtPath(value, path, idx);
    }
  }
  if (idx >= path.length) {
    if (node === null) return base;
    return extentOf(node, base, ctx);
  }
  const child = childNodeOf(node, path[idx]);
  const baseChild = storeGet(base, path[idx]);
  if (child === null && baseChild === undefined) return undefined;
  return dataValueAt(child, baseChild, path, idx + 1, ctx);
}

/** The value at the ground `data` path `path` (an array of key values), rules evaluated, or undefined. */
export function dataAt(path, env) {
  const ctx = env.ctx;
  const tree = ctx.program === undefined || ctx.program === null ? null : ctx.program.tree;
  return dataValueAt(tree ?? null, ctx.data, path, 0, ctx);
}
