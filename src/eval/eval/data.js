// L005-eval, data: walking the `data` document (the rule tree over the base document), and a node's
// extent. Imported by ref.js; imports only core, the compiler's modules stage and ./rules.js (the walk
// of plain values and the values of rule sets).

import { evaluate } from '../../core/eval.js';
import { InternalError } from '../../core/errors.js';
import { num } from '../../core/number.js';
import { ruleOf } from '../../core/registry.js';
import { RegoObject, isNumber, keyOf, objectOf } from '../../core/value.js';
import { NOT_GROUND, getValue, groundKey, ruleSetLookup, ruleSetValue, walkValue } from './rules.js';

export { walkValue };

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

// A store index is the key's text as a plain decimal: optional sign, digits, an optional all-zero fraction
// (`1`, `01`, `+1`, `1.0`, `1.` index; `1e2`, `1.5`, ` 1` do not). A number key acts by its exact text.
export function storeIndex(key) {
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
  if (ruleSet.kind === 'complete' || ruleSet.kind === 'set' || ruleSet.kind === 'object') {
    return ruleSetValue(ruleSet, ctx);
  }
  const entry = ruleEntryOf(ruleSet);
  if (typeof entry === 'function') return entry(ruleSet, ctx);
  if (typeof entry.value === 'function') return entry.value(ruleSet, ctx);
  throw new InternalError(`rule kind ${ruleSet.kind} has no value evaluator`);
}

// For an object rule set and a Scalar next segment: the set's value at that key (rules.js's lookup,
// which reads the one key alone), or undefined when the set leaves the key undefined (the caller then
// falls through to the children and the base document).
function objectLookup(ruleSet, seg, ctx) {
  if (ruleSet.kind !== 'object' || seg.kind !== 'Scalar') return undefined;
  return ruleSetLookup(ruleSet, seg.value, ctx);
}

function subtreeHasRules(node) {
  const stack = [node];
  while (stack.length > 0) {
    const n = stack.pop();
    if (n.rules !== null) return true;
    for (const child of n.children.values()) stack.push(child);
  }
  return false;
}

// The extent of a rule-free subtree, built in place: the base value at this path (when an object) overlaid with
// each child's document value, the child's value winning. Built bottom-up over an explicit stack, as the
// recursion over a deep rule tree would run out of call stack.
function docValue(node, base) {
  const done = new Map();
  const stack = [[node, base, false]];
  while (stack.length > 0) {
    const [n, b, expanded] = stack.pop();
    if (n.children.size === 0) done.set(n, b !== undefined ? b : objectOf());
    if (done.has(n)) continue;
    if (!expanded) {
      stack.push([n, b, true]);
      for (const child of n.children.values()) stack.push([child, storeGet(b, child.key), false]);
      continue;
    }
    const pairs = [];
    if (b instanceof RegoObject) pairs.push(...b.entries());
    for (const child of n.children.values()) pairs.push([child.key, done.get(child)]);
    done.set(n, objectOf(pairs));
  }
  return done.get(node);
}

function extentOf(node, base, ctx) {
  if (!subtreeHasRules(node)) return docValue(node, base);
  return extentWithRules(node, base, ctx);
}

// The extent of a subtree that holds rules, built bottom-up over an explicit stack as docValue builds
// the rule-free one: a rule-free child keeps docValue's value, a child holding rules is read by
// nodeExtent, whose undefined means the child is no document and leaves no key in its parent.
function extentWithRules(node, base, ctx) {
  const done = new Map();
  const stack = [[node, base, false]];
  while (stack.length > 0) {
    const [n, b, expanded] = stack.pop();
    if (done.has(n)) continue;
    if (!subtreeHasRules(n)) {
      done.set(n, docValue(n, b));
      continue;
    }
    if (!expanded) {
      stack.push([n, b, true]);
      for (const child of n.children.values()) stack.push([child, storeGet(b, child.key), false]);
      continue;
    }
    done.set(n, nodeExtent(n, b, ctx, (child) => done.get(child)));
  }
  return done.get(node);
}

// One node's extent in a subtree that holds rules. A base value at a rule's own path is a compile
// error (src/index.js checks it before any evaluation), so a node holding rules merges no base value:
// an object rule's value merges over the node's children, a complete or set rule's value stands
// alone, and a function rule set is no document at all (OPA keeps functions out of the data document).
// An undefined complete rule with nothing below it is likewise no document: undefined, which the
// parent reads as no key. Any other node is docValue's merge, of the base value and its children.
function nodeExtent(node, base, ctx, childValue) {
  const rules = node.rules;
  if (rules !== null && rules.kind === 'object') {
    const pairs = [];
    for (const child of node.children.values()) {
      const v = childValue(child);
      if (v !== undefined) pairs.push([child.key, v]);
    }
    pairs.push(...ruleValueOf(rules, ctx).entries());
    return objectOf(pairs);
  }
  if (rules !== null && rules.kind !== 'function') {
    const own = ruleValueOf(rules, ctx);
    if (own !== undefined) return own;
    if (node.children.size === 0) return undefined;
  }
  if (rules !== null && rules.kind === 'function' && node.children.size === 0) return undefined;
  if (node.children.size === 0) return base !== undefined ? base : objectOf();
  const pairs = [];
  if (base instanceof RegoObject) pairs.push(...base.entries());
  for (const child of node.children.values()) {
    const v = childValue(child);
    if (v !== undefined) pairs.push([child.key, v]);
  }
  return objectOf(pairs);
}

// Whether the rule set at `node` answers the walk: yields the pairs and returns true, except for an object rule set whose lookup leaves a Scalar segment's key undefined, which returns false (fall through).
// An object rule set answers any other step — the walk's end, or a segment that can bind or branch —
// with the node's whole extent, as its value merges over the node's children; a Scalar step is read by
// the key-scoped lookup instead, so an unrelated key's conflict stays unread.
function* walkRuleSet(node, base, segments, pos, env) {
  const ruleSet = node.rules;
  if (pos < segments.length) {
    const looked = objectLookup(ruleSet, segments[pos], env.ctx);
    if (looked !== undefined) {
      yield* walkValue(looked, segments, pos + 1, env);
      return true;
    }
    if (ruleSet.kind === 'object' && segments[pos].kind === 'Scalar') return false;
  }
  const value = ruleSet.kind === 'object' ? extentOf(node, base, env.ctx) : ruleValueOf(ruleSet, env.ctx);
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
  if (node !== null) {
    for (const child of node.children.values()) {
      // A child holding only a function rule set is no document key: OPA keeps functions out of the
      // data document, so an unbound variable does not enumerate it.
      if (child.rules !== null && child.rules.kind === 'function' && child.children.size === 0) continue;
      add(child.key);
    }
  }
  for (const key of baseKeys(base)) add(key);
  for (const key of candidates) yield* descend(node, base, segments, pos, key, env.bind(seg.name, key));
}

/** The [value, env] pairs of walking the `data` document: `node` the tree node (or null), `base` the base value. */
export function* walkData(node, base, segments, pos, env) {
  // Ground segments are descended in a loop, the level's rule set consulted at each level as the recursive
  // walk consults it; the first segment that can bind or branch hands the state to the general walk below.
  let fellThrough = false;
  for (;;) {
    if (!fellThrough && node !== null && node.rules !== null) {
      const answered = yield* walkRuleSet(node, base, segments, pos, env);
      if (answered) return;
    }
    fellThrough = false;
    if (pos >= segments.length) {
      if (node === null) {
        if (base !== undefined) yield [base, env];
      } else yield [extentOf(node, base, env.ctx), env];
      return;
    }
    const key = groundKey(segments[pos], env);
    if (key === NOT_GROUND) break;
    const child = childNodeOf(node, key);
    const baseChild = storeGet(base, key);
    if (child === null && baseChild === undefined) return;
    node = child;
    base = baseChild;
    pos += 1;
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
  // The recursive reading, as a loop: a ground path thousands of keys long costs no call stack per key.
  for (;;) {
    if (node !== null && node.rules !== null) {
      const ruleSet = node.rules;
      let fallsThrough = false;
      if (idx < path.length) {
        const looked = objectLookup(ruleSet, { kind: 'Scalar', value: path[idx] }, ctx);
        if (looked !== undefined) return valueAtPath(looked, path, idx + 1);
        fallsThrough = ruleSet.kind === 'object';
      }
      if (!fallsThrough) {
        const value = ruleSet.kind === 'object' ? extentOf(node, base, ctx) : ruleValueOf(ruleSet, ctx);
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
    node = child;
    base = baseChild;
    idx += 1;
  }
}

/** The value at the ground `data` path `path` (an array of key values), rules evaluated, or undefined. */
export function dataAt(path, env) {
  const ctx = env.ctx;
  const tree = ctx.program === undefined || ctx.program === null ? null : ctx.program.tree;
  return dataValueAt(tree ?? null, ctx.data, path, 0, ctx);
}
