// L005-eval, rules: the walk of plain values and the values of rule sets. A ref into `data` walks values
// with walkValue (ast.Value Get, as OPA reads a value it already has); a node of the rule tree that holds
// rules answers through ruleSetValue: a complete rule's value (its default rule's when no definition
// yields one), a partial set rule's set, a partial object rule's object (DESIGN.md "Rules and
// documents"). A rule's body runs under a fresh Env by the core's evalBody, its head terms under each
// body env. Two different values of one complete rule are OPA's eval_conflict_error, naming each value
// and the rule that gave it (`module-<i>.rego` by the module's index, the line of the rule's head); two
// values for one key of an object rule are its `object keys must be unique`. A rule set's value is
// cached on the context, as OPA computes a virtual document once per query; a rule whose value needs
// its own value is OPA's recursion error, with the cycle the evaluation walked.

import { formatPath } from '../../compiler/modules/tree.js';
import { Env } from '../../core/env.js';
import { CODES, notImplemented, regoError } from '../../core/errors.js';
import { evalBody, evaluate, reorderBody } from '../../core/eval.js';
import { isInteger, num, toBigInt } from '../../core/number.js';
import { textOf } from '../../core/text.js';
import { RegoObject, RegoSet, equal, isNumber, keyOf, objectOf, setOf } from '../../core/value.js';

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

/** The groundKey result for a segment that can bind or branch (see groundKey). */
export const NOT_GROUND = Symbol('not-ground');

// The one key a ground segment walks to — a scalar's value, or the value a variable is already bound
// to — or NOT_GROUND when the segment can bind or branch (an unbound variable, a call, …). A ground
// segment's evaluate() yields exactly that one key under the same env, so a walk may take the step in
// a loop instead of by recursion: a ref thousands of segments long then costs no call stack per segment.
export function groundKey(seg, env) {
  if (seg.kind === 'Scalar') return seg.value;
  if (seg.kind !== 'Var') return NOT_GROUND;
  const bound = env.lookup(seg.name);
  return bound === undefined ? NOT_GROUND : bound;
}

/** The [value, env] pairs of walking `value` through the term segments from `pos` on. */
export function* walkValue(value, segments, pos, env) {
  while (pos < segments.length) {
    const key = groundKey(segments[pos], env);
    if (key === NOT_GROUND) break;
    const next = getValue(value, key);
    if (next === undefined) return;
    value = next;
    pos += 1;
  }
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

const UNDEFINED = Symbol('rule-undefined');
const TRUE_TERM = Object.freeze({ kind: 'Scalar', value: true });

// A base value that is not an object is a leaf: it wins the extent read at its own node, while
// a walk or an enumeration below it still reaches the tree's children (as OPA reads them).
export function leafBase(base) { return base !== undefined && !(base instanceof RegoObject); }

function enterRule(ruleSet, ctx) {
  const stack = (ctx.ruleStack ??= []);
  if (stack.includes(ruleSet)) {
    const cycle = [...stack.slice(stack.indexOf(ruleSet)), ruleSet].map((rs) => formatPath(rs.path));
    throw regoError(CODES.recursion, `rule ${cycle[0]} is recursive: ${cycle.join(' -> ')}`);
  }
  stack.push(ruleSet);
}

function leaveRule(ctx) {
  ctx.ruleStack.pop();
}

/** The envs of a rule body, evaluated in the reordered (bound-before-use) order. */
function* bodyEnvs(rule, ctx) {
  const env0 = Env.of(ctx);
  yield* evalBody(reorderBody(rule.body, env0), env0);
}

// The [value, link] pairs one link of a complete rule yields, in the order it yields them: the head
// value of each body env — the value term's every value, or `true` for a head that names no value.
function* linkValues(rule, ctx) {
  for (const env of bodyEnvs(rule, ctx)) {
    if (rule.value === null) {
      yield [true, rule];
    } else {
      for (const [value] of evaluate(rule.value, env)) yield [value, rule];
    }
  }
}

// The pairs of a rule and its else chain: a later link answers only when every earlier link yielded
// nothing, as OPA's else is the value of the rule when the rule before it is undefined.
function* chainValues(rule, ctx) {
  let produced = false;
  for (const pair of linkValues(rule, ctx)) {
    produced = true;
    yield pair;
  }
  if (!produced && rule.else !== null) {
    for (const pair of chainValues(rule.else, ctx)) {
      // An else link that answers is L017's; one that leaves the rule undefined is not refused.
      void pair;
      throw notImplemented('L017-else');
    }
  }
}

// The distinct values of one definition (a rule and its else chain), each with the link that gave it.
function definitionValues(rule, ctx) {
  const out = [];
  for (const [value, link] of chainValues(rule, ctx)) {
    if (!out.some(([v]) => equal(v, value))) out.push([value, link]);
  }
  return out;
}

// OPA's conflict error of a complete rule: the first value found, then of each definition the first
// value it gives that differs from it, each with the place of the rule that gave it.
function conflictError(ruleSet, perDef) {
  const [firstValue, firstLink] = perDef.flat()[0];
  const lines = [`${textOf(firstValue)} at module-${firstLink.module}.rego:${firstLink.line}`];
  for (const values of perDef) {
    const hit = values.find(([v]) => !equal(v, firstValue));
    if (hit !== undefined) lines.push(`${textOf(hit[0])} at module-${hit[1].module}.rego:${hit[1].line}`);
  }
  return regoError(CODES.evalConflict, `rule ${formatPath(ruleSet.path)} produced conflicting values:\n  ${lines.join('\n  ')}`);
}

// The head forms the later leaves own, refused when a rule set's value is read, so those leaves'
// cases keep failing on this leaf's shim: a head whose first written step is ground
// (p.q := 1, p["a"] := 1) is the reference head of L007 (a complete rule) or L018 (the partial
// kinds); an else chain is L017's; an `=` head is L007's plain complete rule. Extent building
// reads rule values through the same door, so a package holding such a rule refuses as a whole.
function checkGroundHead(ruleSet) {
  for (const rule of ruleSet.rules) {
    if (rule.ref.path.length > 0 && rule.ref.path[0].kind === 'Scalar') {
      throw notImplemented(ruleSet.kind === 'complete' ? 'L007-complete' : 'L018-ref-heads');
    }
  }
}

// The refusal of a later leaf's head form, applied only to a value that is actually there: a
// rule that is undefined (or an empty partial rule) propagates as OPA's does, so an undefined
// sibling never kills an extent, an enumeration or a walk past it.
function checkHeadForms(ruleSet, value) {
  if (value === undefined) return;
  if ((value instanceof RegoSet && value.size === 0) || (value instanceof RegoObject && value.size === 0)) return;
  checkGroundHead(ruleSet);
  for (const rule of ruleSet.rules) {
    if (ruleSet.kind === 'complete' && rule.assign !== true && rule.value !== null) {
      throw notImplemented('L007-complete');
    }
  }
}

function evalComplete(ruleSet, ctx) {
  const perDef = ruleSet.rules.map((rule) => definitionValues(rule, ctx));
  const distinct = [];
  for (const [value] of perDef.flat()) {
    if (!distinct.some((v) => equal(v, value))) distinct.push(value);
  }
  // A default that answers because no definition yielded a value is L008's rule, not this leaf's.
  if (distinct.length === 0) {
    if (ruleSet.default !== null && definitionValues(ruleSet.default, ctx).length > 0) {
      throw notImplemented('L008-default');
    }
    return undefined;
  }
  if (distinct.length > 1) throw conflictError(ruleSet, perDef);
  return distinct[0];
}

function evalSet(ruleSet, ctx) {
  const elements = [];
  for (const rule of ruleSet.rules) {
    for (const env of bodyEnvs(rule, ctx)) {
      for (const [el] of evaluate(rule.key, env)) elements.push(el);
    }
  }
  return setOf(elements);
}

// The [key, value] pairs of one object rule under one body env. The head's value term is evaluated
// first (a ref there binds the key's variables, as in `p[k] := data.a[k]` with no body); when it
// yields nothing the key term goes first instead (a ref there binds the value's variables).
function* headPairs(rule, env) {
  const valueTerm = rule.value === null ? TRUE_TERM : rule.value;
  let produced = false;
  for (const [value, e1] of evaluate(valueTerm, env)) {
    for (const [key] of evaluate(rule.key, e1)) {
      produced = true;
      yield [key, value];
    }
  }
  if (produced) return;
  for (const [key, e1] of evaluate(rule.key, env)) {
    for (const [value] of evaluate(valueTerm, e1)) yield [key, value];
  }
}

function evalObject(ruleSet, ctx) {
  const pairs = new Map();
  for (const rule of ruleSet.rules) {
    for (const env of bodyEnvs(rule, ctx)) {
      for (const [key, value] of headPairs(rule, env)) {
        const seen = pairs.get(keyOf(key));
        if (seen !== undefined && !equal(seen[1], value)) {
          throw regoError(CODES.evalConflict, 'object keys must be unique');
        }
        if (seen === undefined) pairs.set(keyOf(key), [key, value]);
      }
    }
  }
  return objectOf([...pairs.values()]);
}

/** The whole value of a complete, set or object rule set under `ctx`, or undefined. */
export function ruleSetValue(ruleSet, ctx) {
  const cached = ctx.cache.get(ruleSet);
  if (cached !== undefined) return cached === UNDEFINED ? undefined : cached;
  enterRule(ruleSet, ctx);
  try {
    const value = ruleSet.kind === 'complete'
      ? evalComplete(ruleSet, ctx)
      : ruleSet.kind === 'set'
        ? evalSet(ruleSet, ctx)
        : evalObject(ruleSet, ctx);
    checkHeadForms(ruleSet, value);
    ctx.cache.set(ruleSet, value === undefined ? UNDEFINED : value);
    return value;
  } finally {
    leaveRule(ctx);
  }
}

/**
 * The value of an object rule set at the one ground `key`, or undefined when the set leaves the key
 * undefined (the caller then looks among the node's children, as OPA does). A second, different value
 * for that key is the `object keys must be unique` conflict; other keys are not collected here, so a
 * conflict on another key raises nothing, as OPA's lookup reads one key alone.
 */
export function ruleSetLookup(ruleSet, key, ctx) {
  enterRule(ruleSet, ctx);
  try {
    let found;
    for (const rule of ruleSet.rules) {
      for (const env of bodyEnvs(rule, ctx)) {
        for (const [k, value] of headPairs(rule, env)) {
          if (!equal(k, key)) continue;
          if (found !== undefined && !equal(found, value)) {
            throw regoError(CODES.evalConflict, 'object keys must be unique');
          }
          found = value;
        }
      }
    }
    if (found !== undefined) checkGroundHead(ruleSet);
    return found;
  } finally {
    leaveRule(ctx);
  }
}
