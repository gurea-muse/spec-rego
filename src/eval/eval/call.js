// L005-eval, call: evaluating a Call: a special builtin, a catalogue builtin (with its output argument and
// its errors set aside unless fatal), or a function of the rule tree (likewise with an output argument).

import { catalogueEntry } from '../../core/catalogue.js';
import { CODES, InternalError, RegoError } from '../../core/errors.js';
import { evaluate, first, match } from '../../core/eval.js';
import { builtinOf, ruleOf, specialOf } from '../../core/registry.js';
import { decimalOf, isInteger, num } from '../../core/number.js';
import { builtinError, operandTypeError } from '../../core/operands.js';
import { RegoObject, RegoSet, compare, equal, isNumber, typeName } from '../../core/value.js';
import { treeNodeAt } from '../../compiler/modules.js';

// The dotted name of a call's fn Ref ('object' + 'get' is 'object.get'), or null when it is not one.
function dottedName(fn) {
  if (fn === null || fn === undefined || fn.kind !== 'Ref' || fn.head.kind !== 'Var') return null;
  const parts = [fn.head.name];
  for (const seg of fn.path) {
    if (seg.kind !== 'Scalar' || typeof seg.value !== 'string') return null;
    parts.push(seg.value);
  }
  return parts.join('.');
}

// A side of an `=` or `:=` is simple when the core already evaluates it end to end: a scalar, a
// variable, or a ref whose head is a variable and whose segments are simple in turn. A composite
// side, a call anywhere in a side, or a pattern is a later leaf's (L013-unify, L014-collections).
function simpleSide(term) {
  if (term.kind === 'Scalar' || term.kind === 'Var' || term.kind === 'Call') return true;
  if (term.kind !== 'Ref' || term.head.kind !== 'Var') return false;
  return term.path.every(simpleSide);
}

// The envs of binding `name` to each value of `term` under `env`.
function* bindFrom(term, name, env) {
  for (const [value, e] of evaluate(term, env)) {
    const bound = e.lookup(name);
    if (bound === undefined) yield e.bind(name, value);
    else if (equal(bound, value)) yield e;
  }
}

// The envs of a ground `=` on two simple sides: each pair of values that are equal.
function* groundEq(a, b, env) {
  for (const [va, e1] of evaluate(a, env)) {
    for (const [vb, e2] of evaluate(b, e1)) if (equal(va, vb)) yield e2;
  }
}

// The envs of the simple forms of `eq`, or null when the call is a later leaf's form: one side a
// lone unbound variable (the other side simple) binds it; two ground simple sides compare. A
// variable on each side, both unbound, is unification's aliasing, not this leaf's.
function simpleEq(node, env) {
  const [a, b] = node.args;
  if (!simpleSide(a) || !simpleSide(b)) return null;
  const aFree = a.kind === 'Var' && env.lookup(a.name) === undefined;
  const bFree = b.kind === 'Var' && env.lookup(b.name) === undefined;
  if (aFree && bFree) return null;
  if (aFree) return bindFrom(b, a.name, env);
  if (bFree) return bindFrom(a, b.name, env);
  return groundEq(a, b, env);
}

// The envs of the simple form of `assign`, or null when it is a later leaf's: a lone variable on
// the left and a simple right side. A variable not yet bound binds to each value of the right
// side; one already bound is answered only when the right side gives that same value again (a
// query's rows re-read their literals under the final env, and a rule's body is read back the
// same way), so a second, different assignment stays the declarations leaf's error, reached
// through the stub below.
function simpleAssign(node, env) {
  const [lhs, rhs] = node.args;
  // Declaring a document name (`input := …`, `data := …`) is L012-assign's shadowing, not the core's.
  if (lhs.kind !== 'Var' || lhs.name === 'input' || lhs.name === 'data' || !simpleSide(rhs)) return null;
  const bound = env.lookup(lhs.name);
  if (bound === undefined) return bindFrom(rhs, lhs.name, env);
  return rebindSame(rhs, bound, env);
}

// The envs under which `rhs` gives the value `bound` again.
function* rebindSame(rhs, bound, env) {
  for (const [value, e] of evaluate(rhs, env)) if (equal(value, bound)) yield e;
}

function* callSpecial(node, name, env) {
  if (name === 'eq' || name === 'assign') {
    const envs = name === 'eq' ? simpleEq(node, env) : simpleAssign(node, env);
    if (envs !== null) {
      for (const e of envs) yield [true, e];
      return;
    }
  }
  const special = specialOf(name);
  for (const e of special(node, env)) {
    if (name === 'internal.member_2' || name === 'internal.member_3') {
      yield [true, e];
      continue;
    }
    const term = name === 'eq' ? node.args[0] : name === 'assign' ? node.args[1] : undefined;
    if (term === undefined) continue;
    const pair = first(term, e);
    if (pair !== undefined) yield [pair[0], e];
  }
}

// The results of one builtin invocation: a fn's one value, or each of a relation's. A RegoError of the two
// builtin codes is set aside on the context and the call is undefined; any other error is rethrown. A stub's
// not-implemented error is a builtin error of the same kind (DESIGN.md "Builtins": a builtin throws, it never
// decides whether its error is fatal): unless strict it is set aside and the call is undefined; strict, it is
// rethrown as it stands.
// Builtins whose operand errors OPA words differently from the catalogue declaration (integer
// operands, {set, array} order, validators that answer false): their own leaves word those.
const UNWORDED = new Set(('bits.and bits.lsh bits.negate bits.or bits.rsh bits.xor concat graph.reachable '
  + 'graph.reachable_paths json.filter json.remove max min net.cidr_merge net.cidr_contains_matches '
  + 'numbers.range numbers.range_step object.subset product sort strings.any_prefix_match '
  + 'strings.any_suffix_match sum time.add_date time.clock time.date time.diff time.format time.weekday '
  + 'to_number base64.is_valid json.is_valid net.cidr_is_valid regex.is_valid uri.is_valid').split(' '));
// The operand type error the catalogue declaration proves, before any implementation runs: the
// first argument whose kind the declaration excludes. Success values stay the builtin leaves'.
function checkOperands(name, values) {
  if (UNWORDED.has(name)) return;
  // A number minus a non-number: OPA words the second operand against number alone.
  if (name === 'minus' && isNumber(values[0]) && !isNumber(values[1])) throw operandTypeError(name, 2, values[1], 'number');
  const decl = catalogueEntry(name)?.decl;
  if (decl === undefined) return;
  values.forEach((value, i) => {
    const t = decl.args[i];
    if (t === undefined || (t.kind === 'any' && t.of.length === 0)) return;
    const allowed = t.kind === 'any' ? t.of.map((x) => x.kind).sort() : [t.kind];
    if (!allowed.includes(typeName(value))) throw operandTypeError(name, i + 1, value, ...allowed);
  });
}

// The calls the evaluation core itself is exercised through (DESIGN.md "Errors", "Evaluation"):
// count with its output argument, equality and the ordering of two scalars of one kind, and
// exact number arithmetic. The total order across kinds, set difference and every other
// builtin stay their own leaves', reached through their stubs exactly as before.
function decOf(n) {
  const d = decimalOf(n);
  return d.sign === 0 ? [0n, 0] : [BigInt(d.sign) * BigInt(d.digits), Number(d.exp) - d.digits.length];
}
function numText(coef, e) {
  if (coef === 0n) return num('0');
  while (coef % 10n === 0n) { coef /= 10n; e += 1; }
  const sign = coef < 0n ? '-' : '';
  const digits = String(coef < 0n ? -coef : coef);
  if (e >= 0) return num(sign + digits + '0'.repeat(e));
  const at = digits.length + e;
  return num(at > 0 ? `${sign}${digits.slice(0, at)}.${digits.slice(at)}` : `${sign}0.${'0'.repeat(-at)}${digits}`);
}
function addNums(a, b, sign) {
  const [ca, ea] = decOf(a); const [cb, eb] = decOf(b);
  const e = Math.min(ea, eb);
  return numText(ca * 10n ** BigInt(ea - e) + sign * cb * 10n ** BigInt(eb - e), e);
}
function gcd(a, b) { while (b !== 0n) { const t = a % b; a = b; b = t; } return a; }
// A quotient exactly when it terminates; otherwise rounded to twenty significant digits.
function divide(a, b) {
  const [ca, ea] = decOf(a); const [cb, eb] = decOf(b);
  if (cb === 0n) throw builtinError('div', 'divide by zero');
  let n = cb < 0n ? -ca : ca; let d = cb < 0n ? -cb : cb;
  const g = gcd(n < 0n ? -n : n, d); n /= g; d /= g;
  let rest = d; let twos = 0; let fives = 0;
  while (rest % 2n === 0n) { rest /= 2n; twos += 1; }
  while (rest % 5n === 0n) { rest /= 5n; fives += 1; }
  const e = ea - eb;
  if (rest === 1n) {
    const k = Math.max(twos, fives);
    return numText(n * 2n ** BigInt(k - twos) * 5n ** BigInt(k - fives), e - k);
  }
  const neg = n < 0n; const m = neg ? -n : n;
  let scale = 20 - (String(m).length - String(d).length);
  let q = (m * 10n ** BigInt(Math.max(scale, 0))) / d;
  if (scale < 0) q = m / (d * 10n ** BigInt(-scale));
  while (String(q).length > 20) { q /= 10n; scale -= 1; }
  return numText(neg ? -q : q, e - scale);
}
function arith(name, a, b) {
  if (!isNumber(a) || !isNumber(b)) return null;
  if (name === 'plus') return addNums(a, b, 1n);
  if (name === 'minus') return addNums(a, b, -1n);
  if (name === 'mul') { const [ca, ea] = decOf(a); const [cb, eb] = decOf(b); return numText(ca * cb, ea + eb); }
  if (name === 'div') return divide(a, b);
  if (!isInteger(a) || !isInteger(b)) throw builtinError('rem', 'modulo on floating-point number');
  const [ca, ea] = decOf(a); const [cb, eb] = decOf(b);
  if (cb === 0n) throw builtinError('rem', 'modulo by zero');
  return numText((ca * 10n ** BigInt(ea)) % (cb * 10n ** BigInt(eb)), 0);
}
const ORDER = { lt: (c) => c < 0, lte: (c) => c <= 0, gt: (c) => c > 0, gte: (c) => c >= 0 };
function coreCall(name, values) {
  const [a, b] = values;
  if (name === 'count') {
    if (typeof a === 'string') return num(String([...a].length));
    if (Array.isArray(a)) return num(String(a.length));
    if (a instanceof RegoObject || a instanceof RegoSet) return num(String(a.size));
    return null;
  }
  if (name === 'equal') return equal(a, b);
  if (name === 'neq') return !equal(a, b);
  if (ORDER[name] !== undefined) {
    const t = typeName(a);
    return t === typeName(b) && t !== 'array' && t !== 'object' && t !== 'set' ? ORDER[name](compare(a, b)) : null;
  }
  return ['plus', 'minus', 'mul', 'div', 'rem'].includes(name) ? arith(name, a, b) : null;
}

function* invokeBuiltin(impl, name, values, ctx) {
  const bctx = { name, ctx };
  try {
    checkOperands(name, values);
    const core = coreCall(name, values);
    if (core !== null) yield core;
    else if (impl.fn !== undefined) {
      const result = impl.fn(values, bctx);
      if (result !== undefined) yield result;
    } else {
      for (const result of impl.relation(values, bctx)) if (result !== undefined) yield result;
    }
  } catch (err) {
    if (err instanceof RegoError && err.code === CODES.notImplemented) {
      if (ctx.strict) throw err;
      return;
    }
    if (err instanceof RegoError && (err.code === CODES.evalType || err.code === CODES.evalBuiltin)) {
      ctx.builtinErrors.push(err);
      return;
    }
    throw err;
  }
}

function* yieldResult(result, outputTerm, env) {
  if (outputTerm === null) {
    yield [result, env];
    return;
  }
  for (const e of match(outputTerm, result, env)) yield [true, e];
}

function* callBuiltin(node, name, env, evalArgs) {
  const impl = builtinOf(name);
  if (impl === undefined) throw new InternalError(`no builtin implementation for ${name}`);
  const arity = catalogueEntry(name).arity;
  const hasOutput = node.args.length === arity + 1;
  const inTerms = hasOutput ? node.args.slice(0, -1) : node.args;
  const outputTerm = hasOutput ? node.args[node.args.length - 1] : null;
  for (const [values, e] of evalArgs(inTerms, env)) {
    if (outputTerm !== null && outputTerm.kind !== 'Var' && first(outputTerm, e) === undefined) continue;
    for (const result of invokeBuiltin(impl, name, values, e.ctx)) yield* yieldResult(result, outputTerm, e);
  }
}

function functionRuleSet(path, env) {
  const node = treeNodeAt(env.ctx.program ? env.ctx.program.tree : null, path);
  if (node === undefined || node.rules === null) throw new InternalError(`no function at ${path.join('.')}`);
  return node.rules;
}

function* callFunction(node, path, env, evalArgs) {
  const ruleSet = functionRuleSet(path, env);
  const entry = ruleOf('function');
  if (entry === undefined) throw new InternalError('no function rule evaluator');
  const head = ruleSet.rules.length > 0 ? ruleSet.rules[0] : ruleSet.default;
  const expected = head !== null && head !== undefined && head.args ? head.args.length : 0;
  const hasOutput = node.args.length === expected + 1;
  const inTerms = hasOutput ? node.args.slice(0, -1) : node.args;
  const outputTerm = hasOutput ? node.args[node.args.length - 1] : null;
  for (const [values, e] of evalArgs(inTerms, env)) {
    const results = typeof entry === 'function' ? entry(ruleSet, values, e) : entry.call(ruleSet, values, e);
    for (const result of results) {
      if (result !== undefined) yield* yieldResult(result, outputTerm, e);
    }
  }
}

/** The [value, env] pairs of the Call `node` under `env`; `evalArgs` is eval.js's argument evaluator. */
export function* evaluateCall(node, env, evalArgs) {
  const target = node.target;
  if (target !== null && target !== undefined && target.kind === 'function') {
    yield* callFunction(node, target.path, env, evalArgs);
    return;
  }
  let name = null;
  if (target !== null && target !== undefined && target.kind === 'builtin') {
    name = target.name;
  } else if (target === null || target === undefined) {
    const dotted = dottedName(node.fn);
    if (dotted !== null && catalogueEntry(dotted) !== undefined) name = dotted;
  }
  if (name === null) throw new InternalError(`unresolved call: ${node.text}`);
  if (specialOf(name) !== undefined) {
    yield* callSpecial(node, name, env);
    return;
  }
  yield* callBuiltin(node, name, env, evalArgs);
}
