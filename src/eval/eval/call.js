// L005-eval, call: evaluating a Call: a special builtin, a catalogue builtin (with its output argument and
// its errors set aside unless fatal), or a function of the rule tree (likewise with an output argument).

import { catalogueEntry } from '../../core/catalogue.js';
import { CODES, InternalError, RegoError } from '../../core/errors.js';
import { first, match } from '../../core/eval.js';
import { builtinOf, ruleOf, specialOf } from '../../core/registry.js';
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

function* callSpecial(node, name, env) {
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
// builtin codes is set aside on the context and the call is undefined; any other error is rethrown.
function* invokeBuiltin(impl, name, values, ctx) {
  const bctx = { name, ctx };
  try {
    if (impl.fn !== undefined) {
      const result = impl.fn(values, bctx);
      if (result !== undefined) yield result;
    } else {
      for (const result of impl.relation(values, bctx)) if (result !== undefined) yield result;
    }
  } catch (err) {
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
  for (const e of match(outputTerm, result, env)) yield [result, e];
}

function* callBuiltin(node, name, env, evalArgs) {
  const impl = builtinOf(name);
  if (impl === undefined) throw new InternalError(`no builtin implementation for ${name}`);
  const arity = catalogueEntry(name).arity;
  const hasOutput = node.args.length === arity + 1;
  const inTerms = hasOutput ? node.args.slice(0, -1) : node.args;
  const outputTerm = hasOutput ? node.args[node.args.length - 1] : null;
  for (const [values, e] of evalArgs(inTerms, env)) {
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
