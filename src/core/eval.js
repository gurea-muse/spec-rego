// The evaluator's calling convention (DESIGN.md "Evaluation"), the one place it lives:
//
//   evaluate(term, env)          the values `term` takes under `env`: an iterable of [value, env] pairs, produced
//                                lazily, each env binding whatever unbound variables the term bound to give it (a ref
//                                with an unbound variable, `data.users[i]`, yields once per key). Undefined is no pair.
//   match(term, value, env)      the envs under which `term` equals the known `value`: a variable binds, a pattern
//                                destructures, anything else is evaluated and compared
//   evalLiteral(literal, env)    the envs under which a body literal holds (each `with` and `not` applied first)
//   evalBody(body, env)          the envs under which every literal holds, left to right (a conjunction)
//
// A term's or a literal's evaluator is the registry's `node` entry for its kind; an evaluator is normally a generator,
// and a consumer may stop early, so never rely on running to the end. An error OPA reports is a thrown RegoError.

import { InternalError } from './errors.js';
import { matchOf, nodeOf } from './registry.js';
import { equal } from './value.js';

function evaluatorOf(kind) {
  const run = nodeOf(kind);
  if (run === undefined) throw new InternalError(`no evaluator for ${kind}`);
  return run;
}

/** The [value, env] pairs of `term` under `env`. */
export function evaluate(term, env) {
  return evaluatorOf(term.kind)(term, env);
}

/** The envs under which `term` equals `value`. */
export function* match(term, value, env) {
  const m = matchOf(term.kind);
  if (m !== undefined) {
    yield* m(term, value, env);
    return;
  }
  for (const [v, e] of evaluate(term, env)) if (equal(v, value)) yield e;
}

/** The envs under which the body literal `literal` holds. */
export function evalLiteral(literal, env) {
  if (literal.with.length > 0) return evaluatorOf('With')(literal, env);
  if (literal.negated) return evaluatorOf('Not')(literal, env);
  return evaluatorOf(literal.kind)(literal, env);
}

/** The envs under which every literal of `body` from the `from`-th on holds. */
export function* evalBody(body, env, from = 0) {
  if (from === body.length) {
    yield env;
    return;
  }
  for (const e of evalLiteral(body[from], env)) yield* evalBody(body, e, from + 1);
}

/** The first [value, env] pair of `term` under `env`, or undefined when the term is undefined. */
export function first(term, env) {
  const it = evaluate(term, env)[Symbol.iterator]();
  const step = it.next();
  if (step.done) return undefined;
  it.return?.();
  return step.value;
}

// --- Body reordering ---------------------------------------------------------------
// OPA's compiler reorders each body so every variable is bound before use; a body in source
// order runs as written until the safety stage lands. The evaluation core applies that order
// here, so a body whose later literal binds a variable an earlier one reads evaluates as OPA's
// does. A body already in safe order is unchanged, and a variable nothing binds stays unbound.

/** The variable names of `term`, collected into `into` (`data`/`input` heads name documents, not variables). */
export function termVars(term, into = new Set()) {
  if (term === null || typeof term !== 'object') return into;
  if (term.kind === 'Var') { into.add(term.name); return into; }
  if (term.kind === 'Scalar') return into;
  if (term.kind === 'Ref') {
    if (!(term.head.kind === 'Var' && (term.head.name === 'data' || term.head.name === 'input'))) termVars(term.head, into);
    for (const seg of term.path) termVars(seg, into);
    return into;
  }
  if (term.kind === 'Call') {
    for (const arg of term.args) termVars(arg, into);
    return into;
  }
  for (const value of Object.values(term)) {
    if (Array.isArray(value)) for (const item of value) termVars(item, into);
    else termVars(value, into);
  }
  return into;
}

/** Merge one {inputs, outputs} pair into another. */
function mergeIO(into, other) {
  for (const v of other.inputs) into.inputs.add(v);
  for (const v of other.outputs) into.outputs.add(v);
  return into;
}

/** The {inputs, outputs} of a term given the variables already bound: the variables it reads, and the variables it can bind. */
function termIO(term, bound) {
  if (term.kind === 'Var') return { inputs: new Set([term.name]), outputs: new Set() };
  if (term.kind === 'Scalar') return { inputs: new Set(), outputs: new Set() };
  if (term.kind === 'Ref') return refVars(term, bound);
  if (term.kind === 'Call') return callVars(term, bound);
  const inputs = new Set();
  termVars(term, inputs);
  return { inputs, outputs: new Set() };
}

/** The {inputs, outputs} of a Ref: its head's variables are read; a variable segment is bound by it. */
function refVars(ref, bound) {
  const io = { inputs: new Set(), outputs: new Set() };
  if (!(ref.head.kind === 'Var' && (ref.head.name === 'data' || ref.head.name === 'input'))) termVars(ref.head, io.inputs);
  for (const seg of ref.path) {
    if (seg.kind === 'Var') io.outputs.add(seg.name);
    else mergeIO(io, termIO(seg, bound));
  }
  return io;
}

/** Record a variable as read when already bound, otherwise as bound by this call. */
function addCallVar(io, name, bound) {
  if (bound.has(name)) io.inputs.add(name);
  else io.outputs.add(name);
}

/** The {inputs, outputs} of a Call given the variables already bound. `:=` binds its left side and reads its right side; `=` binds a lone-variable side against a side that can give it a value, and reads both sides when neither can; any other call reads its arguments, and a lone-variable last argument is its output. */
function callVars(call, bound) {
  const io = { inputs: new Set(), outputs: new Set() };
  const name = call.fn !== null && call.fn !== undefined && call.fn.kind === 'Ref' && call.fn.head.kind === 'Var' ? call.fn.head.name : null;
  if (name === 'assign') {
    const [a, b] = call.args;
    if (a.kind === 'Var') addCallVar(io, a.name, bound);
    else mergeIO(io, termIO(a, bound));
    return mergeIO(io, termIO(b, bound));
  }
  if (name === 'eq') {
    const [a, b] = call.args;
    const aVar = a.kind === 'Var' ? a.name : null;
    const bVar = b.kind === 'Var' ? b.name : null;
    if (aVar !== null && bVar !== null) {
      if (bound.has(aVar) && !bound.has(bVar)) { io.inputs.add(aVar); io.outputs.add(bVar); return io; }
      if (bound.has(bVar) && !bound.has(aVar)) { io.inputs.add(bVar); io.outputs.add(aVar); return io; }
      io.inputs.add(aVar); io.inputs.add(bVar); return io;
    }
    if (aVar !== null) {
      addCallVar(io, aVar, bound);
      return mergeIO(io, termIO(b, bound));
    }
    if (bVar !== null) {
      addCallVar(io, bVar, bound);
      return mergeIO(io, termIO(a, bound));
    }
    return mergeIO(mergeIO(io, termIO(a, bound)), termIO(b, bound));
  }
  call.args.forEach((arg, i) => {
    if (i === call.args.length - 1 && arg.kind === 'Var') addCallVar(io, arg.name, bound);
    else mergeIO(io, termIO(arg, bound));
  });
  return io;
}

/** The {inputs, outputs} of one body literal given the variables already bound. */
function literalVars(lit, bound) {
  if (lit.kind === 'Expr') return termIO(lit.term, bound);
  if (lit.kind === 'Call') return callVars(lit, bound);
  const inputs = new Set();
  termVars(lit, inputs);
  return { inputs, outputs: new Set() };
}

/** `body` reordered as OPA's safety stage does: in passes over the body in order, every literal whose inputs are already bound is kept, and a pass that keeps nothing takes the first remaining literal as-is. A body already in safe order is unchanged. */
export function reorderBody(body, env) {
  if (body.length < 2) return body;
  const bound = new Set(env.names());
  const remaining = [...body];
  const ordered = [];
  while (remaining.length > 0) {
    let progressed = false;
    for (let i = 0; i < remaining.length;) {
      const { inputs, outputs } = literalVars(remaining[i], bound);
      if ([...inputs].every((v) => bound.has(v))) {
        ordered.push(remaining[i]);
        for (const v of outputs) bound.add(v);
        remaining.splice(i, 1);
        progressed = true;
      } else i++;
    }
    if (!progressed) {
      const lit = remaining.shift();
      ordered.push(lit);
      for (const v of literalVars(lit, bound).outputs) bound.add(v);
    }
  }
  return ordered;
}
