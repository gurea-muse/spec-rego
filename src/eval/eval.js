// L005-eval: The evaluation core: scalars, variables, refs into input, base data and rules, calls with their output
// argument, builtin errors strict and not, plain expressions. Its row is in DESIGN.md "Leaves".

import { evaluate } from '../core/eval.js';
import { defineMatch, defineNode } from '../core/registry.js';
import { equal, holds } from '../core/value.js';
import { evaluateCall } from './eval/call.js';
import { dataAt } from './eval/data.js';
import { evaluateRef } from './eval/ref.js';

export { dataAt };

function* evalScalar(node, env) {
  yield [node.value, env];
}

function* evalVar(node, env) {
  const value = env.lookup(node.name);
  if (value !== undefined) yield [value, env];
}

function* matchVar(term, value, env) {
  const bound = env.lookup(term.name);
  if (bound !== undefined) {
    if (equal(bound, value)) yield env;
    return;
  }
  yield env.bind(term.name, value);
}

function* evalExpr(node, env) {
  for (const [value, e] of evaluate(node.term, env)) if (holds(value)) yield e;
}

/** Every [values, env] of the argument `terms` evaluated left to right under `env`. */
export function* evalArgs(terms, env) {
  if (terms.length === 0) {
    yield [[], env];
    return;
  }
  for (const [value, e] of evaluate(terms[0], env)) {
    for (const [rest, e2] of evalArgs(terms.slice(1), e)) yield [[value, ...rest], e2];
  }
}

defineNode('Scalar', evalScalar);
defineNode('Var', evalVar);
defineNode('Ref', evaluateRef);
defineNode('Call', (node, env) => evaluateCall(node, env, evalArgs));
defineNode('Expr', evalExpr);
defineMatch('Var', matchVar);
