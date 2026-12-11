// L021-not: Negation: `not expr`, undefined as true. Its row is in DESIGN.md "Leaves".
//
// A negated literal holds exactly when the literal under it has no successful evaluation: it is
// undefined, or every value it takes is false. The inner literal sees the bindings around it, but
// none of its own bindings escape, so a successful negation yields the environment it was given,
// once. Errors OPA reports are not undefined and keep propagating.
//
// OPA first captures the refs and calls nested inside a call or a composite, outside the negation:
// `not input.missing < 1` and `not [input.missing]` are undefined, where `not input.missing` and
// `not input.missing = 1` hold. It also orders a body so a negated literal runs once the literals
// that bind its variables have run.

import { checkUnsafe } from '../compiler/modules/safety.js';
import { onStageError } from '../core/compile.js';
import { CODES, regoError } from '../core/errors.js';
import { evalLiteral, evaluate, intercept } from '../core/eval.js';
import { defineNode, defineSyntax } from '../core/registry.js';

const ILLEGAL = new Set(['not', 'some', 'every']);
const COMPOSITES = new Set(['ArrayTerm', 'ObjectTerm', 'SetTerm']);

function parseNot(p, token) {
  const next = p.peek();
  if (next.type === 'keyword' && ILLEGAL.has(next.value)) {
    p.fail(`unexpected token ${JSON.stringify(next.value)}`);
  }
  const inner = p.parseLiteral();
  return { ...inner, negated: true, text: p.text(token) };
}

// The subterms of `term` OPA captures outside a negation. A direct ref stays inside, as do the
// operands of `=`; what is nested in a call, a composite or a ref segment does not.
const nested = (term) => term.kind === 'Ref' || term.kind === 'Call' || COMPOSITES.has(term.kind);

function capturedCall(term, out) {
  const eq = term.target?.kind === 'builtin' && term.target.name === 'eq';
  for (const arg of term.args) {
    if (eq) captured(arg, out);
    else if (nested(arg)) out.push(arg);
  }
}

function captured(term, out = []) {
  if (!term || typeof term !== 'object') return out;
  if (term.kind === 'Call') capturedCall(term, out);
  else if (COMPOSITES.has(term.kind)) {
    const parts = term.kind === 'ObjectTerm' ? term.entries.flat() : term.items;
    out.push(...parts.filter(nested));
  } else if (term.kind === 'Ref') {
    if (term.head.kind !== 'Var') out.push(term.head);
    out.push(...term.path.filter(nested));
  }
  return out;
}

function anyOf(values) {
  const it = values[Symbol.iterator]();
  const found = !it.next().done;
  it.return?.();
  return found;
}

const defined = (term, env) => anyOf(evaluate(term, env));

function* evalNot(literal, env) {
  if (literal.kind === 'Expr' && !captured(literal.term).every((term) => defined(term, env))) return;
  const inner = { ...literal, negated: false };
  if (!anyOf(evalLiteral(inner, env))) yield env;
}

function bodiesOf(program) {
  const bodies = [program.query];
  const visit = (body) => {
    bodies.push(body);
    for (const lit of body) {
      if (lit.body) visit(lit.body);
      if (lit.left) visit(lit.left);
      if (lit.right) visit(lit.right);
    }
  };
  const rule = (r) => {
    visit(r.body);
    if (r.else) rule(r.else);
  };
  for (const mod of program.modules) for (const r of mod.rules) rule(r);
  return bodies;
}

const isAssign = (lit) => lit.kind === 'Expr' && lit.term.kind === 'Call'
  && lit.term.target?.kind === 'builtin' && lit.term.target.name === 'assign';

onStageError((stage, error, program) => {
  if (stage !== 'modules' || program.tree === null) return false;
  const bodies = bodiesOf(program);
  if (error?.code === CODES.compile && bodies.some((b) => b.some((l) => l.negated && isAssign(l)))) {
    throw regoError(CODES.compile, 'cannot assign vars inside negated expression');
  }
  if (error?.code !== CODES.unsafeVar) return false;
  const before = bodies.map((b) => [...b]);
  for (const body of bodies) {
    const ordered = [...body.filter((l) => !l.negated), ...body.filter((l) => l.negated)];
    body.splice(0, body.length, ...ordered);
  }
  const errors = [];
  checkUnsafe(program.modules, program.tree, program.query, errors);
  if (errors.length === 0) return true;
  bodies.forEach((body, i) => body.splice(0, body.length, ...before[i]));
  return false;
});

defineSyntax('literal', 'not', parseNot);
defineNode('Not', evalNot);
intercept('literal', 'Not', (literal, env) => evalNot(literal, env));
