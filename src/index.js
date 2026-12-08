// The public API (leaf L001-api, DESIGN.md "The public API"). rego({modules, data, input, query, strict}) answers
// what `opa eval --format json` answers for OPA v1.23.0: the result set as its canonical JSON text, or a thrown
// RegoError with OPA's code and message.

import './modules.js';
import { compileProgram } from './core/compile.js';
import { CODES, regoError } from './core/errors.js';
import { Context, Env } from './core/env.js';
import { evalBody, evaluate, first } from './core/eval.js';
import { parseJSON } from './core/json.js';
import { EMPTY_OBJECT } from './core/value.js';
import { parseModule, parseQuery } from './parser/parser.js';
import { resultSet } from './result.js';

export { RegoError } from './core/errors.js';

function bindingsOf(env) {
  const bindings = new Map();
  for (const name of env.names()) {
    if (!name.startsWith('_$')) bindings.set(name, env.lookup(name));
  }
  return bindings;
}

function isCaptureCandidate(body) {
  if (body.length !== 1) return false;
  const lit = body[0];
  return lit.kind === 'Expr' && !lit.negated && lit.with.length === 0;
}

// The capture rewrite (DESIGN.md "Where OPA v1.23.0 decides"): a single plain expression whose evaluation binds
// nothing new shows its value as-is, `false` included. Returns the rows, or null when some pair binds a new name
// (then the caller takes the normal path).
function captureRows(lit, env0) {
  const before = new Set(env0.names());
  const rows = [];
  for (const [value, e] of evaluate(lit.term, env0)) {
    if (e.names().some((name) => !before.has(name))) return null;
    rows.push({ expressions: [{ text: lit.text, value }], bindings: bindingsOf(e) });
  }
  return rows;
}

function normalRows(body, env0) {
  const rows = [];
  for (const env of evalBody(body, env0)) {
    const expressions = [];
    for (const lit of body) {
      if (lit.kind !== 'Expr') continue;
      const pair = first(lit.term, env);
      if (pair !== undefined) expressions.push({ text: lit.text, value: pair[0] });
    }
    rows.push({ expressions, bindings: bindingsOf(env) });
  }
  return rows;
}

// rego({modules, data, input, query, strict}): the canonical JSON text of the result set of `query`.
export function rego(args = {}) {
  const { modules = [], data, input, query, strict } = args;
  const parsedModules = modules.map((text, index) => parseModule(text, index));
  const queryBody = parseQuery(query === undefined ? '' : query);
  const program = compileProgram(parsedModules, queryBody);
  if (queryBody.length === 0) throw regoError(CODES.compile, 'empty query cannot be compiled');
  const dataVal = data === undefined ? EMPTY_OBJECT : parseJSON(data);
  const inputVal = input === undefined ? undefined : parseJSON(input);
  const ctx = new Context({ program, data: dataVal, input: inputVal, strict: strict === true });
  const env0 = Env.of(ctx);
  let rows = null;
  if (isCaptureCandidate(queryBody)) rows = captureRows(queryBody[0], env0);
  if (rows === null) rows = normalRows(queryBody, env0);
  if (ctx.strict && ctx.builtinErrors.length > 0) throw ctx.builtinErrors[0];
  return resultSet(rows);
}
