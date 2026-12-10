// The public API (leaf L001-api, DESIGN.md "The public API"). rego({modules, data, input, query, strict}) answers
// what `opa eval --format json` answers for OPA v1.23.0: the result set as its canonical JSON text, or a thrown
// RegoError with OPA's code and message.

import './modules.js';
import { compileProgram } from './core/compile.js';
import { CODES, regoError } from './core/errors.js';
import { Context, Env } from './core/env.js';
import { evalLiteral, evaluate, reorderBody } from './core/eval.js';
import { parseJSON } from './core/json.js';
import { EMPTY_OBJECT, RegoObject, holds, isNumber, keyOf } from './core/value.js';
import { checkModuleDeclarations } from './compiler/modules.js';
import { checkQueryRefs } from './compiler/modules/refcheck.js';
import { storeGet, storeIndex } from './eval/eval/data.js';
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

// The rows of a body, each expression's value recorded as it is evaluated (never re-read under
// the final env, where a term may answer differently or not at all).
function* recordedRows(body, env, at, expressions) {
  if (at === body.length) {
    yield { expressions, bindings: bindingsOf(env) };
    return;
  }
  const lit = body[at];
  if (lit.kind === 'Expr' && !lit.negated && lit.with.length === 0) {
    for (const [value, e] of evaluate(lit.term, env)) {
      if (holds(value)) yield* recordedRows(body, e, at + 1, [...expressions, { text: lit.text, value }]);
    }
    return;
  }
  for (const e of evalLiteral(lit, env)) yield* recordedRows(body, e, at + 1, expressions);
}

function normalRows(body, env0) {
  return [...recordedRows(body, env0, 0, [])];
}

// The paths of the program's rule sets (a rule's place: its package's path, its head's name, the head
// ref's ground segments), each once, in the order OPA's compiler visits them: modules in file-name
// order (module-10.rego before module-2.rego), a module's rules in source order.
function ruleSetPaths(program) {
  const ordered = program.modules
    .map((mod, index) => ({ mod, name: `module-${index}.rego` }))
    .sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
  const seen = new Set();
  const paths = [];
  for (const { mod } of ordered) {
    for (const rule of mod.rules) {
      const values = mod.package.path.map((seg) => seg.value);
      values.push(rule.ref.head.name);
      for (const seg of rule.ref.path) {
        if (seg.kind !== 'Scalar') break;
        values.push(seg.value);
      }
      const key = JSON.stringify(values.map((v) => keyOf(v)));
      if (seen.has(key)) continue;
      seen.add(key);
      paths.push(values);
    }
  }
  return paths;
}

// Whether the base document blocks a rule set's path: a value at the path itself, or a value on the
// way that the path cannot pass through (a scalar, or an array the next segment does not index into).
function baseBlocks(base, path) {
  let cur = base;
  for (const seg of path) {
    if (cur === undefined) return false;
    if (cur instanceof RegoObject) {
      cur = storeGet(cur, seg);
    } else if (Array.isArray(cur)) {
      const idx = storeIndex(seg);
      if (idx === null || idx < 0n || idx >= BigInt(cur.length)) return true;
      cur = cur[Number(idx)];
    } else {
      return true;
    }
  }
  return cur !== undefined;
}

// OPA's compile error for a rule over base data: no rule set may sit on a path the base document
// already fills, whatever the query asks, so it is checked before any evaluation.
function checkDataPathConflicts(program, data) {
  for (const path of ruleSetPaths(program)) {
    if (baseBlocks(data, path)) {
      const text = path.map((v) => (isNumber(v) ? v.text : String(v))).join('/');
      throw regoError(CODES.compile, `conflicting rule for data path ${text} found`);
    }
  }
}

// rego({modules, data, input, query, strict}): the canonical JSON text of the result set of `query`.
export function rego(args = {}) {
  const { modules = [], data, input, query, strict } = args;
  const parsedModules = modules.map((text, index) => parseModule(text, index));
  const queryBody = parseQuery(query === undefined ? '' : query);
  if (queryBody.length === 0) throw regoError(CODES.compile, 'empty query cannot be compiled');
  const dataVal = data === undefined ? EMPTY_OBJECT : parseJSON(data);
  const inputVal = input === undefined ? undefined : parseJSON(input);
  checkModuleDeclarations(parsedModules);
  checkDataPathConflicts({ modules: parsedModules }, dataVal);
  const program = compileProgram(parsedModules, queryBody);
  checkQueryRefs(program);
  const ctx = new Context({ program, data: dataVal, input: inputVal, strict: strict === true });
  const env0 = Env.of(ctx);
  const body = reorderBody(queryBody, env0);
  let rows = null;
  try {
    if (isCaptureCandidate(body)) rows = captureRows(body[0], env0);
    if (rows === null) rows = normalRows(body, env0);
  } catch (err) {
    if (ctx.strict && ctx.builtinErrors.length > 0) throw ctx.builtinErrors[0];
    throw err;
  }
  if (ctx.strict && ctx.builtinErrors.length > 0) throw ctx.builtinErrors[0];
  return resultSet(rows);
}
