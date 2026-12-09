// L004-modules, check (types): the type errors of calls, as OPA v1.23.0's checker reports them once
// every call is known to resolve — `<name>: invalid argument(s)` (rego_type_error) when an argument
// whose kind is known on its face cannot serve: a scalar literal, the result of a builtin whose
// declaration fixes its kind, a variable a `:=` of the same body fixes to one kind, or a reference
// to a rule whose every definition's value is a scalar of one kind. Anything whose kind is not
// known on its face is let through: the full inference is the type checker's (L035), and this pass
// only ever refuses what OPA refuses on the same evidence. A call in statement position (the term
// of a literal, negated or not) may carry one extra argument, the capture of its result, which is
// read against the declaration's result kind — or, for a function of the tree, against the one
// scalar kind every one of its definitions returns. The two metadata builtins are the exception OPA
// makes: called in term position with an argument they are a `match error`, not an arity error.

import { catalogueEntry } from '../../core/catalogue.js';
import { CODES, regoError } from '../../core/errors.js';
import { isNumber } from '../../core/value.js';
import { formatPath, ruleSetAt, treeNodeAt } from './tree.js';

const METADATA = new Set(['rego.metadata.chain', 'rego.metadata.rule']);
const SCOPED = new Set(['SomeIn', 'Every', 'ArrayCompr', 'SetCompr', 'ObjectCompr']);

// The kinds a type object allows, as a set of 'null' | 'boolean' | 'number' | 'string' | 'array' |
// 'set' | 'object'; null when it allows any kind (a bare `any`, or a union with such a member).
function kindsOfType(t) {
  if (t.kind === 'any') {
    if (t.of.length === 0) return null;
    const out = new Set();
    for (const member of t.of) {
      const kinds = kindsOfType(member);
      if (kinds === null) return null;
      for (const k of kinds) out.add(k);
    }
    return out;
  }
  if (t.kind === 'array' || t.kind === 'set' || t.kind === 'object') return new Set([t.kind]);
  return new Set([t.kind]);
}

function kindOfScalarValue(value) {
  if (value === null) return 'null';
  if (typeof value === 'boolean') return 'boolean';
  if (typeof value === 'string') return 'string';
  return 'number';
}

// The one kind every value of a rule set is a scalar of (a rule with no value written returns
// `true`), across its definitions, its default and its else links; null when some value is no
// scalar, or the scalars are of more than one kind.
function literalKindOfRuleSet(rules) {
  const kinds = new Set();
  const links = [...rules.rules];
  if (rules.default !== null) links.push(rules.default);
  for (const first of links) {
    for (let rule = first; rule !== null; rule = rule.else) {
      if (rule.value === null) kinds.add('boolean');
      else if (rule.value.kind === 'Scalar') kinds.add(kindOfScalarValue(rule.value.value));
      else return null;
    }
  }
  return kinds.size === 1 ? kinds : null;
}

// The kinds a term is known to hold, or null when they are not known on its face (see the header).
export function kindsOfTerm(term, ctx) {
  if (term === null || typeof term !== 'object') return null;
  switch (term.kind) {
    case 'Scalar':
      return new Set([kindOfScalarValue(term.value)]);
    case 'Var':
      return ctx.vars.get(term.name) ?? null;
    case 'Ref': {
      const found = ruleSetAt(ctx.tree, term);
      if (found === null) return null;
      if (found.rules.kind === 'set') return new Set(['set']);
      if (found.rules.kind === 'object') return new Set(['object']);
      if (found.rules.kind === 'complete') return literalKindOfRuleSet(found.rules);
      return null;
    }
    case 'Call': {
      const target = term.target;
      if (target === null || target === undefined) return null;
      if (target.kind === 'builtin') {
        const entry = catalogueEntry(target.name);
        return entry === undefined ? null : kindsOfType(entry.decl.result);
      }
      if (target.kind === 'function') {
        const node = treeNodeAt(ctx.tree, target.path);
        if (node === undefined || node.rules === null) return null;
        return literalKindOfRuleSet(node.rules);
      }
      return null;
    }
    default:
      return null;
  }
}

function isAssignCall(node) {
  if (node.kind !== 'Call') return false;
  if (node.infix === ':=') return true;
  return node.target !== null && node.target !== undefined
    && node.target.kind === 'builtin' && node.target.name === 'assign';
}

// The `:=` declarations of a body's own literals, as [name, right side] pairs; a nested body's
// own declarations (a `some x in …` body, a comprehension body) are not its enclosing body's.
function collectAssigns(node, acc) {
  if (node === null || typeof node !== 'object') return;
  if (Array.isArray(node)) {
    for (const item of node) collectAssigns(item, acc);
    return;
  }
  if (isAssignCall(node) && node.args.length === 2 && node.args[0].kind === 'Var') {
    acc.push([node.args[0].name, node.args[1]]);
  }
  const scoped = SCOPED.has(node.kind);
  for (const [key, value] of Object.entries(node)) {
    if (scoped && key === 'body') continue;
    collectAssigns(value, acc);
  }
}

// The variables of a body whose kind the body's own `:=` declarations fix to exactly one kind,
// over `inherited` (the enclosing bodies' such variables). A variable declared with right sides
// of more than one kind, or of a kind not known on its face, is not fixed.
function bodyVars(body, inherited, tree) {
  const acc = [];
  for (const lit of body) collectAssigns(lit, acc);
  const pending = new Map();
  for (const [name, rhs] of acc) {
    if (!pending.has(name)) pending.set(name, []);
    pending.get(name).push(rhs);
  }
  const vars = new Map(inherited);
  let changed = true;
  while (changed) {
    changed = false;
    for (const [name, rhss] of pending) {
      if (vars.has(name)) continue;
      const kinds = new Set();
      let known = true;
      for (const rhs of rhss) {
        const k = kindsOfTerm(rhs, { tree, vars });
        if (k === null) {
          known = false;
          break;
        }
        for (const x of k) kinds.add(x);
      }
      if (known && kinds.size === 1) {
        vars.set(name, kinds);
        changed = true;
      }
    }
  }
  return vars;
}

function invalidArgs(name) {
  return regoError(CODES.type, `${name}: invalid argument(s)`);
}

function checkKinds(name, term, allowed, ctx) {
  if (allowed === null) return;
  const kinds = kindsOfTerm(term, ctx);
  if (kinds === null) return;
  for (const k of kinds) if (allowed.has(k)) return;
  throw invalidArgs(name);
}

// The synthetic call the parser makes of a unary minus (`minus(0, x)` with no infix written):
// OPA does not read it as the binary builtin, so its operand is not read against the declaration.
function isSyntheticMinus(node) {
  if (node.infix !== null && node.infix !== undefined) return false;
  const target = node.target;
  if (target === null || target === undefined || target.kind !== 'builtin' || target.name !== 'minus') return false;
  const first = node.args[0];
  return node.args.length === 2 && first !== undefined && first.kind === 'Scalar'
    && isNumber(first.value) && first.value.text === '0';
}

// The arity a function's rules declare (its first rule's, or its default's, arguments).
function functionArity(tree, path) {
  const node = treeNodeAt(tree, path);
  if (node === undefined || node.rules === null) return null;
  const first = node.rules.rules.length > 0 ? node.rules.rules[0] : node.rules.default;
  return first !== null && first.args !== null ? first.args.length : 0;
}

function checkCallTypes(node, stmt, ctx) {
  const target = node.target;
  if (target === null || target === undefined) return;
  if (target.kind === 'function') {
    // A function's own arguments are the inference's business (L035); only the capture of its
    // result is read here, against the one scalar kind every definition returns, if there is one.
    const arity = functionArity(ctx.tree, target.path);
    if (stmt && arity !== null && node.args.length === arity + 1) {
      checkKinds(formatPath(target.path), node.args[arity], kindsOfTerm(node, ctx), ctx);
    }
    return;
  }
  if (target.kind !== 'builtin') return;
  const entry = catalogueEntry(target.name);
  if (entry === undefined || isSyntheticMinus(node)) return;
  const name = target.name;
  if (METADATA.has(name)) {
    if (!stmt) {
      if (node.args.length !== 0) throw regoError(CODES.type, 'match error');
      return;
    }
    if (node.args.length === 1) checkKinds(name, node.args[0], kindsOfType(entry.decl.result), ctx);
    return;
  }
  let inputs = node.args;
  let capture = null;
  if (stmt && node.args.length === entry.arity + 1) {
    inputs = node.args.slice(0, entry.arity);
    capture = node.args[entry.arity];
  }
  for (let i = 0; i < inputs.length; i++) {
    checkKinds(name, inputs[i], kindsOfType(entry.decl.args[i]), ctx);
  }
  if (capture !== null) checkKinds(name, capture, kindsOfType(entry.decl.result), ctx);
}

function visitScoped(node, ctx) {
  if (node.domain !== null && node.domain !== undefined) visit(node.domain, false, ctx);
  if (node.key !== null && node.key !== undefined) visit(node.key, false, ctx);
  if (node.value !== null && node.value !== undefined) visit(node.value, false, ctx);
  const inner = { ...ctx, vars: bodyVars(node.body ?? [], ctx.vars, ctx.tree) };
  if (node.term !== null && node.term !== undefined) visit(node.term, false, inner);
  visit(node.body, false, inner);
}

// A post-order walk for the type errors: a call's own arguments are read before the call itself,
// so of nested calls the inner one's error stands, as in OPA. A literal's own term is a call in
// statement position; every other call is in term position.
function visit(node, stmt, ctx) {
  if (node === null || typeof node !== 'object') return;
  if (Array.isArray(node)) {
    for (const item of node) visit(item, false, ctx);
    return;
  }
  if (node.kind === 'Expr') {
    visit(node.term, true, ctx);
    for (const w of node.with ?? []) {
      visit(w.target, false, ctx);
      visit(w.value, false, ctx);
    }
    return;
  }
  if (SCOPED.has(node.kind)) {
    visitScoped(node, ctx);
    return;
  }
  if (node.kind === 'Call') {
    visit(node.fn, false, ctx);
    for (const arg of node.args) visit(arg, false, ctx);
    checkCallTypes(node, stmt, ctx);
    return;
  }
  for (const value of Object.values(node)) visit(value, false, ctx);
}

/** Throws the first type error of a rule (its head and body, then its else chain), in OPA's order. */
export function checkTypesInRule(rule, tree) {
  const ctx = { tree, vars: bodyVars(rule.body, new Map(), tree) };
  visit(rule.ref, false, ctx);
  if (rule.args !== null) for (const arg of rule.args) visit(arg, false, ctx);
  if (rule.key !== null) visit(rule.key, false, ctx);
  if (rule.value !== null) visit(rule.value, false, ctx);
  visit(rule.body, false, ctx);
  if (rule.else !== null) checkTypesInRule(rule.else, tree);
}

/** Throws the first type error of the query body, in OPA's order. */
export function checkTypesInQuery(query, tree) {
  visit(query, false, { tree, vars: bodyVars(query, new Map(), tree) });
}
