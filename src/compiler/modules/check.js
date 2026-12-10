// L004-modules, check: the module-level compile errors (DESIGN.md "Leaves", the L004 row), in
// OPA v1.23.0's order: modules before the query, locations in file-name then source order. A
// call of a name a body declares (`called function <name> shadowed`) is found by an earlier
// stage than the type errors, and where it stands no other module error is reported, though an
// earlier shadowed rule name still stands before it; a rule named `data` or `input` (`rules
// must not shadow …`) stands at its rule's location among the type errors; and of the type
// errors, the structural ones (undefined functions, arity) are all found before any
// argument-kind error (checktypes.js). A call in statement position may carry one extra
// argument, the capture of its result. In the query, a function called through its ref is not
// arity-checked, and a declared name shadows its builtin or function: an undefined function.

import { catalogueEntry } from '../../core/catalogue.js';
import { CODES, regoError } from '../../core/errors.js';
import { formatPath, formatRef, ruleSetAt, treeNodeAt } from './tree.js';
import { checkTypesInQuery, checkTypesInRule } from './checktypes.js';

const METADATA = new Set(['rego.metadata.chain', 'rego.metadata.rule']);
const SCOPED = new Set(['SomeIn', 'Every', 'ArrayCompr', 'SetCompr', 'ObjectCompr']);
const fileName = (index) => `module-${index}.rego`;

function isAssignCall(node) {
  if (node.kind !== 'Call') return false;
  if (node.infix === ':=') return true;
  return node.target !== null && node.target !== undefined
    && node.target.kind === 'builtin' && node.target.name === 'assign';
}

function collectVarNames(node, set) {
  if (node === null || typeof node !== 'object') return;
  if (Array.isArray(node)) {
    for (const item of node) collectVarNames(item, set);
    return;
  }
  if (node.kind === 'Var') set.add(node.name);
  for (const value of Object.values(node)) collectVarNames(value, set);
}

function declaredNames(node, set) {
  if (node === null || typeof node !== 'object') return;
  if (Array.isArray(node)) {
    for (const item of node) declaredNames(item, set);
    return;
  }
  if (node.kind === 'Some') {
    for (const v of node.vars) if (v.kind === 'Var') set.add(v.name);
  }
  if (isAssignCall(node) && node.args.length === 2 && node.args[0].kind === 'Var') {
    set.add(node.args[0].name);
  }
  const scoped = SCOPED.has(node.kind);
  for (const [key, value] of Object.entries(node)) {
    if (scoped && key === 'body') continue;
    declaredNames(value, set);
  }
}

function scanShadowedScoped(node, active) {
  if (node.domain !== null && node.domain !== undefined) scanShadowed(node.domain, active);
  if (node.key !== null && node.key !== undefined) scanShadowed(node.key, active);
  if (node.value !== null && node.value !== undefined) scanShadowed(node.value, active);
  const inner = new Set(active);
  collectVarNames(node.key, inner);
  collectVarNames(node.value, inner);
  checkShadowedBody(node.body ?? [], inner);
  if (node.term !== null && node.term !== undefined) scanShadowed(node.term, inner);
}

function checkShadowedCall(node, active) {
  if (node.infix !== null && node.infix !== undefined) return;
  const fn = node.fn;
  if (fn === null || fn === undefined || fn.kind !== 'Ref') return;
  if (fn.head.kind !== 'Var' || fn.path.length !== 0) return;
  const name = fn.head.name;
  if (name === 'data' || name === 'input') return;
  if (active.has(name)) throw regoError(CODES.compile, `called function ${name} shadowed`);
}

function scanShadowed(node, active) {
  if (node === null || typeof node !== 'object') return;
  if (Array.isArray(node)) {
    for (const item of node) scanShadowed(item, active);
    return;
  }
  if (SCOPED.has(node.kind)) {
    scanShadowedScoped(node, active);
    return;
  }
  if (node.kind === 'Expr') {
    scanShadowed(node.term, active);
    for (const w of node.with ?? []) {
      scanShadowed(w.target, active);
      scanShadowed(w.value, active);
    }
    return;
  }
  if (node.kind === 'Call') {
    checkShadowedCall(node, active);
    scanShadowed(node.fn, active);
    for (const arg of node.args) scanShadowed(arg, active);
    return;
  }
  for (const value of Object.values(node)) scanShadowed(value, active);
}

function checkShadowedBody(body, inherited) {
  const active = new Set(inherited);
  for (const lit of body) {
    scanShadowed(lit, active);
    declaredNames(lit, active);
  }
}

function checkShadowedRule(rule) {
  checkShadowedBody(rule.body, new Set());
  if (rule.else !== null) checkShadowedRule(rule.else);
}

function arityMismatch(name) {
  return regoError(CODES.type, `${name}: arity mismatch`);
}

function functionArity(values, arity, got) {
  const noun = got === 1 ? 'argument' : 'arguments';
  return regoError(CODES.type, `function ${formatPath(values)} has arity ${arity}, got ${got} ${noun}`);
}

function ruleSetArity(rules) {
  const first = rules.rules.length > 0 ? rules.rules[0] : rules.default;
  return first !== null && first.args !== null ? first.args.length : 0;
}

function checkCallPass1(node, stmt, ctx) {
  if (node.infix !== null && node.infix !== undefined) return;
  checkQueryShadowedCall(node, ctx);
  const target = node.target;
  if (target !== null && target !== undefined) {
    if (target.kind === 'builtin') checkBuiltinCall(node, target, stmt);
    else if (target.kind === 'function') checkFunctionTarget(node, target, stmt, ctx);
    return;
  }
  checkUnresolvedCall(node, stmt, ctx);
}

// In the query (ctx.shadow: its declared names so far), a call of a declared name is undefined.
function checkQueryShadowedCall(node, ctx) {
  if (ctx.shadow === undefined || ctx.shadow === null) return;
  const fn = node.fn;
  if (fn === null || fn === undefined || fn.kind !== 'Ref' || fn.head.kind !== 'Var' || fn.path.length !== 0) return;
  const name = fn.head.name;
  if (name !== 'data' && name !== 'input' && ctx.shadow.has(name)) {
    throw regoError(CODES.type, `undefined function ${name}`);
  }
}

function checkBuiltinCall(node, target, stmt) {
  const entry = catalogueEntry(target.name);
  if (entry === undefined) return;
  const n = node.args.length;
  if (METADATA.has(target.name)) {
    if (stmt && n > entry.arity + 1) throw arityMismatch(target.name);
    return;
  }
  if (stmt ? n < entry.arity || n > entry.arity + 1 : n !== entry.arity) {
    throw arityMismatch(target.name);
  }
}

function checkFunctionTarget(node, target, stmt, ctx) {
  const found = treeNodeAt(ctx.tree, target.path);
  if (found === undefined || found.rules === null) return;
  const arity = ruleSetArity(found.rules);
  const n = node.args.length;
  if (stmt ? n !== arity && n !== arity + 1 : n !== arity) {
    throw ctx.query ? arityMismatch(formatPath(target.path)) : functionArity(target.path, arity, n);
  }
}

function checkUnresolvedCall(node, stmt, ctx) {
  const fn = node.fn;
  if (fn === null || fn === undefined || fn.kind !== 'Ref' || fn.head.kind !== 'Var') return;
  const n = node.args.length;
  const found = ruleSetAt(ctx.tree, fn);
  if (found !== null && found.rules.kind === 'function') {
    const arity = ruleSetArity(found.rules);
    if (stmt ? n !== arity && n !== arity + 1 : n !== arity) {
      throw ctx.query ? arityMismatch(formatPath(found.values)) : functionArity(found.values, arity, n);
    }
    return;
  }
  // A non-function rule set called in term position is a function of arity 0 to OPA.
  if (found !== null && !ctx.query && !stmt && n >= 1) {
    throw functionArity(found.values, 0, n);
  }
  throw regoError(CODES.type, `undefined function ${formatRef(fn)}`);
}

// A pre-order walk in source order, over an explicit stack; a literal's term is pushed flagged.
function visitPass1(root, ctx) {
  const stack = [[root, false]];
  while (stack.length > 0) {
    const [node, stmt] = stack.pop();
    if (node === null || typeof node !== 'object') continue;
    if (Array.isArray(node)) {
      for (let i = node.length - 1; i >= 0; i--) stack.push([node[i], false]);
      continue;
    }
    if (node.kind === 'Expr') {
      const mods = node.with ?? [];
      for (let i = mods.length - 1; i >= 0; i--) {
        stack.push([mods[i].value, false]);
        stack.push([mods[i].target, false]);
      }
      stack.push([node.term, true]);
      continue;
    }
    if (node.kind === 'Call') checkCallPass1(node, stmt, ctx);
    const values = Object.values(node);
    for (let i = values.length - 1; i >= 0; i--) stack.push([values[i], false]);
  }
}

function keyLess(a, b) {
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return a[i] < b[i];
  return false;
}

function orderedModules(program) {
  return program.modules
    .map((mod, index) => ({ mod, index }))
    .sort((a, b) => (fileName(a.index) < fileName(b.index) ? -1 : 1));
}

/** The shadowing checks and the structural errors of the modules; returns the shadow candidate. */
export function checkCallsEarly(program) {
  const ordered = orderedModules(program);
  let shadowed = null;
  let shadow = null;
  ordered.forEach(({ mod }, mi) => {
    mod.rules.forEach((rule, ri) => {
      const name = rule.ref.head.name;
      if (shadow === null && (name === 'data' || name === 'input')) {
        shadow = { key: [mi, ri, 0], error: regoError(CODES.compile, `rules must not shadow ${name} (use a different rule name)`) };
      }
      if (shadowed === null) {
        try {
          checkShadowedRule(rule);
        } catch (err) {
          shadowed = { key: [mi, ri, 1], error: err };
        }
      }
    });
  });
  if (shadowed !== null) throw shadow !== null && keyLess(shadow.key, shadowed.key) ? shadow.error : shadowed.error;
  const ctx = { tree: program.tree, query: false };
  let structural = null;
  ordered.forEach(({ mod }, mi) => {
    mod.rules.forEach((rule, ri) => {
      if (structural === null) {
        try {
          visitPass1(rule, ctx);
        } catch (err) {
          structural = { key: [mi, ri, 1], error: err };
        }
      }
    });
  });
  if (structural !== null) throw shadow !== null && keyLess(shadow.key, structural.key) ? shadow.error : structural.error;
  return shadow;
}

/** The argument-kind errors of the modules, interleaved with the shadow-name candidate. */
export function checkCallsTypes(program, shadow) {
  let typed = null;
  orderedModules(program).forEach(({ mod }, mi) => {
    mod.rules.forEach((rule, ri) => {
      if (typed === null) {
        try {
          checkTypesInRule(rule, program.tree);
        } catch (err) {
          typed = { key: [mi, ri, 1], error: err };
        }
      }
    });
  });
  if (typed !== null) throw shadow !== null && keyLess(shadow.key, typed.key) ? shadow.error : typed.error;
  if (shadow !== null) throw shadow.error;
}
/** The query's own calls, literal by literal (see checkCallPass1); then its argument kinds. */
export function checkQueryCalls(program, between = () => {}) {
  const queryShadow = new Set();
  const queryCtx = { tree: program.tree, query: true, shadow: queryShadow };
  for (const lit of program.query) {
    visitPass1(lit, queryCtx);
    declaredNames(lit, queryShadow);
  }
  between();
  checkTypesInQuery(program.query, program.tree);
}
