// L004-modules, check: the module-level compile errors (DESIGN.md "Leaves", the L004 row: "calls
// resolved to builtins and functions, the module-level compile errors"), reported in OPA v1.23.0's
// order. OPA compiles the modules before the query, and within the modules its errors stand in
// location order (modules in file-name order — module-10.rego before module-2.rego — then source
// order), with three refinements this file follows:
//   a call of a name a body declares with `:=` or `some` — rego_compile_error `called function
//     <name> shadowed` — is found by an earlier stage than the type errors: where it stands, no
//     undefined-function, arity or type error is reported at all, but a shadowed rule name of an
//     earlier location still stands before it;
//   a rule named `data` or `input` — rego_compile_error `rules must not shadow …` — stands at its
//     rule's location among the type errors below;
//   of the type errors (rego_type_error), the structural ones — a call that resolved to nothing
//     (`undefined function <name>`, the name as written or the resolved ref), a builtin called
//     with the wrong number of arguments (`<name>: arity mismatch`), a function called with the
//     wrong number (`function <ref> has arity <n>, got <m> arguments`) — are all found before any
//     argument-kind error (checktypes.js), which stands only where no structural one does.
// A call in statement position (the term of a literal, negated or not) may carry one extra
// argument, the capture of its result: it is no arity error, for a builtin or a function alike.
// In the query, calls are read the same way, except that a function of the tree called through
// its ref is not arity-checked there (it is simply undefined when the count is wrong), and a name
// the query body itself declares shadows the builtin or function of that name for the literals
// after it: a call of it there is an undefined function, not a module's shadowed-call error.

import { catalogueEntry } from '../../core/catalogue.js';
import { CODES, regoError } from '../../core/errors.js';
import { formatPath, formatRef, ruleSetAt, treeNodeAt } from './tree.js';
import { checkTypesInQuery, checkTypesInRule } from './checktypes.js';

const METADATA = new Set(['rego.metadata.chain', 'rego.metadata.rule']);
const SCOPED = new Set(['SomeIn', 'Every', 'ArrayCompr', 'SetCompr', 'ObjectCompr']);
const fileName = (index) => `module-${index}.rego`;

// Calls of shadowed names: a name a body declares, called later in that body.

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

// The names one literal declares into its body: the left sides of its `:=` and its `some`
// variables, not crossing into a nested body's own scope.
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
    if (node.domain !== null && node.domain !== undefined) scanShadowed(node.domain, active);
    if (node.key !== null && node.key !== undefined) scanShadowed(node.key, active);
    if (node.value !== null && node.value !== undefined) scanShadowed(node.value, active);
    const inner = new Set(active);
    collectVarNames(node.key, inner);
    collectVarNames(node.value, inner);
    checkShadowedBody(node.body ?? [], inner);
    if (node.term !== null && node.term !== undefined) scanShadowed(node.term, inner);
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

// One body, in order: each literal is read for shadowed calls against the names the literals
// before it declared, then its own declarations join them.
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

// The structural type errors: undefined functions and arity, in source order.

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
  // In the query (ctx.shadow: its body's declared names so far), a call of a name the query itself
  // declared resolves to nothing — the declaration shadows that name's builtin or function, and
  // OPA reports an undefined function, where a module body is refused by the stage above instead.
  if (ctx.shadow !== undefined && ctx.shadow !== null) {
    const fn = node.fn;
    if (fn !== null && fn !== undefined && fn.kind === 'Ref' && fn.head.kind === 'Var' && fn.path.length === 0) {
      const name = fn.head.name;
      if (name !== 'data' && name !== 'input' && ctx.shadow.has(name)) {
        throw regoError(CODES.type, `undefined function ${name}`);
      }
    }
  }
  const target = node.target;
  const n = node.args.length;
  if (target !== null && target !== undefined) {
    if (target.kind === 'builtin') {
      const entry = catalogueEntry(target.name);
      if (entry === undefined) return;
      if (METADATA.has(target.name)) {
        if (stmt && n > entry.arity + 1) throw arityMismatch(target.name);
        return;
      }
      if (stmt ? n < entry.arity || n > entry.arity + 1 : n !== entry.arity) {
        throw arityMismatch(target.name);
      }
      return;
    }
    if (target.kind === 'function') {
      if (ctx.query) return;
      const found = treeNodeAt(ctx.tree, target.path);
      if (found === undefined || found.rules === null) return;
      const arity = ruleSetArity(found.rules);
      if (stmt ? n !== arity && n !== arity + 1 : n !== arity) {
        throw functionArity(target.path, arity, n);
      }
      return;
    }
    return;
  }
  const fn = node.fn;
  if (fn === null || fn === undefined || fn.kind !== 'Ref' || fn.head.kind !== 'Var') return;
  const found = ruleSetAt(ctx.tree, fn);
  if (found !== null && found.rules.kind === 'function') {
    if (ctx.query) return;
    const arity = ruleSetArity(found.rules);
    if (stmt ? n !== arity && n !== arity + 1 : n !== arity) {
      throw functionArity(found.values, arity, n);
    }
    return;
  }
  // A rule set that is no function, called in term position with arguments, is read by OPA as a
  // function of arity 0; anywhere else, a call that resolved to nothing is an undefined function.
  if (found !== null && !ctx.query && !stmt && n >= 1) {
    throw functionArity(found.values, 0, n);
  }
  throw regoError(CODES.type, `undefined function ${formatRef(fn)}`);
}

// A pre-order walk in source order (an AST node's fields are laid out in source order: a call's
// fn before its args, a rule's ref, args, key, value, body, else), with an explicit stack so a
// deeply nested term stays off the call stack. A literal's own term is a call in statement
// position, recorded by pushing the term with a flag ahead of the literal's other parts.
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

/** Throws the program's first module-level compile error, in OPA's order (see the header). */
export function checkProgram(program) {
  const ordered = program.modules
    .map((mod, index) => ({ mod, index }))
    .sort((a, b) => (fileName(a.index) < fileName(b.index) ? -1 : 1));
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
  let typed = null;
  ordered.forEach(({ mod }, mi) => {
    mod.rules.forEach((rule, ri) => {
      if (structural === null) {
        try {
          visitPass1(rule, ctx);
        } catch (err) {
          structural = { key: [mi, ri, 1], error: err };
        }
      }
      if (structural === null && typed === null) {
        try {
          checkTypesInRule(rule, program.tree);
        } catch (err) {
          typed = { key: [mi, ri, 1], error: err };
        }
      }
    });
  });
  if (structural !== null) throw shadow !== null && keyLess(shadow.key, structural.key) ? shadow.error : structural.error;
  if (typed !== null) throw shadow !== null && keyLess(shadow.key, typed.key) ? shadow.error : typed.error;
  if (shadow !== null) throw shadow.error;
  // The query's own calls, literal by literal, so a name a literal declares shadows the calls of
  // the literals after it (see checkCallPass1); then the query's argument kinds.
  const queryShadow = new Set();
  const queryCtx = { tree: program.tree, query: true, shadow: queryShadow };
  for (const lit of program.query) {
    visitPass1(lit, queryCtx);
    declaredNames(lit, queryShadow);
  }
  checkTypesInQuery(program.query, program.tree);
}
