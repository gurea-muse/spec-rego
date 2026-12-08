// L004-modules, resolve: names and calls resolved against the rule tree and a module's imports
// (DESIGN.md "Compile stages", the `modules` stage). A name a rule declares (its arguments, a `:=`
// left side, a `some` variable) is never resolved; nothing here raises an error.

import { catalogueEntry } from '../../core/catalogue.js';
import { packagePathOf, treeNodeAt } from './tree.js';

function scalarTerm(value) {
  return { kind: 'Scalar', value, text: typeof value === 'string' ? value : value.text };
}

function varTerm(name) {
  return { kind: 'Var', name, text: name };
}

function dataRef(pathValues, text) {
  return { kind: 'Ref', head: varTerm('data'), path: pathValues.map(scalarTerm), text };
}

// The name an import answers to: its alias, or the last segment of its path as written.
function importName(imp) {
  if (imp.alias !== null && imp.alias !== undefined) return imp.alias;
  const path = imp.path.path;
  if (path.length === 0) return imp.path.head.name;
  const last = path[path.length - 1];
  return last.kind === 'Scalar' ? last.value : null;
}

function importsOf(mod) {
  const map = new Map();
  for (const imp of mod.imports) {
    const name = importName(imp);
    if (name !== null && !map.has(name)) map.set(name, imp.path);
  }
  return map;
}

// Every Var name inside a term (a pattern's variables, Ref heads included).
function collectVarNames(node, set) {
  if (node === null || typeof node !== 'object') return;
  if (Array.isArray(node)) {
    for (const item of node) collectVarNames(item, set);
    return;
  }
  if (node.kind === 'Var') set.add(node.name);
  for (const value of Object.values(node)) collectVarNames(value, set);
}

function isAssignCall(node) {
  return node.kind === 'Call' && (node.infix === ':=' || node.fn?.head?.name === 'assign');
}

// The names declared in a body: `:=` left sides and `some` variables, wherever they appear in it.
function collectDeclared(body, base) {
  const set = new Set(base);
  const scan = (node) => {
    if (node === null || typeof node !== 'object') return;
    if (Array.isArray(node)) {
      for (const item of node) scan(item);
      return;
    }
    if (isAssignCall(node) && node.args.length > 0) collectVarNames(node.args[0], set);
    if (node.kind === 'Some') for (const v of node.vars) if (v.kind === 'Var') set.add(v.name);
    if (node.kind === 'SomeIn') {
      collectVarNames(node.key, set);
      collectVarNames(node.value, set);
    }
    for (const value of Object.values(node)) scan(value);
  };
  scan(body);
  return set;
}

function withDeclared(ctx, declared) {
  return { ...ctx, declared };
}

function resolveVar(node, ctx) {
  const name = node.name;
  if (ctx.declared.has(name) || name === 'data' || name === 'input') return node;
  // A name in the query is a variable, never a rule: the query has no package to resolve it against,
  // so a variable that happens to share a package's name stays a variable.
  if (ctx.query === true) return node;
  const imp = ctx.imports.get(name);
  if (imp !== undefined) {
    return { kind: 'Ref', head: imp.head, path: [...imp.path], text: node.text };
  }
  const values = [...ctx.pkgValues, name];
  if (treeNodeAt(ctx.tree, values) !== undefined) return dataRef(values, node.text);
  return node;
}

// Rewrites a Ref's head in place (import splice or package resolution); returns the node.
function resolveRef(node, ctx) {
  const resolvedPath = node.path.map((term) => resolveNode(term, ctx));
  const head = node.head;
  if (head.kind !== 'Var') {
    node.head = resolveNode(head, ctx);
    node.path = resolvedPath;
    return node;
  }
  const name = head.name;
  if (name === 'data' || name === 'input' || ctx.declared.has(name) || ctx.query === true) {
    node.path = resolvedPath;
    return node;
  }
  const imp = ctx.imports.get(name);
  if (imp !== undefined) {
    node.head = imp.head;
    node.path = [...imp.path, ...resolvedPath];
    return node;
  }
  const values = [...ctx.pkgValues, name];
  if (treeNodeAt(ctx.tree, values) !== undefined) {
    node.head = varTerm('data');
    node.path = [...values.map(scalarTerm), ...resolvedPath];
    return node;
  }
  node.path = resolvedPath;
  return node;
}

// The dotted name of a call's fn as written ('object' + 'get' is 'object.get'), or null.
export function dottedName(fn) {
  if (fn === null || fn.kind !== 'Ref' || fn.head.kind !== 'Var') return null;
  const parts = [fn.head.name];
  for (const seg of fn.path) {
    if (seg.kind !== 'Scalar' || typeof seg.value !== 'string') return null;
    parts.push(seg.value);
  }
  return parts.join('.');
}

// {kind: 'function', path} when a resolved data Ref names a function rule set, else null.
function functionTargetOf(ref, ctx) {
  if (ref.head.kind !== 'Var' || ref.head.name !== 'data') return null;
  const values = [];
  for (const seg of ref.path) {
    if (seg.kind !== 'Scalar') return null;
    values.push(seg.value);
  }
  const node = treeNodeAt(ctx.tree, values);
  if (node !== undefined && node.rules !== null && node.rules.kind === 'function') {
    return { kind: 'function', path: values };
  }
  return null;
}

function resolveCall(node, ctx) {
  const fn = node.fn;
  const dotted = fn !== null && fn !== undefined ? dottedName(fn) : null;
  node.args = node.args.map((arg) => resolveNode(arg, ctx));
  if (fn !== null && fn !== undefined) node.fn = resolveNode(fn, ctx);
  if (node.target !== null || node.fn === null || node.fn === undefined) return node;
  if (node.fn.kind === 'Ref') {
    const target = functionTargetOf(node.fn, ctx);
    if (target !== null) {
      node.target = target;
      return node;
    }
    // A fn the tree claimed (now a data/input Ref) is no builtin, whatever its written name was.
    if (node.fn.head.kind === 'Var' && (node.fn.head.name === 'data' || node.fn.head.name === 'input')) {
      return node;
    }
  }
  if (dotted !== null && catalogueEntry(dotted) !== undefined) {
    node.target = { kind: 'builtin', name: dotted };
  }
  return node;
}

// A `some x in xs` / `every x in xs` node: the domain resolves outside, the key/value patterns
// declare their variables for the key, value and body.
function resolveScoped(node, ctx) {
  if (node.domain !== null && node.domain !== undefined) {
    node.domain = resolveNode(node.domain, ctx);
  }
  const declared = new Set(ctx.declared);
  collectVarNames(node.key, declared);
  collectVarNames(node.value, declared);
  const inner = withDeclared(ctx, node.body ? collectDeclared(node.body, declared) : declared);
  if (node.key !== null && node.key !== undefined) node.key = resolveNode(node.key, inner);
  if (node.value !== null && node.value !== undefined) node.value = resolveNode(node.value, inner);
  if (node.body) resolveBody(node.body, inner);
  return node;
}

function resolveCompr(node, ctx) {
  const inner = withDeclared(ctx, collectDeclared(node.body, ctx.declared));
  if (node.term !== undefined && node.term !== null) node.term = resolveNode(node.term, inner);
  if (node.key !== undefined && node.key !== null) node.key = resolveNode(node.key, inner);
  if (node.value !== undefined && node.value !== null) node.value = resolveNode(node.value, inner);
  resolveBody(node.body, inner);
  return node;
}

const GENERIC_FIELDS = ['term', 'domain', 'key', 'value', 'body', 'left', 'right'];

function resolveGeneric(node, ctx) {
  for (const field of GENERIC_FIELDS) {
    const value = node[field];
    if (value === null || value === undefined) continue;
    if (Array.isArray(value)) {
      for (let i = 0; i < value.length; i++) value[i] = resolveNode(value[i], ctx);
    } else if (typeof value === 'object') {
      node[field] = resolveNode(value, ctx);
    }
  }
  return node;
}

function resolveExpr(node, ctx) {
  node.term = resolveNode(node.term, ctx);
  if (Array.isArray(node.with)) {
    for (const mod of node.with) mod.value = resolveNode(mod.value, ctx);
  }
  return node;
}

function resolveNode(node, ctx) {
  if (node === null || typeof node !== 'object') return node;
  switch (node.kind) {
    case 'Scalar':
    case 'Some':
      return node;
    case 'Var':
      return resolveVar(node, ctx);
    case 'Ref':
      return resolveRef(node, ctx);
    case 'Call':
      return resolveCall(node, ctx);
    case 'ArrayTerm':
    case 'SetTerm':
      node.items = node.items.map((item) => resolveNode(item, ctx));
      return node;
    case 'ObjectTerm':
      node.entries = node.entries.map(([k, v]) => [resolveNode(k, ctx), resolveNode(v, ctx)]);
      return node;
    case 'ArrayCompr':
    case 'SetCompr':
    case 'ObjectCompr':
      return resolveCompr(node, ctx);
    case 'Template':
      node.parts = node.parts.map((part) => (typeof part === 'string' ? part : resolveNode(part, ctx)));
      return node;
    case 'Expr':
      return resolveExpr(node, ctx);
    case 'SomeIn':
    case 'Every':
      return resolveScoped(node, ctx);
    case 'And':
    case 'Or':
      resolveBody(node.left, ctx);
      resolveBody(node.right, ctx);
      return node;
    default:
      return resolveGeneric(node, ctx);
  }
}

function resolveBody(body, ctx) {
  for (let i = 0; i < body.length; i++) body[i] = resolveNode(body[i], ctx);
}

function resolveRule(rule, ctx) {
  const base = new Set();
  if (rule.args !== null) for (const arg of rule.args) collectVarNames(arg, base);
  const inner = withDeclared(ctx, collectDeclared(rule.body, base));
  if (rule.args !== null) {
    for (let i = 0; i < rule.args.length; i++) rule.args[i] = resolveNode(rule.args[i], inner);
  }
  if (rule.key !== null) rule.key = resolveNode(rule.key, inner);
  if (rule.value !== null) rule.value = resolveNode(rule.value, inner);
  resolveBody(rule.body, inner);
  if (rule.else !== null) resolveRule(rule.else, ctx);
}

/** Resolves every rule of every module in `program`, then the query body, against program.tree. */
export function resolveProgram(program) {
  for (const mod of program.modules) {
    const ctx = {
      tree: program.tree,
      pkgValues: packagePathOf(mod),
      imports: importsOf(mod),
      declared: new Set(),
    };
    for (const rule of mod.rules) resolveRule(rule, ctx);
  }
  const queryCtx = {
    tree: program.tree,
    pkgValues: [],
    imports: new Map(),
    declared: collectDeclared(program.query, new Set()),
    query: true,
  };
  resolveBody(program.query, queryCtx);
}
