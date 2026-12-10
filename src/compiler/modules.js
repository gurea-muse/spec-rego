// L004-modules: Modules into a program: packages, the rule tree, rule names resolved to their refs, calls resolved to
// builtins and functions, the module-level compile errors. Its row is in DESIGN.md "Leaves". The checks run in the
// order OPA's compiler reports them: the shadowing and structural checks, the recursion check, the argument kinds
// (with a surviving shadow-name candidate interleaved by location), the undefined references, then the query's calls.

import { defineStage } from '../core/registry.js';
import { buildTree, checkRecursion, treeNodeAt } from './modules/tree.js';
import { resolveProgram } from './modules/resolve.js';
import { checkCallsEarly, checkCallsTypes, checkQueryCalls } from './modules/check.js';
import { checkModuleRefs } from './modules/refcheck.js';

export { treeNodeAt };

import { catalogueEntry } from '../core/catalogue.js';
import { CODES, regoError } from '../core/errors.js';
import { termVars } from '../core/eval.js';
import { formatPath, formatRef } from './modules/tree.js';

const fileOrder = (modules) => modules.map((mod, i) => [mod, `module-${i}.rego`])
  .sort((a, b) => (a[1] < b[1] ? -1 : 1)).map(([mod]) => mod);
const callName = (t) => (t?.kind === 'Call' ? t.target?.name ?? (t.fn?.head?.name) : null);
const assignOf = (lit) => (lit.kind === 'Expr' && callName(lit.term) === 'assign' ? lit.term : null);
const display = (n) => (n.startsWith('_$') ? '_' : n);

function assignKind(t) {
  if (t.kind === 'Scalar') return t.value === null ? 'null' : typeof t.value === 'object' ? 'number' : typeof t.value;
  return { Ref: 'ref', Call: 'call', ArrayTerm: 'array', ObjectTerm: 'object', SetTerm: 'set' }[t.kind] ?? 'ref';
}

// One body's declaration errors, in source order: a `:=` target already assigned, referenced
// above (its own right side included), a function argument, input/data in a rule, or no variable.
function docHeads(t, out = new Set()) {
  if (t === null || typeof t !== 'object') return out;
  if (t.kind === 'Ref' && t.path.length > 0 && t.head?.kind === 'Var') out.add(t.head.name);
  for (const v of Object.values(t)) { if (Array.isArray(v)) v.forEach((x) => docHeads(x, out)); else docHeads(v, out); }
  return out;
}
function checkBodyDeclarations(body, rule, args) {
  const seen = new Set();
  const assigned = new Set();
  for (const lit of body) {
    const call = assignOf(lit);
    if (call === null) { termVars(lit, seen); for (const v of docHeads(lit)) seen.add(v); continue; }
    const [lhs, rhs] = call.args;
    if (lhs.kind !== 'Var') throw regoError(CODES.compile, `cannot assign to ${assignKind(lhs)}`);
    const n = lhs.name;
    if (rule && (n === 'input' || n === 'data')) {
      throw regoError(CODES.compile, `variables must not shadow ${n} (use a different variable name)`);
    }
    if (args.has(n)) throw regoError(CODES.compile, `arg ${display(n)} redeclared`);
    if (assigned.has(n)) throw regoError(CODES.compile, `var ${display(n)} assigned above`);
    const rhsVars = termVars(rhs);
    if (seen.has(n) || rhsVars.has(n) || docHeads(rhs).has(n)) throw regoError(CODES.compile, `var ${display(n)} referenced above`);
    assigned.add(n);
    for (const v of rhsVars) seen.add(v);
  }
}

function ruleArgs(rule) {
  const out = new Set();
  for (const a of rule.args ?? []) termVars(a, out);
  return out;
}

/** The modules' declaration errors, before the data-path conflicts (OPA's order). */
export function checkModuleDeclarations(modules) {
  for (const mod of fileOrder(modules)) {
    for (const rule of mod.rules) {
      for (let link = rule; link !== null; link = link.else) checkBodyDeclarations(link.body ?? [], true, ruleArgs(link));
    }
  }
}

// --- Safety: the variables no literal can bind ------------------------------------
// A term's inputs (variables it reads) and outputs (a ref's variable segments). Only the
// plain forms are read; a body holding any other construct is left to its own leaf.
function plainTerm(t) {
  if (t === null || t === undefined) return true;
  if (t.kind === 'Scalar' || t.kind === 'Var') return true;
  if (t.kind === 'Ref') return plainTerm(t.head) && t.path.every(plainTerm);
  if (t.kind === 'Call') return t.args.every(plainTerm);
  return false;
}
function termIO(t, docs) {
  const io = { inputs: new Set(), outputs: new Set() };
  const merge = (o) => { for (const v of o.inputs) io.inputs.add(v); for (const v of o.outputs) io.outputs.add(v); };
  if (t === null || t === undefined || t.kind === 'Scalar') return io;
  if (t.kind === 'Var') { io.inputs.add(t.name); return io; }
  if (t.kind === 'Call') { for (const a of t.args) merge(termIO(a, docs)); return io; }
  if (!(t.head.kind === 'Var' && docs.has(t.head.name))) merge(termIO(t.head, docs));
  for (const seg of t.path) {
    if (seg.kind === 'Var') io.outputs.add(seg.name);
    else merge(termIO(seg, docs));
  }
  return io;
}
function callArity(t, tree) {
  if (t.target?.kind === 'builtin') return catalogueEntry(t.target.name)?.arity ?? null;
  if (t.target?.kind === 'function') {
    const node = treeNodeAt(tree, t.target.path);
    const first = node?.rules?.rules[0] ?? node?.rules?.default;
    return first?.args?.length ?? null;
  }
  return null;
}
function callIO(t, bound, docs, tree) {
    const arity = callArity(t, tree);
    const hasOut = arity !== null && t.args.length === arity + 1;
    const io = termIO({ kind: 'Call', args: hasOut ? t.args.slice(0, -1) : t.args }, docs);
    const out = hasOut ? t.args[t.args.length - 1] : null;
    if (out?.kind === 'Var' && !bound.has(out.name)) io.outputs.add(out.name);
    else if (out !== null) { const o = termIO(out, docs); for (const v of o.inputs) io.inputs.add(v); for (const v of o.outputs) io.outputs.add(v); }
    return io;
}
function literalIO(lit, bound, docs, tree) {
  const t = lit.term;
  const name = callName(t);
  if (name !== 'assign' && name !== 'eq' && t.kind === 'Call') return callIO(t, bound, docs, tree);
  if (name === 'assign') {
    const io = termIO(t.args[1], docs);
    if (t.args[0].kind === 'Var') io.outputs.add(t.args[0].name);
    return io;
  }
  if (name !== 'eq') return termIO(t, docs);
  const [a, b] = t.args;
  const free = (x) => x.kind === 'Var' && !bound.has(x.name);
  if (free(a) && free(b)) return { inputs: new Set([a.name, b.name]), outputs: new Set() };
  if (free(a) || free(b)) {
    const io = termIO(free(a) ? b : a, docs);
    io.outputs.add(free(a) ? a.name : b.name);
    return io;
  }
  const io = termIO(a, docs);
  const o = termIO(b, docs);
  for (const v of o.inputs) io.inputs.add(v);
  for (const v of o.outputs) io.outputs.add(v);
  return io;
}
// The unsafe variables of a plain body over `bound`, in the order they are written, or null
// when the body holds a construct this reading does not cover. A `:=` target is bound by its
// declaration even when its right side is unsafe, as OPA reports only the right side's variable.
function unsafeOf(body, bound, tree) {
  if (body.some((l) => l.kind !== 'Expr' || l.negated || (l.with ?? []).length > 0 || !plainTerm(l.term))) return null;
  const docs = new Set(['data', 'input']);
  for (const lit of body) {
    const c = assignOf(lit);
    if (c !== null && c.args[0].kind === 'Var') { bound.add(c.args[0].name); docs.delete(c.args[0].name); }
  }
  const left = new Set(body.keys());
  let moved = true;
  while (moved) {
    moved = false;
    for (const i of [...left]) {
      const io = literalIO(body[i], bound, docs, tree);
      if ([...io.inputs].every((v) => bound.has(v))) {
        for (const v of io.outputs) bound.add(v);
        left.delete(i);
        moved = true;
      }
    }
  }
  const unsafe = [];
  for (const i of left) {
    const io = literalIO(body[i], bound, docs, tree);
    for (const v of io.inputs) if (!bound.has(v) && !unsafe.includes(v)) unsafe.push(v);
  }
  return unsafe;
}
function throwUnsafe(names) {
  if (names !== null && names.length > 0) throw regoError(CODES.unsafeVar, `var ${display(names[0])} is unsafe`);
}
function checkRuleSafety(rule, tree) {
  for (let link = rule; link !== null; link = link.else) {
    const bound = ruleArgs(link);
    const unsafe = unsafeOf(link.body ?? [], bound, tree);
    if (unsafe === null) continue;
    const head = [link.key, link.value, ...(link.ref.path ?? [])].filter((t) => t !== null && t !== undefined);
    if (!head.every(plainTerm)) { throwUnsafe(unsafe); continue; }
    const docs = new Set(['data', 'input']);
    const outputs = new Set();
    const inputs = [];
    for (const t of [link.value, link.key]) {
      if (t === null || t === undefined) continue;
      const io = termIO(t, docs);
      for (const v of io.outputs) outputs.add(v);
      for (const v of io.inputs) inputs.push(v);
    }
    for (const seg of link.ref.path ?? []) for (const v of termVars(seg)) inputs.push(v);
    const headUnsafe = inputs.filter((v) => !bound.has(v) && !outputs.has(v));
    throwUnsafe(headUnsafe.length > 0 ? headUnsafe : unsafe);
  }
}

// --- Rule conflicts -----------------------------------------------------------------
function conflictName(node, rules) {
  const r = rules[rules.length - 1];
  if (!r.ref.path.some((s) => s.kind !== 'Scalar')) return formatPath(node.path);
  const seg = r.ref.path.find((s) => s.kind !== 'Scalar');
  return `${formatPath(node.path)}[${seg.kind === 'Var' ? display(seg.name) : '_'}]`;
}
function checkRuleConflicts(program) {
  const nodes = [];
  const walk = (n) => { nodes.push(n); for (const c of n.children.values()) walk(c); };
  walk(program.tree);
  for (const node of nodes) {
    if (node.rules === null) continue;
    const all = [...node.rules.rules, ...(node.rules.defaults ?? [])];
    if ((node.rules.defaults ?? []).length > 1) {
      const at = node.rules.defaults.map((r) => `module-${r.module}.rego:${r.line}`).join(', ');
      throw regoError(CODES.type, `multiple default rules ${formatPath(node.path)} found at ${at}`);
    }
    const kinds = new Set(all.map((r) => r.kind));
    const arities = new Set(all.filter((r) => r.kind === 'function').map((r) => r.args?.length ?? 0));
    if (kinds.size > 1 || arities.size > 1) {
      throw regoError(CODES.type, `conflicting rules ${conflictName(node, all)} found`);
    }
    if (node.rules.kind === 'object' || all.some((r) => r.ref.path.some((x) => x.kind !== 'Scalar'))) continue;
    for (const child of node.children.values()) {
      const under = [];
      const collect = (n) => { if (n.rules !== null) under.push(n); for (const c of n.children.values()) collect(c); };
      collect(child);
      if (under.length > 0) {
        const lines = under.map((n) => {
          const r = [...n.rules.rules, ...(n.rules.defaults ?? [])][0];
          return `  rule ${formatPath(n.path)} at module-${r.module}.rego:${r.line}`;
        });
        throw regoError(CODES.type, `rule ${formatPath(node.path)} conflicts with:\n${lines.join('\n')}`);
      }
    }
  }
}


// A data ref with variable segments that can name the rule itself: in a body OPA calls it
// recursive, in a head may-be-recursive with the bindings that would close the cycle. Only
// variables nothing else in the rule touches are read (a bound variable may name elsewhere).
function dataRefs(t, out = []) {
  if (t === null || typeof t !== 'object') return out;
  if (t.kind === 'Ref' && t.path.length > 0 && t.head?.kind === 'Var' && t.head.name === 'data') out.push(t);
  for (const v of Object.values(t)) { if (Array.isArray(v)) v.forEach((x) => dataRefs(x, out)); else dataRefs(v, out); }
  return out;
}
function checkVarRecursion(program) {
  for (const mod of fileOrder(program.modules)) {
    for (const rule of mod.rules) {
      const path = [...mod.package.path.map((s) => s.value), rule.ref.head.name];
      for (const s of rule.ref.path) { if (s.kind !== 'Scalar') break; path.push(s.value); }
      const nested = rule.ref.path.find((s) => s.kind === 'Var');
      const self = formatPath(path) + (nested ? `[${display(nested.name)}]` : '');
      const bodyVars = termVars(rule.body ?? []);
      const spots = [[rule.body ?? [], false], [[rule.key, rule.value], true]];
      for (const [roots, head] of spots) {
        for (const ref of roots.flatMap((r) => dataRefs(r))) {
          const vars = ref.path.filter((s) => s.kind === 'Var');
          if (vars.length === 0 || vars.some((s) => head ? bodyVars.has(s.name) : false)) continue;
          const n = Math.min(ref.path.length, path.length);
          const hits = ref.path.slice(0, n).every((s, i) => s.kind === 'Var' || (s.kind === 'Scalar' && s.value === path[i]));
          if (!hits || ref.path.slice(0, n).some((s) => s.kind !== 'Var' && s.kind !== 'Scalar')) continue;
          if (!head && vars.some((s) => (rule.body ?? []).some((l) => termVars(l).has(s.name) && !dataRefs(l).includes(ref)))) continue;
          if (!head) throw regoError(CODES.recursion, `rule ${self} is recursive: ${self} -> ${self}`);
          const shown = { ...ref, path: ref.path.slice(0, n) };
          const conds = shown.path.map((s, i) => (s.kind === 'Var' ? `${display(s.name)} is ${JSON.stringify(path[i])}` : null)).filter(Boolean);
          throw regoError(CODES.recursion,
            `rule ${self} may be recursive: ${self} -> ${self} (${formatRef(shown)} refers to ${self} if ${conds.join(' and ')})`);
        }
      }
    }
  }
}

function modulesStage(program) {
  program.tree = buildTree(program.modules);
  resolveProgram(program);
  checkRuleConflicts(program);
  const shadow = checkCallsEarly(program);
  for (const mod of fileOrder(program.modules)) for (const rule of mod.rules) checkRuleSafety(rule, program.tree);
  checkVarRecursion(program);
  checkRecursion(program);
  checkCallsTypes(program, shadow);
  checkModuleRefs(program);
  checkBodyDeclarations(program.query, false, new Set());
  checkQueryCalls(program, () => throwUnsafe(unsafeOf(program.query, new Set(), program.tree)));
}

defineStage('modules', modulesStage);
