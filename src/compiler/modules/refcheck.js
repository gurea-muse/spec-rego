// L004-modules, refcheck: OPA v1.23.0's undefined-reference errors (`undefined ref: <ref as written>`,
// `function <ref> used as reference, not called`). A data ref is walked statically through the rule tree
// (a step off it is unchecked base data), then through the shapes rules can produce; an undecidable step
// ends the proof. Scalar variables, builtin segments and non-string package steps are void too.
import { catalogueEntry } from '../../core/catalogue.js';
import { CODES, regoError } from '../../core/errors.js';
import { bodyVars, declaredOf } from './checktypes.js';
import { childKey, formatRef, ruleEdges, ruleSetAt, treeNodeAt, walkTermNodes } from './tree.js';
const ANY = { k: 'any' }; const VOID = { k: 'void' }; const FUNCTION = { k: 'function' };
const fileName = (index) => `module-${index}.rego`;
function scalarKind(value) {
  if (value === null) return 'null';
  if (typeof value === 'boolean') return 'boolean';
  if (typeof value === 'string') return 'string';
  return 'number';
}
function typeSig(type) {
  switch (type.k) {
    case 'scalar': return `s:${type.kind}`;
    case 'array': return type.elems !== null ? `a[${type.elems.map(typeSig).join(',')}]` : `a<${typeSig(type.elem)}>`;
    case 'object': return type.entries !== null ? `o{${[...type.entries].map(([k, v]) => `${k}:${typeSig(v)}`).sort().join(',')}}` : 'o<>';
    case 'set': return `t<${typeSig(type.elem)}>`;
    default: return type.k;
  }
}
function unionOf(types) {
  const seen = new Map();
  for (const type of types) {
    if (type === VOID) continue;
    if (type === ANY) return ANY;
    const members = type.k === 'union' ? type.of : [type];
    for (const member of members) {
      if (member === ANY) return ANY;
      seen.set(typeSig(member), member);
    }
  }
  const parts = [...seen.values()];
  return parts.length === 0 ? ANY : parts.length === 1 ? parts[0] : { k: 'union', of: parts };
}
function convertDeclType(decl) {
  switch (decl.kind) {
    case 'any': return decl.of.length === 0 ? ANY : unionOf(decl.of.map(convertDeclType));
    case 'array': return decl.static !== null && decl.static !== undefined
      ? { k: 'array', elems: decl.static.map(convertDeclType) }
      : { k: 'array', elems: null, elem: decl.dynamic ? convertDeclType(decl.dynamic) : ANY };
    case 'set': return { k: 'set', elem: convertDeclType(decl.of) };
    case 'object': {
      if (decl.static === null || decl.static === undefined) return { k: 'object', entries: null };
      return { k: 'object', entries: new Map(decl.static.map((f) => [childKey(f.key), convertDeclType(f.value)])) };
    }
    default: return { k: 'scalar', kind: decl.kind };
  }
}
const varType = (t, ctx) => { const k = [...(ctx.vars?.get(t.name) ?? [])][0];
  return ['null', 'boolean', 'number', 'string'].includes(k) ? { k: 'scalar', kind: k } : ANY; };
function typeOfTerm(term, ctx) {
  switch (term?.kind) {
    case 'Scalar': return { k: 'scalar', kind: scalarKind(term.value) };
    case 'ArrayTerm': return { k: 'array', elems: term.items.map((item) => typeOfTerm(item, ctx)) };
    case 'SetTerm': return { k: 'set', elem: unionOf(term.items.map((item) => typeOfTerm(item, ctx))) };
    case 'ObjectTerm': {
      const entries = new Map();
      for (const [key, value] of term.entries) {
        if (key.kind !== 'Scalar') return { k: 'object', entries: null };
        entries.set(childKey(key.value), typeOfTerm(value, ctx));
      }
      return { k: 'object', entries };
    }
    case 'Var': return varType(term, ctx);
    case 'Ref': return typeOfRef(term, ctx);
    case 'Call': {
      const target = term.target;
      if (target === null || target === undefined) return ANY;
      if (target.kind === 'function') {
        const node = treeNodeAt(ctx.tree, target.path);
        return node !== undefined && node.rules !== null ? typeOfRuleSet(node.rules, ctx) : ANY;
      }
      if (target.kind === 'builtin') {
        const entry = catalogueEntry(target.name);
        return entry === undefined ? ANY : convertDeclType(entry.decl.result);
      }
      return ANY;
    }
    default: return ANY;
  }
}
function hasNestedPath(rule) {
  let n = 0;
  while (n < rule.ref.path.length && rule.ref.path[n].kind === 'Scalar') n += 1;
  return n < rule.ref.path.length;
}
// One rule set's value type: definitions, else links and default unioned; a set of its keys.
function typeOfRuleSet(ruleSet, ctx) {
  const memo = ctx.types.get(ruleSet);
  if (memo !== undefined) return memo;
  if (ctx.visiting.has(ruleSet)) return ANY;
  ctx.visiting.add(ruleSet);
  let type;
  if (ruleSet.kind === 'function') type = FUNCTION;
  else if (ruleSet.rules.some(hasNestedPath)) type = { k: 'object', entries: null };
  else if (ruleSet.kind === 'set') type = { k: 'set', elem: unionOf(ruleSet.rules.map((rule) => typeOfTerm(rule.key, ctx))) };
  else if (ruleSet.kind === 'object') type = { k: 'object', entries: null };
  else {
    const parts = [];
    const links = [...ruleSet.rules];
    if (ruleSet.default !== null) links.push(ruleSet.default);
    for (const first of links) {
      for (let rule = first; rule !== null; rule = rule.else) {
        const inner = { ...ctx, vars: bodyVars(rule.body ?? [], new Map(), ctx.tree) };
        parts.push(rule.value === null || rule.value === undefined ? { k: 'scalar', kind: 'boolean' } : typeOfTerm(rule.value, inner));
      }
    }
    type = unionOf(parts);
  }
  ctx.visiting.delete(ruleSet);
  ctx.types.set(ruleSet, type);
  return type;
}
function segmentKind(seg, ctx) {
  if (seg.kind === 'Scalar') return scalarKind(seg.value);
  if (seg.kind === 'Var') return null;
  const type = typeOfTerm(seg, ctx);
  return type.k === 'scalar' ? type.kind : undefined;
}
function allowsKind(type, kind) {
  if (type === ANY || (type.k === 'scalar' && type.kind === kind)) return true;
  return type.k === 'union' && type.of.some((member) => allowsKind(member, kind));
}
function stepType(type, seg, ctx) {
  if (type === ANY || type === VOID) return type;
  if (type.k === 'union') {
    const parts = [];
    for (const member of type.of) {
      const next = stepType(member, seg, ctx);
      if (next !== VOID) parts.push(next);
    }
    return parts.length === 0 ? VOID : unionOf(parts);
  }
  if (type.k === 'function') return ANY;
  if (type.k === 'scalar') return VOID;
  const kind = segmentKind(seg, ctx);
  if (type.k === 'array') return stepArray(type, seg, kind);
  if (type.k === 'object') return stepObject(type, seg, kind);
  if (type.k === 'set') return stepSet(type, seg, kind);
  return ANY;
}
function stepArray(type, seg, kind) {
  if (kind === null) return type.elems !== null ? unionOf(type.elems) : type.elem;
  if (kind === undefined) return ANY;
  if (kind !== 'number') return VOID;
  if (type.elems === null) return type.elem;
  if (seg.kind !== 'Scalar') return unionOf(type.elems);
  const index = /^-?\d+$/.test(seg.value.text) ? Number(seg.value.text) : -1;
  return index >= 0 && index < type.elems.length ? type.elems[index] : VOID;
}
function stepObject(type, seg, kind) {
  if (type.entries === null || kind === undefined) return ANY;
  if (kind === null) return unionOf([...type.entries.values()]);
  if (seg.kind !== 'Scalar') return ANY;
  const hit = type.entries.get(childKey(seg.value));
  return hit === undefined ? VOID : hit;
}
function stepSet(type, seg, kind) {
  if (kind === null) return type.elem;
  if (kind === undefined) return ANY;
  return allowsKind(type.elem, kind) ? type.elem : VOID;
}
function subtreeRules(node) {
  const stack = [node];
  while (stack.length > 0) {
    const n = stack.pop();
    if (n.rules !== null) return true;
    for (const c of n.children.values()) stack.push(c);
  }
  return false;
}
function walkRules(ref, node, i, ctx, refuse) {
  if (node.rules.kind === 'function') {
    if (refuse) throw regoError(CODES.type, `function ${formatRef(ref)} used as reference, not called`);
    return ANY;
  }
  let type = typeOfRuleSet(node.rules, ctx);
  for (; i < ref.path.length; i++) {
    type = stepType(type, ref.path[i], ctx);
    if (type === VOID && refuse) throw regoError(CODES.type, `undefined ref: ${formatRef(ref)}`);
    if (type === VOID || type === ANY) return ANY;
  }
  return refuse ? ANY : type;
}
// A non-string step into a concrete `data`/package is void; a non-scalar step ends the walk.
function voidStep(ref, seg, node, i, ctx, refuse) {
  const kinds = seg.kind === 'Var' ? ctx.vars?.get(seg.name) : null;
  const bad = seg.kind !== 'Scalar'
    ? kinds && !kinds.has('string') && node && subtreeRules(node)
    : typeof seg.value !== 'string' && (i === 0 || (i === 1 && node && subtreeRules(node)));
  if (refuse && ctx.concrete && bad) throw regoError(CODES.type, `undefined ref: ${formatRef(ref)}`);
  return seg.kind !== 'Scalar';
}
function walkRef(ref, ctx, refuse) {
  let node = ctx.tree; let i = 0;
  for (;;) {
    if (node?.rules) return walkRules(ref, node, i, ctx, refuse);
    if (i >= ref.path.length) return ANY;
    const seg = ref.path[i];
    if (voidStep(ref, seg, node, i, ctx, refuse)) return ANY;
    if (node === undefined || node === null) return ANY;
    node = node.children.get(childKey(seg.value));
    i += 1;
  }
}
const typeOfRef = (ref, ctx) => (ref.head?.kind === 'Var' && ref.head.name === 'data' ? walkRef(ref, ctx, false) : ANY);
const checkRef = (ref, ctx) => walkRef(ref, ctx, true);
function walkForRefs(root, ctx) {
  walkTermNodes(root, (term, stack) => {
    if (term.kind === 'Ref') { pushRef(stack, term, ctx); return false; }
    if (term.kind === 'Call') { pushCall(stack, term); return false; }
    if (term.kind === 'Expr') { pushExpr(stack, term, ctx); return false; }
    return true;
  });
}
function checkPlainRef(term, ctx) {
  for (const seg of term.path) {
    if (seg.kind === 'Var' && catalogueEntry(seg.name) !== undefined && !ctx.declared?.has(seg.name)) {
      throw regoError(CODES.type, `undefined ref: ${formatRef(term)}`);
    }
  }
  const headKinds = term.head?.kind === 'Var' ? ctx.vars?.get(term.head.name) : null;
  if (headKinds && term.path.length > 0 && [...headKinds].every((k) => ['null', 'boolean', 'number', 'string'].includes(k))) {
    throw regoError(CODES.type, `undefined ref: ${formatRef(term)}`);
  }
  if (term.head?.kind === 'Var' && term.head.name === 'data' && !ctx.declared?.has('data')) checkRef(term, ctx);
}
function pushRef(stack, term, ctx) {
  checkPlainRef(term, ctx);
  if (term.head !== null && typeof term.head === 'object' && term.head.kind !== 'Var') stack.push(term.head);
  for (let i = term.path.length - 1; i >= 0; i--) stack.push(term.path[i]);
}
function pushCall(stack, term) {
  if (term.fn?.kind === 'Ref') {
    for (let i = term.fn.path.length - 1; i >= 0; i--) stack.push(term.fn.path[i]);
  } else if (term.fn !== null && term.fn !== undefined) stack.push(term.fn);
  for (let i = term.args.length - 1; i >= 0; i--) stack.push(term.args[i]);
}
function pushExpr(stack, term, ctx) {
  stack.push(term.term);
  for (const w of term.with ?? []) {
    stack.push(w.target);
    // A `with` value that names a function (`with f as g`) is a replacement, not a read.
    if (w.value?.kind === 'Ref' && ruleSetAt(ctx.tree, w.value)?.rules.kind === 'function') {
      for (let i = w.value.path.length - 1; i >= 0; i--) stack.push(w.value.path[i]);
    } else if (w.value !== null && w.value !== undefined) stack.push(w.value);
  }
}
function makeCtx(program) {
  let anyRules = false;
  const stack = [program.tree];
  while (stack.length > 0) {
    const node = stack.pop();
    if (node.rules !== null) anyRules = true;
    for (const child of node.children.values()) stack.push(child);
  }
  return { tree: program.tree, types: new Map(), visiting: new Set(), anyRules, concrete: false, processed: new Set() };
}
function checkRuleRefs(rule, ctx) {
  for (let link = rule; link !== null; link = link.else) {
    ctx.vars = bodyVars(link.body ?? [], new Map(), ctx.tree);
    ctx.declared = declaredOf(link.body ?? [], (link.args ?? []).filter((a) => a.kind === 'Var').map((a) => a.name));
    for (const part of [link.ref.path, link.args ?? [], link.key, link.value, link.body ?? []]) {
      if (part !== null && part !== undefined) walkForRefs(part, ctx);
    }
  }
}
// Rules in file-name/source order, named sets first; `data` turns concrete after the first.
function processRule(rule, program, ctx) {
  if (ctx.processed.has(rule)) return;
  ctx.processed.add(rule);
  for (const set of ruleEdges(program, rule)) {
    for (const other of set.rules) processRule(other, program, ctx);
  }
  checkRuleRefs(rule, ctx);
  ctx.concrete = true;
}
/** The undefined-reference check of the modules, in file-name order. Needs program.tree. */
export function checkModuleRefs(program) {
  const ctx = makeCtx(program);
  const ordered = program.modules.map((mod, index) => ({ mod, name: fileName(index) }))
    .sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
  for (const { mod } of ordered) {
    for (const rule of mod.rules) processRule(rule, program, ctx);
  }
}
/** The undefined-reference check of the query itself, run after the compile. */
export function checkQueryRefs(program) {
  const ctx = makeCtx(program);
  ctx.concrete = ctx.anyRules;
  ctx.vars = bodyVars(program.query, new Map(), ctx.tree);
  ctx.declared = declaredOf(program.query);
  walkForRefs(program.query, ctx);
}
