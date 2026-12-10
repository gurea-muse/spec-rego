// L004-modules, tree: the rule tree of a program (DESIGN.md "Rules and documents"). Children are keyed as
// written: a number segment by its text, any other segment by keyOf, so the first spelling of a value stands.

import { CODES, regoError } from '../../core/errors.js';
import { KEYWORDS } from '../../core/syntax.js';
import { equal, isNumber, keyOf } from '../../core/value.js';

/** The Map key of a segment value, as written: a number by its text, anything else by keyOf. */
export function childKey(value) {
  return isNumber(value) ? value.text : keyOf(value);
}

function makeNode(key, path) {
  return { key, path, children: new Map(), rules: null };
}

/** The rule tree node at `path` (an array of key values), or undefined. An empty path is the root. */
export function treeNodeAt(tree, path) {
  if (tree === null || tree === undefined) return undefined;
  let node = tree;
  for (const value of path) {
    const child = node.children.get(childKey(value));
    if (child === undefined) return undefined;
    node = child;
  }
  return node;
}

function ensureNode(root, values) {
  let node = root;
  const path = [];
  for (const value of values) {
    path.push(value);
    const key = childKey(value);
    let child = node.children.get(key);
    if (child === undefined) {
      child = makeNode(value, [...path]);
      node.children.set(key, child);
    }
    node = child;
  }
  return node;
}

/** The values of a module's package path. */
export function packagePathOf(mod) {
  return mod.package.path.map((seg) => seg.value);
}

// A rule's place: its package's path, then its head ref's ground prefix ([rule name] + the Scalar
// segments of ref.path, stopping at the first segment that is not ground).
function placementPath(mod, rule) {
  const values = [...packagePathOf(mod), rule.ref.head.name];
  for (const seg of rule.ref.path) {
    if (seg.kind !== 'Scalar') break;
    values.push(seg.value);
  }
  return values;
}

function placeRule(root, mod, rule) {
  const node = ensureNode(root, placementPath(mod, rule));
  if (node.rules === null) {
    node.rules = { path: node.path, kind: rule.kind, rules: [], default: null, defaults: [] };
  }
  if (rule.default) {
    if (node.rules.default === null) node.rules.default = rule;
    node.rules.defaults.push(rule);
  } else {
    node.rules.rules.push(rule);
  }
}

const IDENT = /^[A-Za-z_][A-Za-z0-9_]*$/;

// The written form of one path segment value, as OPA's messages name a ref: a name-like string is a
// `.name` step, anything else a bracketed step (a number by its text).
function segmentText(value) {
  if (typeof value === 'string') return IDENT.test(value) && !KEYWORDS.includes(value) ? `.${value}` : `[${JSON.stringify(value)}]`;
  if (isNumber(value)) return `[${value.text}]`;
  return `[${JSON.stringify(value)}]`;
}

/** The text of the ref of `values` under `data`, as OPA's messages write it: `data.test.f`, `data.x[0]`. */
export function formatPath(values) {
  return `data${values.map(segmentText).join('')}`;
}

/** The text of a Ref node, as OPA's messages write it: the head's name, then each segment — a
 * name-like string dotted, a number or a variable bracketed, any other term by its source text. */
export function formatRef(ref) {
  let out = ref.head.name;
  for (const seg of ref.path) {
    if (seg.kind === 'Scalar') out += segmentText(seg.value);
    else if (seg.kind === 'Var') out += `[${seg.name.startsWith('_$') ? '_' : seg.name}]`;
    else out += `[${seg.text}]`;
  }
  return out;
}

/** The rule set a ref names exactly — the ref is `data` plus ground segments and its node holds
 * rules — as {rules, values}, or null when the ref names no rule set of the tree. */
export function ruleSetAt(tree, ref) {
  if (ref === null || ref === undefined || ref.kind !== 'Ref') return null;
  if (ref.head.kind !== 'Var' || ref.head.name !== 'data') return null;
  const values = [];
  for (const seg of ref.path) {
    if (seg.kind !== 'Scalar') return null;
    values.push(seg.value);
  }
  const node = treeNodeAt(tree, values);
  if (node === undefined || node.rules === null) return null;
  return { rules: node.rules, values };
}

const fileName = (index) => `module-${index}.rego`;

/** The rule tree of `modules`, taken in file-name order (module-10.rego before module-2.rego). */
export function buildTree(modules) {
  const root = makeNode(null, []);
  const ordered = modules
    .map((mod, index) => ({ mod, name: fileName(index) }))
    .sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
  for (const { mod } of ordered) {
    ensureNode(root, packagePathOf(mod));
    for (const rule of mod.rules) placeRule(root, mod, rule);
  }
  return root;
}

const sameValues = (a, b) => a.length === b.length
  && a.every((value, i) => equal(value, b[i]));

const isPrefixOf = (a, b) => a.length <= b.length
  && a.every((value, i) => equal(value, b[i]));

// The rule sets of a program in first-definition order: modules in file-name order, rules in
// source order, each set named once — the order OPA's own graph walk visits them.
function ruleSetsInOrder(program) {
  const seen = new Set();
  const out = [];
  const ordered = program.modules
    .map((mod, index) => ({ mod, name: fileName(index) }))
    .sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
  for (const { mod } of ordered) {
    for (const rule of mod.rules) {
      const node = treeNodeAt(program.tree, placementPath(mod, rule));
      if (node !== undefined && node.rules !== null && !seen.has(node.rules)) {
        seen.add(node.rules);
        out.push(node.rules);
      }
    }
  }
  return out;
}

// A data ref's ground prefix: the values of its leading Scalar segments.
function groundPrefix(ref) {
  const values = [];
  for (const seg of ref.path) {
    if (seg.kind !== 'Scalar') break;
    values.push(seg.value);
  }
  return values;
}

// A data ref's edges: a bare `data` reads every rule set; a ref whose first step is no ground
// segment (data[x].test.p) names none the graph can see; any other ref touches the sets at,
// under or above its ground prefix.
function addRefEdges(term, sets, out) {
  const prefix = groundPrefix(term);
  if (term.path.length > 0 && prefix.length === 0) return;
  for (const set of sets) {
    if ((isPrefixOf(prefix, set.path) || isPrefixOf(set.path, prefix)) && !out.includes(set)) {
      out.push(set);
    }
  }
}

// A call's edge: the function set it names.
function addCallEdge(term, sets, out) {
  const set = sets.find((candidate) => sameValues(candidate.path, term.target.path));
  if (set !== undefined && !out.includes(set)) out.push(set);
}

// A pre-order walk of a term's own fields over an explicit stack (a deeply nested term stays
// off the call stack), calling `visit` on each node: a visitor that returns false keeps the
// walk out of that node's fields, having pushed what it wants read itself.
export function walkTermNodes(root, visit) {
  const stack = [root];
  while (stack.length > 0) {
    const term = stack.pop();
    if (term === null || typeof term !== 'object') continue;
    if (Array.isArray(term)) {
      for (let i = term.length - 1; i >= 0; i--) stack.push(term[i]);
      continue;
    }
    if (visit(term, stack) === false) continue;
    const keys = Object.keys(term);
    for (let i = keys.length - 1; i >= 0; i--) {
      const key = keys[i];
      if (key === 'text' || key === 'line' || key === 'module' || key === 'target') continue;
      stack.push(term[key]);
    }
  }
}

// One term's rule-set edges, in first-touch order, appended to `out`.
function walkTermEdges(root, sets, out) {
  walkTermNodes(root, (term) => {
    if (term.kind === 'Ref' && term.head?.kind === 'Var' && term.head.name === 'data') addRefEdges(term, sets, out);
    if (term.kind === 'Call' && term.target?.kind === 'function') addCallEdge(term, sets, out);
  });
}

/** The rule sets one rule's terms touch (the edges of checkRecursion), in first-touch order. */
export function ruleEdges(program, rule) {
  const sets = ruleSetsInOrder(program);
  const out = [];
  collectRuleEdges(rule, sets, out);
  return out;
}

// The edges of one rule: its head's segment terms, its arguments, key and value, and its body —
// the same terms for each link of its else chain.
function collectRuleEdges(rule, sets, out) {
  for (let link = rule; link !== null; link = link.else) {
    const roots = [...link.ref.path, ...(link.args ?? [])];
    if (link.key !== null && link.key !== undefined) roots.push(link.key);
    if (link.value !== null && link.value !== undefined) roots.push(link.value);
    if (link.body !== null && link.body !== undefined) roots.push(...link.body);
    for (const root of roots) walkTermEdges(root, sets, out);
  }
}

/** Refuse a program whose rule dependency graph has a cycle, as OPA does at compile time
 * (rego_recursion_error): the first back edge of a depth-first walk in definition order names the
 * cycle, from the rule it closes back to itself. Needs program.tree. */
export function checkRecursion(program) {
  const sets = ruleSetsInOrder(program);
  if (sets.length === 0) return;
  const edges = new Map();
  for (const set of sets) {
    const out = [];
    for (const rule of set.rules) collectRuleEdges(rule, sets, out);
    edges.set(set, out);
  }
  const state = new Map();
  for (const start of sets) {
    if (state.has(start)) continue;
    state.set(start, 1);
    const path = [start];
    const next = [0];
    while (path.length > 0) {
      const node = path[path.length - 1];
      const outs = edges.get(node);
      let descended = false;
      while (next[next.length - 1] < outs.length) {
        const target = outs[next[next.length - 1]];
        next[next.length - 1] += 1;
        const mark = state.get(target);
        if (mark === 1) {
          const cycle = [...path.slice(path.indexOf(target)), target].map((set) => set.path);
          throw regoError(
            CODES.recursion,
            `rule ${formatPath(cycle[0])} is recursive: ${cycle.map(formatPath).join(' -> ')}`,
          );
        }
        if (mark === undefined) {
          state.set(target, 1);
          path.push(target);
          next.push(0);
          descended = true;
          break;
        }
      }
      if (!descended && next[next.length - 1] >= outs.length) {
        state.set(node, 2);
        path.pop();
        next.pop();
      }
    }
  }
}
