// L004-modules, tree: the rule tree of a program (DESIGN.md "Rules and documents"). Children are keyed as
// written: a number segment by its text, any other segment by keyOf, so the first spelling of a value stands.

import { isNumber, keyOf } from '../../core/value.js';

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
    node.rules = { path: node.path, kind: rule.kind, rules: [], default: null };
  }
  if (rule.default) {
    if (node.rules.default === null) node.rules.default = rule;
  } else {
    node.rules.rules.push(rule);
  }
}

const IDENT = /^[A-Za-z_][A-Za-z0-9_]*$/;

// The written form of one path segment value, as OPA's messages name a ref: a name-like string is a
// `.name` step, anything else a bracketed step (a number by its text).
function segmentText(value) {
  if (typeof value === 'string') return IDENT.test(value) ? `.${value}` : `[${JSON.stringify(value)}]`;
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
    else if (seg.kind === 'Var') out += `[${seg.name}]`;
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
