// L004-modules, tree: the rule tree of a program (DESIGN.md "Rules and documents"). Children are keyed as
// written: a number segment by its text, any other segment by keyOf, so the first spelling of a value stands.

import { CODES, regoError } from '../../core/errors.js';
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

const fileName = (index) => `module-${index}.rego`;

/** The rule tree of `modules`, taken in file-name order (module-10.rego before module-2.rego). */
export function buildTree(modules) {
  const root = makeNode(null, []);
  const ordered = modules
    .map((mod, index) => ({ mod, name: fileName(index) }))
    .sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
  for (const { mod } of ordered) {
    ensureNode(root, packagePathOf(mod));
    for (const rule of mod.rules) {
      const name = rule.ref.head.name;
      if (name === 'data' || name === 'input') {
        throw regoError(CODES.compile, `rules must not shadow ${name} (use a different rule name)`);
      }
      placeRule(root, mod, rule);
    }
  }
  return root;
}
