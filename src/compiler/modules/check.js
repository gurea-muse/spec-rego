// L004-modules, check: the module-level compile errors (DESIGN.md "Leaves", the L004 row: "calls
// resolved to builtins and functions, the module-level compile errors"), reported in OPA's order:
// modules in file-name order (module-10.rego before module-2.rego, as the tree is built), each
// module's rules in source order, and the query last. In that order, the first of these stands:
//   a rule named `data` or `input` — rego_compile_error `rules must not shadow …` (the tree stage
//     places such a rule like any other; the refusal is this stage's, where it stands in the order);
//   a call in the rule that resolved to nothing — rego_type_error `undefined function <name>` (the
//     name as written, or the resolved data / input ref for a call through one), for module rules
//     and the query alike, whether or not it would ever be evaluated.

import { catalogueEntry } from '../../core/catalogue.js';
import { CODES, regoError } from '../../core/errors.js';
import { dottedName } from './resolve.js';

function checkCall(node) {
  if (node.infix !== null && node.infix !== undefined) return;
  if (node.target !== null && node.target !== undefined) return;
  const fn = node.fn;
  if (fn === null || fn === undefined || fn.kind !== 'Ref' || fn.head === null || fn.head === undefined) return;
  if (fn.head.kind !== 'Var') return;
  const dotted = dottedName(fn);
  if (dotted === null) return;
  if (fn.head.name === 'data' || fn.head.name === 'input' || catalogueEntry(dotted) === undefined) {
    throw regoError(CODES.type, `undefined function ${dotted}`);
  }
}

// A pre-order walk in source order: a node's own call is checked before its children's, and
// children are visited in the order written (an AST node's fields are laid out in source order:
// a call's fn before its args, a rule's ref, args, key, value, body, else). The children go on the
// stack in reverse so they pop in that order; the stack keeps a deeply nested term off the call stack.
function walk(root) {
  const stack = [root];
  while (stack.length > 0) {
    const node = stack.pop();
    if (node === null || typeof node !== 'object') continue;
    if (!Array.isArray(node) && node.kind === 'Call') checkCall(node);
    const values = Array.isArray(node) ? node : Object.values(node);
    for (let i = values.length - 1; i >= 0; i--) stack.push(values[i]);
  }
}

const fileName = (index) => `module-${index}.rego`;

/** Throws the program's first module-level compile error, in OPA's order (see the header). */
export function checkProgram(program) {
  const ordered = program.modules
    .map((mod, index) => ({ mod, name: fileName(index) }))
    .sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
  for (const { mod } of ordered) {
    for (const rule of mod.rules) {
      const name = rule.ref.head.name;
      if (name === 'data' || name === 'input') {
        throw regoError(CODES.compile, `rules must not shadow ${name} (use a different rule name)`);
      }
      walk(rule);
    }
  }
  walk(program.query);
}
