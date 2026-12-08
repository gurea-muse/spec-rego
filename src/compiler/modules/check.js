// L004-modules, check: the module-level compile error of a call that resolved to nothing (DESIGN.md
// "Leaves", the L004 row: "calls resolved to builtins and functions, the module-level compile errors").
// A plain call whose target stayed null names no builtin of the catalogue and no function of the tree:
// OPA reports it at compile time, for module rules and the query alike, whether or not it would ever be
// evaluated, as a rego_type_error `undefined function <name>` (the name as written, or the resolved
// data / input ref for a call through one).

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

function walk(root) {
  const stack = [root];
  while (stack.length > 0) {
    const node = stack.pop();
    if (node === null || typeof node !== 'object') continue;
    if (!Array.isArray(node) && node.kind === 'Call') checkCall(node);
    const values = Array.isArray(node) ? node : Object.values(node);
    for (const value of values) stack.push(value);
  }
}

/** Throws the first undefined-function error among the program's module rules, then its query. */
export function checkProgram(program) {
  for (const mod of program.modules) {
    for (const rule of mod.rules) walk(rule);
  }
  walk(program.query);
}
