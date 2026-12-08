// L004-modules: Modules into a program: packages, the rule tree, rule names resolved to their refs, calls resolved to
// builtins and functions, the module-level compile errors. Its row is in DESIGN.md "Leaves".

import { defineStage } from '../core/registry.js';
import { buildTree, treeNodeAt } from './modules/tree.js';
import { resolveProgram } from './modules/resolve.js';
import { checkProgram } from './modules/check.js';

export { treeNodeAt };

function modulesStage(program) {
  program.tree = buildTree(program.modules);
  resolveProgram(program);
  checkProgram(program);
}

defineStage('modules', modulesStage);
