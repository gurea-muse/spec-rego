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

function modulesStage(program) {
  program.tree = buildTree(program.modules);
  resolveProgram(program);
  const shadow = checkCallsEarly(program);
  checkRecursion(program);
  checkCallsTypes(program, shadow);
  checkModuleRefs(program);
  checkQueryCalls(program);
}

defineStage('modules', modulesStage);
