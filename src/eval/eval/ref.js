// L005-eval, ref: evaluating a Ref: `data` walks the data document (data.js), `input` and any other head walk
// the value they name, a non-variable head walks each of its values.

import { evaluate } from '../../core/eval.js';
import { walkData, walkValue } from './data.js';

/** The [value, env] pairs of the Ref `node` under `env`. */
export function* evaluateRef(node, env) {
  const head = node.head;
  if (head.kind === 'Var') {
    const declared = env.lookup(head.name);
    if (declared !== undefined) {
      yield* walkValue(declared, node.path, 0, env);
      return;
    }
    if (head.name === 'data') {
      const tree = env.ctx.program ? env.ctx.program.tree : null;
      yield* walkData(tree ?? null, env.ctx.data, node.path, 0, env);
      return;
    }
    if (head.name === 'input') {
      if (env.ctx.input !== undefined) yield* walkValue(env.ctx.input, node.path, 0, env);
      return;
    }
    return;
  }
  for (const [value, e] of evaluate(head, env)) yield* walkValue(value, node.path, 0, e);
}
