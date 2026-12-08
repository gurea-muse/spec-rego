// L003-parser, rules: the module skeleton (`package`, `import`s, the `logic` they enable) and every rule head form
// with `default` and `else` chains (DESIGN.md "The parser", "The AST"). Terms and bodies are read through the
// parser object `p` alone, and this file imports only core, so parser.js can import it without a cycle.

function scalarSeg(tok) {
  return { kind: 'Scalar', value: tok.value, text: tok.text };
}

function readName(p, what) {
  const tok = p.peek();
  if (tok.type !== 'ident' && tok.type !== 'keyword') p.fail(`expected ${what}`);
  return p.next();
}

// The dotted tail of a ref whose first segment is already read: `.name` segments, keywords included.
function readDotted(p, head, path, start) {
  while (p.at('.')) {
    p.next();
    path.push(scalarSeg(readName(p, 'a name after .')));
  }
  return { kind: 'Ref', head, path, text: p.text(start) };
}

function parsePackage(p) {
  const start = p.peek();
  const first = readName(p, 'a package name');
  const head = { kind: 'Var', name: 'data', text: 'data' };
  return readDotted(p, head, [scalarSeg(first)], start);
}

function parseImport(p) {
  const start = p.next();
  const first = readName(p, 'an import path');
  const head = { kind: 'Var', name: first.value, text: first.text };
  const path = readDotted(p, head, [], start);
  let alias = null;
  if (p.accept('as') !== null) {
    const tok = p.peek();
    if (tok.type !== 'ident') p.fail('expected an alias name after as');
    alias = p.next().value;
  }
  return { kind: 'Import', path, alias, text: p.text(start) };
}

function logicOf(imports) {
  const logic = [];
  for (const imp of imports) {
    const dotted = [imp.path.head.name, ...imp.path.path.map((seg) => seg.value)].join('.');
    if (dotted === 'rego.v2') logic.push('and', 'or');
    if (dotted === 'future.keywords.and') logic.push('and');
    if (dotted === 'future.keywords.or') logic.push('or');
  }
  return [...new Set(logic)];
}

function parseArgs(p) {
  p.next();
  const args = [];
  if (p.at(')')) {
    p.next();
    return args;
  }
  args.push(p.parseTerm(0));
  while (p.accept(',') !== null) args.push(p.parseTerm(0));
  p.expect(')');
  return args;
}

// A rule head: a name (a keyword only right before a `.`), then `.name` / `[term]` segments and, once, `(args)`.
function parseHead(p) {
  const start = p.peek();
  if (start.type === 'keyword' && p.peek(1).value !== '.') p.fail('expected a rule name');
  if (start.type !== 'ident' && start.type !== 'keyword') p.fail('expected a rule name');
  const nameTok = p.next();
  if (nameTok.value === 'data' || nameTok.value === 'input') p.fail(`rule name ${nameTok.value} is reserved`);
  const head = { kind: 'Var', name: nameTok.value, text: nameTok.text };
  const path = [];
  let args = null;
  for (;;) {
    if (p.at('.')) {
      p.next();
      path.push(scalarSeg(readName(p, 'a name after .')));
    } else if (p.at('[') && !p.peek().nl) {
      p.next();
      path.push(p.parseTerm(0));
      p.expect(']');
    } else if (p.at('(') && !p.peek().nl && args === null) {
      args = parseArgs(p);
    } else {
      break;
    }
  }
  return { ref: { kind: 'Ref', head, path, text: p.text(start) }, args };
}

function isGround(term) {
  return term.kind === 'Scalar';
}

function kindOf(head, key) {
  if (head.args !== null) return 'function';
  if (key !== null) return 'set';
  const path = head.ref.path;
  if (path.every(isGround)) return 'complete';
  if (path.slice(0, -1).every(isGround)) return 'object';
  return 'ref';
}

function startsLiteral(p) {
  const tok = p.peek();
  if (tok.type === 'eof' || tok.nl) return false;
  return !(tok.type === 'keyword' && tok.value === 'else');
}

// The tail of a rule (or of one `else` link): [contains | := | = term] [if] [body], then the `else` chain.
function parseTail(p, start, head, opts) {
  let key = null;
  let value = null;
  let assign = false;
  // A keyword right before a `.` is the next rule's head name, never this rule's `contains` / `if` / `else`.
  if (!opts.isElse && p.at('contains') && p.peek(1).value !== '.') {
    p.next();
    key = p.parseTerm(0);
  } else if (p.at(':=') || p.at('=')) {
    assign = p.next().value === ':=';
    value = p.parseTerm(0);
  }
  const hasIf = p.at('if') && p.peek(1).value !== '.' ? p.accept('if') !== null : false;
  let body = [];
  let hasBody = false;
  if (p.at('{')) {
    p.next();
    body = p.parseBody('}');
    hasBody = true;
  } else if ((hasIf || opts.isElse) && startsLiteral(p)) {
    body = [p.parseLiteral()];
    hasBody = true;
  }
  if (hasBody && !hasIf && !opts.isElse) p.fail('a rule with a body needs if');
  let elseNode = null;
  if (p.at('else') && p.peek(1).value !== '.') elseNode = parseElse(p, head, opts.module);
  const kind = kindOf(head, key);
  if (kind === 'object' && key === null) key = head.ref.path[head.ref.path.length - 1];
  return {
    kind, default: opts.isDefault, ref: head.ref, args: head.args, key, value, assign,
    body, else: elseNode, module: opts.module, text: p.text(start),
  };
}

function parseElse(p, head, moduleIndex) {
  const start = p.next();
  return parseTail(p, start, head, { isDefault: false, isElse: true, module: moduleIndex });
}

function parseRule(p, moduleIndex) {
  const start = p.peek();
  // `default` is the default-rule marker only when no `.` follows it: `default.foo` is a rule whose head
  // name is the keyword `default`, and `default default.foo` is a default rule for that name.
  const isDefault = p.at('default') && p.peek(1).value !== '.' ? p.accept('default') !== null : false;
  const head = parseHead(p);
  return parseTail(p, start, head, { isDefault, isElse: false, module: moduleIndex });
}

// The module skeleton: `package <ref>`, then any `import <ref> [as <name>]`, then rules (a rule may follow
// another on its line). The imports decide the module's `logic` before any rule is read.
export function parseModuleImpl(p, index) {
  const start = p.peek();
  if (!p.at('package')) p.fail('expected package');
  p.next();
  const pkg = parsePackage(p);
  const imports = [];
  while (p.at('import') && p.peek(1).value !== '.') imports.push(parseImport(p));
  const logic = logicOf(imports);
  p.logic = logic;
  const rules = [];
  while (p.peek().type !== 'eof') rules.push(parseRule(p, index));
  return { kind: 'Module', package: pkg, imports, rules, logic, comments: p.comments, text: p.text(start) };
}
