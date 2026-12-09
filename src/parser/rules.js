// L003-parser, rules: the module skeleton (`package`, `import`s, the `logic` they enable) and every rule head form
// with `default` and `else` chains (DESIGN.md "The parser", "The AST"). Terms and bodies are read through the
// parser object `p` alone; the one piece of term grammar a head shares (a call's argument list) is terms.js's.

import { parseCallArgs } from './terms.js';

function scalarSeg(tok) {
  return { kind: 'Scalar', value: tok.value, text: tok.text };
}

function readName(p, what) {
  const tok = p.peek();
  if (tok.type !== 'ident' && tok.type !== 'keyword') p.fail(`expected ${what}`);
  return p.next();
}

// One `.name` step of a dotted path: true when a `.` that touches on both sides was read (a `.` counts
// only so, as everywhere a ref is read). The segment itself may be any keyword.
function readDotSegment(p, path) {
  if (!p.at('.') || p.peek().start !== p.lastEnd()) return false;
  const dot = p.next();
  const segTok = readName(p, 'a name after .');
  if (segTok.start !== dot.end) p.fail('expected a name right after .');
  path.push(scalarSeg(segTok));
  return true;
}

// A package path, as OPA's parser reads it: a name, then `.name` steps and `["string"]` segments
// (a bracketed segment that is no string — a variable, a number — is refused, as OPA refuses it).
function parsePackage(p) {
  const start = p.peek();
  const first = readName(p, 'a package name');
  const head = { kind: 'Var', name: 'data', text: 'data' };
  const path = [scalarSeg(first)];
  for (;;) {
    if (readDotSegment(p, path)) continue;
    if (p.at('[') && p.peek().start === p.lastEnd()) {
      p.next();
      const seg = p.peek();
      if (seg.type !== 'string') p.fail('expected a string in a package path');
      p.next();
      path.push(scalarSeg(seg));
      p.expect(']');
      continue;
    }
    break;
  }
  return { kind: 'Ref', head, path, text: p.text(start) };
}

// The two roots whose path is a fixed form: `rego` is exactly `rego.v1` or `rego.v2`, and a `future`
// path runs through `future.keywords` (further names may follow that one).
function checkImportPath(p, root, path) {
  if (root === 'rego' && !(path.length === 1 && (path[0].value === 'v1' || path[0].value === 'v2'))) {
    p.fail('invalid import, must be one of: `rego.v1`, `rego.v2`');
  }
  if (root === 'future' && !(path.length >= 1 && path[0].value === 'keywords')) {
    p.fail('invalid import, must be `future.keywords`');
  }
}

// An import's path, as OPA's parser reads it: it must begin with `data`, `input`, `rego` or `future`;
// `rego` must be exactly `rego.v1` or `rego.v2`, and `future` must be `future.keywords` (further names
// may follow). A `data` / `input` path may also hold `["string"]` segments; any other bracketed
// segment — a variable, a number — is refused here, as OPA refuses it.
function parseImport(p) {
  const start = p.next();
  const first = readName(p, 'an import path');
  const root = first.value;
  if (root !== 'data' && root !== 'input' && root !== 'rego' && root !== 'future') {
    p.fail(`unexpected import path, must begin with one of: {data, future, input, rego}, got: ${root}`);
  }
  const head = { kind: 'Var', name: root, text: first.text };
  const path = [];
  for (;;) {
    if (readDotSegment(p, path)) continue;
    if ((root === 'data' || root === 'input') && p.at('[') && p.peek().start === p.lastEnd()) {
      p.next();
      const seg = p.peek();
      if (seg.type !== 'string') p.fail('expected a string in an import path');
      p.next();
      path.push(scalarSeg(seg));
      p.expect(']');
      continue;
    }
    break;
  }
  checkImportPath(p, root, path);
  const ref = { kind: 'Ref', head, path, text: p.text(start) };
  let alias = null;
  if (p.accept('as') !== null) {
    const tok = p.peek();
    if (tok.type !== 'ident') p.fail('expected an alias name after as');
    alias = p.next().value;
  }
  return { kind: 'Import', path: ref, alias, text: p.text(start) };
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
  return parseCallArgs(p);
}

// A rule head: a name (a keyword only right before a `.`), then `.name` / `[term]` segments and, once,
// `(args)`. A segment counts only when it touches what precedes it, as in a term's ref. A head named
// `data` or `input` parses: the modules stage refuses it (rules must not shadow data / input).
function parseHead(p) {
  const start = p.peek();
  if (start.type === 'keyword' && p.peek(1).value !== '.') p.fail('expected a rule name');
  if (start.type !== 'ident' && start.type !== 'keyword') p.fail('expected a rule name');
  const nameTok = p.next();
  const head = { kind: 'Var', name: nameTok.value, text: nameTok.text };
  const path = [];
  let args = null;
  for (;;) {
    if (readDotSegment(p, path)) continue;
    if (p.at('[') && p.peek().start === p.lastEnd()) {
      p.next();
      path.push(p.parseTerm(0));
      p.expect(']');
    } else if (p.at('(') && p.peek().start === p.lastEnd() && args === null) {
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

// What a default rule's value may not contain, as OPA's parser has it: no call, no var, no ref —
// the value is a literal (a scalar, or a collection of literals). The first fault in reading
// order names the refusal; a negative number is a scalar, not the synthetic minus call.
function defaultValueFault(node) {
  if (node === null || typeof node !== 'object') return null;
  if (Array.isArray(node)) {
    for (const item of node) {
      const fault = defaultValueFault(item);
      if (fault !== null) return fault;
    }
    return null;
  }
  if (node.kind === 'Call') return 'call';
  if (node.kind === 'Var') return 'var';
  if (node.kind === 'Ref') return 'ref';
  for (const value of Object.values(node)) {
    const fault = defaultValueFault(value);
    if (fault !== null) return fault;
  }
  return null;
}

function kindOf(head, key) {
  if (head.args !== null) return 'function';
  if (key !== null) return 'set';
  const path = head.ref.path;
  if (path.every(isGround)) return 'complete';
  if (path.slice(0, -1).every(isGround)) return 'object';
  return 'ref';
}

// A rule tail's body: the braces form, or — only with `if` — one literal, which may start on a later
// line. An `else` word ahead is no body: it is the chain's next link or a refusal, never a literal.
function readTailBody(p, hasIf) {
  if (p.at('{')) {
    p.next();
    return [p.parseBody('}'), true];
  }
  if (hasIf && !(p.at('else') && p.peek(1).value !== '.')) return [[p.parseLiteral()], true];
  return [[], false];
}

// The tail's refusals, as OPA v1.23.0 has them (see parseTail).
function checkTail(p, opts, part) {
  if (part.hasBody && !part.hasIf) p.fail('a rule with a body needs if');
  if (part.hasIf && !part.hasBody) p.fail('a rule with if needs a body');
  if (opts.isDefault && part.hasIf) p.fail('a default rule may not have if');
  if (opts.isElse && part.value === null && part.key === null && !part.hasBody) {
    p.fail('an else needs a value or a body');
  }
}

// A head the tail leaves bare — no value, no `contains` key, no `if`, and not a call (a call head
// alone is a function whose value is true; a default rule and an `else` link stand without these) —
// is no rule at all: OPA refuses the name it started from.
function checkBareHead(p, opts, head, part) {
  if (opts.isDefault || opts.isElse) return;
  if (part.value === null && part.key === null && !part.hasIf && head.args === null) {
    p.fail('var cannot be used for rule name');
  }
}

// The tail of a rule (or of one `else` link): [contains | := | = term] [if] [body], then the `else` chain.
// An `else` hangs only off a complete or function rule (or link) that has an `if` and a body: anywhere
// else the word is no keyword of the tail, and the module loop refuses it as a rule name, which is OPA's
// parse error for it.
function parseTail(p, start, head, opts) {
  let key = null;
  let value = null;
  let assign = false;
  // A keyword right before a `.` is the next rule's head name, never this rule's `contains` / `if` / `else`.
  if (!opts.isElse && p.at('contains') && p.peek(1).value !== '.') {
    // A `default` rule is a complete rule or a function: the `contains` form is no default rule.
    if (opts.isDefault) p.fail('a default rule may not use contains');
    p.next();
    key = p.parseTerm(0);
  } else if (p.at(':=') || p.at('=')) {
    assign = p.next().value === ':=';
    value = p.parseTerm(0);
  }
  const hasIf = p.at('if') && p.peek(1).value !== '.' ? p.accept('if') !== null : false;
  const [body, hasBody] = readTailBody(p, hasIf);
  if (opts.isDefault && value !== null) {
    const fault = defaultValueFault(value);
    if (fault !== null) p.fail(`illegal default rule (value cannot contain ${fault})`);
  }
  checkTail(p, opts, { hasIf, hasBody, value, key });
  checkBareHead(p, opts, head, { value, key, hasIf });
  const kind = kindOf(head, key);
  let elseNode = null;
  if ((kind === 'complete' || kind === 'function') && hasIf && p.at('else') && p.peek(1).value !== '.') {
    elseNode = parseElse(p, head, opts.module);
  }
  if (kind === 'object' && key === null) key = head.ref.path[head.ref.path.length - 1];
  return {
    kind, default: opts.isDefault, ref: head.ref, args: head.args, key, value, assign,
    body, else: elseNode, module: opts.module, text: p.text(start), line: start.line,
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

// The module skeleton: `package <ref>`, then `import <ref> [as <name>]` and rules in any order (an
// import may follow a rule, as OPA allows). The imports decide the module's `logic` as they are read.
export function parseModuleImpl(p, index) {
  const start = p.peek();
  if (!p.at('package')) p.fail('expected package');
  p.next();
  const pkg = parsePackage(p);
  const imports = [];
  const rules = [];
  while (p.peek().type !== 'eof') {
    if (p.at('import') && p.peek(1).value !== '.') {
      imports.push(parseImport(p));
      p.logic = logicOf(imports);
    } else {
      rules.push(parseRule(p, index));
    }
  }
  return { kind: 'Module', package: pkg, imports, rules, logic: p.logic, comments: p.comments, text: p.text(start) };
}
