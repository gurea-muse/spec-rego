// L003-parser: The parser core: modules (package, imports, every rule head form, `default`, `else` chains), bodies
// and their separators, terms and the operator precedence, refs, calls, `=` and `:=`, `with`, keywords as ref
// segments, parse errors. Its row is in DESIGN.md "Leaves". The module skeleton and the rules live in ./rules.js
// and the term grammar in ./terms.js; both reach this core only through the Parser object below.

import { CODES, regoError } from '../core/errors.js';
import { syntaxOf } from '../core/registry.js';
import { ASSIGN, TERM_POWER, UNIFY, tokenKey } from '../core/syntax.js';
import { tokenize } from '../lexer/lexer.js';
import { parseModuleImpl } from './rules.js';
import { parseRefImpl, parseTermImpl } from './terms.js';

export class Parser {
  constructor(source, tokens, comments) {
    this.source = source;
    this.tokens = tokens;
    this.comments = comments;
    this.pos = 0;
    this.last = null;
    this.logic = [];
    this.wild = 0;
  }

  peek(n = 0) {
    const idx = this.pos + n;
    return this.tokens[idx < this.tokens.length ? idx : this.tokens.length - 1];
  }

  next() {
    const tok = this.tokens[this.pos];
    if (this.pos < this.tokens.length - 1) this.pos += 1;
    this.last = tok;
    return tok;
  }

  at(key) {
    return tokenKey(this.peek()) === key;
  }

  accept(key) {
    return this.at(key) ? this.next() : null;
  }

  expect(key) {
    if (this.at(key)) return this.next();
    return this.fail(`expected ${key} but found ${this.peek().text || this.peek().type}`);
  }

  fail(message) {
    throw regoError(CODES.parse, message);
  }

  mark() {
    return { pos: this.pos, last: this.last };
  }

  reset(mark) {
    this.pos = mark.pos;
    this.last = mark.last;
  }

  text(fromToken) {
    const end = this.last === null ? fromToken.end : this.last.end;
    return this.source.slice(fromToken.start, end);
  }

  lastEnd() {
    return this.last === null ? 0 : this.last.end;
  }

  wildName() {
    this.wild += 1;
    return `_$${this.wild}`;
  }

  parseTerm(minPower = 0) {
    return parseTermImpl(this, minPower);
  }

  parseRef(head) {
    return parseRefImpl(this, head, null);
  }

  parseLiteral() {
    return parseLiteralImpl(this);
  }

  parseBody(close) {
    return parseBodyImpl(this, close);
  }
}

function refOfVar(v) {
  return { kind: 'Ref', head: v, path: [], text: v.text };
}

function ensureLiteral(node) {
  if (node.negated === undefined) node.negated = false;
  if (node.with === undefined) node.with = [];
  return node;
}

function parseWith(p, node) {
  // `with` right before a `.` is a name starting the next literal (`with.foo`), not a modifier.
  while (p.at('with') && p.peek(1).value !== '.') {
    p.next();
    let target = p.parseTerm(0);
    if (target.kind === 'Var') target = refOfVar(target);
    if (target.kind !== 'Ref') p.fail('with target must be a ref');
    p.expect('as');
    const value = p.parseTerm(0);
    node.with.push({ target, value });
  }
  return node;
}

function applyLogic(p, node) {
  const tok = p.peek();
  if (tok.type !== 'ident' || !p.logic.includes(tok.value)) return node;
  const entry = syntaxOf('logic', tok.value);
  if (entry === undefined) return node;
  p.next();
  const out = entry(p, node, tok);
  return out === null || out === undefined ? node : out;
}

function finishLiteral(p, node, start) {
  ensureLiteral(node);
  parseWith(p, node);
  const out = applyLogic(p, node);
  ensureLiteral(out);
  out.text = p.text(start);
  return out;
}

function eqCall(p, start, op, left, right) {
  const name = op.value === ':=' ? ASSIGN : UNIFY;
  const fn = { kind: 'Ref', head: { kind: 'Var', name, text: name }, path: [], text: name };
  return { kind: 'Call', fn, args: [left, right], target: null, infix: op.value, text: p.text(start) };
}

function isRootRef(term) {
  return term.kind === 'Ref' && term.path.length === 0 && term.head.kind === 'Var'
    && (term.head.name === 'data' || term.head.name === 'input');
}

// Whether the `,` at hand opens the member form `a, b in xs`: read the second operand aside (an
// operand only, no infix climbing) and ask whether `in` follows it. Anything else makes the comma
// OPA's parse error, whatever the membership leaf would have done with a well-formed one. A stub's
// refusal while reading the operand aside (a nested `in`, a collection term) means the operand is
// some other leaf's construct, whose form this cannot judge: the comma is handed over as before.
function commaOpensMember(p) {
  const mark = p.mark();
  let member;
  try {
    p.next();
    p.parseTerm(TERM_POWER);
    member = p.at('in') && p.peek(1).value !== '.';
  } catch (err) {
    member = err !== null && err !== undefined && err.code === CODES.notImplemented;
  }
  p.reset(mark);
  return member;
}

function parseExprLiteral(p, start) {
  let first = p.parseTerm(0);
  if (p.at(',')) {
    const entry = syntaxOf('infix', 'in');
    if (entry !== undefined) {
      if (!commaOpensMember(p)) p.fail('unexpected , token');
      const comma = p.next();
      const node = entry(p, first, comma);
      if (node === null || node === undefined) p.fail('unexpected , token');
      return finishLiteral(p, node, start);
    }
  }
  let term = first;
  if (p.at('=') || p.at(':=')) {
    const op = p.next();
    const second = p.parseTerm(0);
    if (op.value === ':=' && isRootRef(first)) first = first.head;
    term = eqCall(p, start, op, first, second);
  }
  return finishLiteral(p, { kind: 'Expr', term, negated: false, with: [] }, start);
}

function parseLiteralImpl(p) {
  const start = p.peek();
  // A keyword that opens a literal (`not`, `some`, `every`) with no operand after it — the text ends,
  // or a separator or closer follows — is a parse error in OPA, whatever the keyword's leaf makes of a
  // well-formed literal; the refusal is the grammar's, so it is made here before the leaf is handed it.
  if (start.type === 'keyword' && (start.value === 'not' || start.value === 'some' || start.value === 'every')) {
    const after = p.peek(1);
    const key = tokenKey(after);
    if (after.type === 'eof' || key === ';' || key === '}' || key === ')' || key === ']' || key === ',') {
      p.fail(`unexpected ${after.type === 'eof' ? 'eof' : key} token`);
    }
  }
  const entry = syntaxOf('literal', tokenKey(start));
  if (entry !== undefined) {
    p.next();
    return finishLiteral(p, entry(p, start), start);
  }
  return parseExprLiteral(p, start);
}

// Literals separated by `;` or by a newline (the next token's `nl`). A query (close === null) also allows plain
// juxtaposition, but may not end in `;`; inside braces a trailing `;` is fine and juxtaposition is not.
function parseBodyImpl(p, close) {
  const literals = [];
  let semi = false;
  for (;;) {
    const tok = p.peek();
    if (close !== null && p.at(close)) {
      if (semi) p.fail('a body may not end in ;');
      p.next();
      return literals;
    }
    if (tok.type === 'eof') {
      if (close === null && !semi) return literals;
      p.fail(close === null ? 'query may not end in ;' : 'unterminated body');
    }
    literals.push(p.parseLiteral());
    semi = false;
    const nt = p.peek();
    if (close !== null && p.at(close)) continue;
    if (close === null && nt.type === 'eof') continue;
    if (p.at(';')) {
      p.next();
      semi = true;
      continue;
    }
    if (nt.nl || close === null) continue;
    p.fail('expected ; or a newline between literals');
  }
}

// parseModule(text, index): the Module node of the Rego source `text`, the module at `index` of `modules` (its rules
// carry it as `module`, and a located message names it module-<index>.rego); a text OPA refuses is a rego_parse_error.
export function parseModule(text, index) {
  const { tokens, comments } = tokenize(text);
  return parseModuleImpl(new Parser(text, tokens, comments), index);
}

// parseQuery(text): the body (an array of literals) of the query `text`. An empty body is not a parse
// error: OPA refuses it at compile time, and src/index.js reports that error.
export function parseQuery(text) {
  const { tokens, comments } = tokenize(text);
  const p = new Parser(text, tokens, comments);
  return p.parseBody(null);
}
