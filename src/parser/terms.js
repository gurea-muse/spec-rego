// L003-parser, terms: operands, precedence climbing over INFIX, ref suffixes and calls (DESIGN.md "The parser").
// This file talks to the parser core only through the parser object `p` it is handed, and imports only core, so
// parser.js can own the Parser class and the literal/body grammar without an import cycle.

import { CODES } from '../core/errors.js';
import { num } from '../core/number.js';
import { syntaxOf } from '../core/registry.js';
import { INFIX, ROOT_DOCUMENTS, TERM_POWER, tokenKey } from '../core/syntax.js';

function scalar(value, text) {
  return { kind: 'Scalar', value, text };
}

function varNode(name, text) {
  return { kind: 'Var', name, text };
}

function nameRef(name) {
  return { kind: 'Ref', head: varNode(name, name), path: [], text: name };
}

function callNode(fn, args, infix, text) {
  return { kind: 'Call', fn, args, target: null, infix, text };
}

// What a call may hang off: a name, or a ref headed by a name — its segments may be any terms
// (`data.x[y](1)` is a call, refused later as an undefined function, not here). Anything else
// (a call's own result, a scalar) is no call target.
function isCallableRef(node) {
  if (node.kind === 'Var') return true;
  return node.kind === 'Ref' && node.head.kind === 'Var';
}

function fnRefOf(node) {
  if (node.kind === 'Var') return { kind: 'Ref', head: node, path: [], text: node.text };
  return node;
}

// The ref suffixes after `head`: `.name`, `[term]` and `(args)`. A suffix counts only when it touches
// what precedes it: a `.` with a gap on either side is a parse error or ends the ref, and a `[` or `(`
// after whitespace begins the next literal instead (DESIGN.md "Where OPA v1.23.0 decides").
export function parseRefImpl(p, head, fromToken) {
  let node = head;
  let used = false;
  const baseEnd = p.lastEnd();
  for (;;) {
    const tok = p.peek();
    if (tok.type === 'punct' && tok.value === '.' && tok.start === p.lastEnd()) {
      const dot = p.next();
      const seg = p.peek();
      if (seg.type !== 'ident' && seg.type !== 'keyword') p.fail('expected a field name after .');
      if (seg.start !== dot.end) p.fail('expected a field name right after .');
      p.next();
      node = appendSegment(node, scalar(seg.value, seg.text));
      used = true;
    } else if (tok.type === 'punct' && tok.value === '[' && tok.start === p.lastEnd()) {
      p.next();
      const seg = p.parseTerm(0);
      p.expect(']');
      node = appendSegment(node, seg);
      used = true;
    } else if (tok.type === 'punct' && tok.value === '(' && tok.start === p.lastEnd()) {
      if (!isCallableRef(node)) p.fail('only a named function can be called');
      const fn = fnRefOf(node);
      p.next();
      const args = parseCallArgs(p);
      node = callNode(fn, args, null, node.text);
      used = true;
    } else {
      break;
    }
  }
  if (!used) return head;
  node.text = fromToken !== null ? p.text(fromToken) : head.text + p.source.slice(baseEnd, p.lastEnd());
  return node;
}

function appendSegment(node, seg) {
  if (node.kind === 'Ref') return { kind: 'Ref', head: node.head, path: [...node.path, seg], text: node.text };
  return { kind: 'Ref', head: node, path: [seg], text: node.text };
}

export function parseCallArgs(p) {
  const args = [];
  if (p.at(')')) {
    p.next();
    return args;
  }
  args.push(p.parseTerm(0));
  while (p.accept(',') !== null) {
    if (p.at(')')) {
      p.next();
      return args;
    }
    args.push(p.parseTerm(0));
  }
  p.expect(')');
  return args;
}

// `contains` is a keyword (the partial-set rule head) and also the builtin contains/2: right before a
// touching `(` it is a call, as OPA reads it — `contains("fireplace", "repl")` in a body or a query.
// Anywhere else the keyword in name position is refused, as are the other keywords.
function isContainsCall(p, tok) {
  if (tok.value !== 'contains') return false;
  const next = p.peek(1);
  return next.type === 'punct' && next.value === '(' && next.start === tok.end;
}

// A name and its ref suffixes: `data` and `input` alone are refs of their root document, every `_` a fresh
// variable, and a keyword is a name only right before a `.` (`as.foo`).
function parseName(p) {
  const tok = p.peek();
  if (tok.type === 'keyword' && p.peek(1).value !== '.' && !isContainsCall(p, tok)) {
    p.fail(`unexpected keyword ${tok.value}`);
  }
  p.next();
  const name = tok.value;
  const head = name === '_' ? varNode(p.wildName(), tok.text) : varNode(name, tok.text);
  if (ROOT_DOCUMENTS.includes(name)) {
    return parseRefImpl(p, { kind: 'Ref', head, path: [], text: tok.text }, tok);
  }
  return parseRefImpl(p, head, tok);
}

function parseMinus(p) {
  const start = p.next();
  const tok = p.peek();
  if (tok.type === 'number') {
    p.next();
    return scalar(num(`-${tok.value.text}`), p.text(start));
  }
  if (tok.type === 'ident' || tok.type === 'keyword') {
    const operand = parseName(p);
    const zero = scalar(num('0'), '0');
    return callNode(nameRef(INFIX['-'].builtin), [zero, operand], null, p.text(start));
  }
  return p.fail('expected a number or a name after -');
}

function parseParen(p) {
  const start = p.next();
  const inner = p.parseTerm(0);
  let node = inner;
  if (p.at(',')) {
    const entry = syntaxOf('infix', 'in');
    if (entry !== undefined) {
      // The comma is the member form's only when a second operand and `in` follow it (read aside,
      // then rewound); otherwise it stays unread and the `)` expected below refuses it, as OPA does.
      // A stub's refusal while reading the operand aside means the operand is another leaf's
      // construct (a nested `in`, a collection): the comma is handed over as before.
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
      if (member) {
        const comma = p.next();
        const handed = entry(p, inner, comma);
        if (handed === null || handed === undefined) p.fail('unexpected , token');
        node = handed;
      }
    }
  }
  p.expect(')');
  // Only a variable or a call inside the parentheses may head the ref that follows; a ref or a scalar
  // there is OPA's `illegal ref` parse error — and no call may hang off it either (`(data.x)(1)`).
  const after = p.peek();
  const noHead = node.kind === 'Scalar' || node.kind === 'Ref' || node.kind === 'ArrayTerm'
    || node.kind === 'ObjectTerm' || node.kind === 'SetTerm';
  if (noHead && after.type === 'punct' && (after.value === '.' || after.value === '[' || after.value === '(') && after.start === p.lastEnd()) {
    p.fail('illegal ref: a parenthesised term cannot head a ref');
  }
  return parseRefImpl(p, { ...node, text: p.text(start) }, start);
}

function isSetEmpty(p) {
  const a = p.peek(1);
  const b = p.peek(2);
  return a.type === 'punct' && a.value === '(' && !a.nl && b.type === 'punct' && b.value === ')';
}

// A keyword right before a `.` is a name, not a scalar: `true.foo`, `false.foo` and `null.foo` are refs.
function parseKeywordScalar(p, tok) {
  if (tok.type !== 'keyword') return null;
  if ((tok.value === 'true' || tok.value === 'false') && p.peek(1).value !== '.') {
    p.next();
    return scalar(tok.value === 'true', tok.text);
  }
  if (tok.value === 'null' && p.peek(1).value !== '.') {
    p.next();
    return scalar(null, tok.text);
  }
  return null;
}

function isSetCall(p, tok) {
  return tok.type === 'ident' && tok.value === 'set' && isSetEmpty(p);
}

function parseSetCall(p, tok) {
  const entry = syntaxOf('term', 'set()');
  if (entry === undefined) p.fail('set() is not available');
  p.next();
  p.next();
  p.next();
  return entry(p, tok);
}

const CLOSER_OF = { '[': ']', '{': '}', '(': ')' };

// A `[` / `{` term is its leaf's to read, but a text whose brackets never close (or close awry) is a
// parse error whatever the leaf would have made of the term: OPA reads the whole term before judging
// it, and a term cut off by the end of the text is refused by the grammar. The tokens are already
// lexed, so strings and comments cannot upset the count.
function checkTermBracketed(p) {
  const want = [];
  for (let i = p.pos; i < p.tokens.length; i += 1) {
    const t = p.tokens[i];
    if (t.type === 'eof') p.fail('unterminated term');
    if (t.type !== 'punct') continue;
    if (CLOSER_OF[t.value] !== undefined) want.push(CLOSER_OF[t.value]);
    else if (t.value === ']' || t.value === '}' || t.value === ')') {
      if (want.pop() !== t.value) p.fail('mismatched closing bracket');
      if (want.length === 0) return;
    }
  }
  p.fail('unterminated term');
}

function parseRegisteredTerm(p, tok) {
  if (tok.type === 'punct' && (tok.value === '[' || tok.value === '{')) checkTermBracketed(p);
  const entry = syntaxOf('term', tokenKey(tok));
  if (entry !== undefined) {
    p.next();
    return entry(p, tok);
  }
  return p.fail(`unexpected token ${tok.text === '' ? tok.type : tok.text}`);
}

function parseOperand(p) {
  const tok = p.peek();
  if (tok.type === 'number' || tok.type === 'string') {
    p.next();
    return scalar(tok.value, tok.text);
  }
  const kwScalar = parseKeywordScalar(p, tok);
  if (kwScalar !== null) return kwScalar;
  if (tok.type === 'punct' && tok.value === '-') return parseMinus(p);
  if (tok.type === 'punct' && tok.value === '(') return parseParen(p);
  if (isSetCall(p, tok)) return parseSetCall(p, tok);
  if (tok.type === 'ident' || tok.type === 'keyword') return parseName(p);
  return parseRegisteredTerm(p, tok);
}

// A term by precedence climbing over INFIX, every operator left-associative: an operator with an entry in the
// `infix` table is that entry's to read, the rest build the Call of the operator's builtin with `infix` set.
export function parseTermImpl(p, minPower) {
  const start = p.peek();
  let left = parseOperand(p);
  for (;;) {
    const tok = p.peek();
    if (tok.type !== 'punct' && tok.type !== 'keyword') return left;
    const info = INFIX[tok.value];
    if (info === undefined || info.power <= minPower) return left;
    // `in` right before a `.` is a name starting the next literal (`in.foo`), not the infix operator.
    if (tok.value === 'in' && p.peek(1).value === '.') return left;
    const entry = syntaxOf('infix', tok.value);
    p.next();
    if (entry !== undefined) {
      const node = entry(p, left, tok);
      if (node === null || node === undefined) p.fail(`infix ${tok.value} read nothing`);
      left = node;
    } else {
      const right = parseTermImpl(p, info.power);
      left = callNode(nameRef(info.builtin), [left, right], tok.value, p.text(start));
    }
  }
}
