// L002-lexer: the lexer of Rego v1 (DESIGN.md "Tokens"): tokens, strings and raw strings, numbers, comments kept
// aside, and the newline flag `nl` on every token.
// The scanner object handed to a registered lexeme (core/registry.js `lexemeOf`, used by L036 for `$`):
//   scanner.text  the whole source text;  scanner.i  the current UTF-16 index into it (String.slice usable)
//   scanner.line, .col  the 1-based line and code-point column of `i`
//   scanner.charAt(n)  the code point (a string) `n` code points ahead of `i`, or '' past the end
//   scanner.startsWith(s)  whether `text` at `i` starts with `s`
//   scanner.bump()  advances one code point, updates i/line/col, returns it ('' at the end)
//   scanner.mark()  a snapshot {i, line, col} of the current place, for `token`'s `from`
//   scanner.token(type, value, from)  a token {type, value, text, start, end, line, col, nl} spanning from the
//     mark `from` to the current place; `nl` is false there: tokenize() sets it from the separators it skipped
//   scanner.fail(message)  throws a rego_parse_error with `message`
// A lexeme consumes its characters with bump() and returns one token built with token().

import { CODES, regoError } from '../core/errors.js';
import { num } from '../core/number.js';
import { lexemeOf } from '../core/registry.js';
import { KEYWORDS, PUNCTUATION } from '../core/syntax.js';

function fail(message) {
  throw regoError(CODES.parse, message);
}

function isDigit(ch) {
  return ch >= '0' && ch <= '9';
}

function isHexDigit(ch) {
  return isDigit(ch) || (ch >= 'a' && ch <= 'f') || (ch >= 'A' && ch <= 'F');
}

function isIdentStart(ch) {
  return (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || ch === '_';
}

function isIdentPart(ch) {
  return isIdentStart(ch) || isDigit(ch);
}

function cpLen(text, idx) {
  const c = text.charCodeAt(idx);
  if (c >= 0xd800 && c <= 0xdbff && idx + 1 < text.length) {
    const d = text.charCodeAt(idx + 1);
    if (d >= 0xdc00 && d <= 0xdfff) return 2;
  }
  return 1;
}

function createScanner(text) {
  const sc = {
    text,
    i: 0,
    line: 1,
    col: 1,
    charAt(n = 0) {
      let idx = sc.i;
      for (let k = 0; k < n; k += 1) {
        if (idx >= sc.text.length) return '';
        idx += cpLen(sc.text, idx);
      }
      if (idx >= sc.text.length) return '';
      return sc.text.slice(idx, idx + cpLen(sc.text, idx));
    },
    startsWith(s) {
      return sc.text.startsWith(s, sc.i);
    },
    bump() {
      if (sc.i >= sc.text.length) return '';
      const len = cpLen(sc.text, sc.i);
      const ch = sc.text.slice(sc.i, sc.i + len);
      sc.i += len;
      if (ch === '\n') {
        sc.line += 1;
        sc.col = 1;
      } else {
        sc.col += 1;
      }
      return ch;
    },
    mark() {
      return { i: sc.i, line: sc.line, col: sc.col };
    },
    token(type, value, from) {
      const text = sc.text.slice(from.i, sc.i);
      return { type, value, text, start: from.i, end: sc.i, line: from.line, col: from.col, nl: false };
    },
    fail(message) {
      throw regoError(CODES.parse, message);
    },
  };
  return sc;
}

function skipSeparators(sc, comments, state) {
  let afterComment = false;
  while (sc.i < sc.text.length) {
    const ch = sc.text[sc.i];
    if (ch === ' ' || ch === '\t') {
      sc.bump();
      afterComment = false;
    } else if (ch === '\n') {
      state.nl = true;
      sc.bump();
      afterComment = false;
    } else if (ch === '\r') {
      if (afterComment && sc.text[sc.i + 1] !== '\n') state.nl = true;
      sc.bump();
      afterComment = false;
    } else if (ch === '#') {
      const from = sc.mark();
      sc.bump();
      const start = sc.i;
      while (sc.i < sc.text.length && sc.text[sc.i] !== '\n' && sc.text[sc.i] !== '\r') sc.bump();
      comments.push({ text: sc.text.slice(start, sc.i), line: from.line, col: from.col });
      afterComment = true;
    } else {
      return;
    }
  }
}

function readIdent(sc, from) {
  while (sc.i < sc.text.length && isIdentPart(sc.text[sc.i])) sc.bump();
  const word = sc.text.slice(from.i, sc.i);
  const type = KEYWORDS.includes(word) ? 'keyword' : 'ident';
  return sc.token(type, word, from);
}

function readNumber(sc, from) {
  const text = sc.text;
  if (text[sc.i] === '0') {
    sc.bump();
    if (isDigit(text[sc.i])) fail('invalid number: leading zero');
  } else {
    while (isDigit(text[sc.i])) sc.bump();
  }
  if (text[sc.i] === '.' && isDigit(text[sc.i + 1])) {
    sc.bump();
    while (isDigit(text[sc.i])) sc.bump();
  }
  if (text[sc.i] === 'e' || text[sc.i] === 'E') {
    sc.bump();
    if (text[sc.i] === '+' || text[sc.i] === '-') sc.bump();
    if (!isDigit(text[sc.i])) fail('invalid number: exponent has no digits');
    while (isDigit(text[sc.i])) sc.bump();
  }
  if (sc.i < text.length && isIdentStart(text[sc.i])) fail('invalid number: letter after digits');
  return sc.token('number', num(text.slice(from.i, sc.i)), from);
}

function simpleEscape(ch) {
  const idx = '"\\/bfnrt'.indexOf(ch);
  return idx < 0 ? null : '"\\/\b\f\n\r\t'[idx];
}

function readHex4(sc) {
  let digits = '';
  for (let k = 0; k < 4; k += 1) {
    const ch = sc.charAt(0);
    if (!isHexDigit(ch)) fail('invalid string: bad unicode escape');
    digits += ch;
    sc.bump();
  }
  return parseInt(digits, 16);
}

function peekLowSurrogate(sc) {
  if (!sc.startsWith('\\u')) return null;
  const digits = sc.text.slice(sc.i + 2, sc.i + 6);
  if (digits.length !== 4) return null;
  for (const ch of digits) {
    if (!isHexDigit(ch)) return null;
  }
  const code = parseInt(digits, 16);
  return code >= 0xdc00 && code <= 0xdfff ? code : null;
}

function readUnicodeEscape(sc, parts) {
  const code = readHex4(sc);
  if (code >= 0xd800 && code <= 0xdbff) {
    const low = peekLowSurrogate(sc);
    if (low === null) {
      parts.push('\uFFFD');
      return;
    }
    sc.bump();
    sc.bump();
    readHex4(sc);
    parts.push(String.fromCodePoint(0x10000 + (code - 0xd800) * 0x400 + (low - 0xdc00)));
    return;
  }
  if (code >= 0xdc00 && code <= 0xdfff) {
    parts.push('\uFFFD');
    return;
  }
  parts.push(String.fromCharCode(code));
}

function readEscape(sc, parts) {
  sc.bump();
  const ch = sc.charAt(0);
  if (ch === '') fail('unterminated string');
  if (ch === 'u') {
    sc.bump();
    readUnicodeEscape(sc, parts);
    return;
  }
  const decoded = simpleEscape(ch);
  if (decoded === null) fail('invalid string: bad escape');
  sc.bump();
  parts.push(decoded);
}

function readString(sc, from) {
  sc.bump();
  const parts = [];
  for (;;) {
    if (sc.i >= sc.text.length) fail('unterminated string');
    const ch = sc.charAt(0);
    if (ch === '"') {
      sc.bump();
      return sc.token('string', parts.join(''), from);
    }
    // Only a raw newline ends a string in error: any other character, a carriage return and the
    // remaining control characters included, is the string's own, as OPA's scanner reads it.
    if (ch === '\n') fail('invalid string: newline in string');
    if (ch === '\\') readEscape(sc, parts);
    else {
      parts.push(ch);
      sc.bump();
    }
  }
}

function readRawString(sc, from) {
  sc.bump();
  const start = sc.i;
  for (;;) {
    if (sc.i >= sc.text.length) fail('unterminated raw string');
    if (sc.text[sc.i] === '`') {
      const value = sc.text.slice(start, sc.i);
      sc.bump();
      return sc.token('string', value, from);
    }
    sc.bump();
  }
}

function readPunct(sc, from) {
  for (const p of PUNCTUATION) {
    if (sc.startsWith(p)) {
      for (let k = 0; k < p.length; k += 1) sc.bump();
      return sc.token('punct', p, from);
    }
  }
  return null;
}

function readToken(sc, from) {
  const ch = sc.charAt(0);
  const unit = sc.text[sc.i];
  if (isDigit(unit)) return readNumber(sc, from);
  if (isIdentStart(unit)) return readIdent(sc, from);
  if (unit === '"') return readString(sc, from);
  if (unit === '`') return readRawString(sc, from);
  const punct = readPunct(sc, from);
  if (punct !== null) return punct;
  const lex = lexemeOf(unit);
  if (lex !== undefined) return lex(sc);
  return fail(`unexpected character: ${ch}`);
}

// tokenize(text): the tokens of `text`, ending with one `eof` token, and its comments: {tokens, comments}; a text
// OPA cannot scan is a rego_parse_error.
export function tokenize(text) {
  const sc = createScanner(text);
  const tokens = [];
  const comments = [];
  const state = { nl: false };
  if (sc.startsWith('\uFEFF')) sc.bump();
  for (;;) {
    skipSeparators(sc, comments, state);
    const from = sc.mark();
    if (sc.i >= sc.text.length) {
      const eof = sc.token('eof', null, from);
      eof.nl = state.nl;
      tokens.push(eof);
      return { tokens, comments };
    }
    const token = readToken(sc, from);
    token.nl = state.nl;
    state.nl = false;
    tokens.push(token);
  }
}
