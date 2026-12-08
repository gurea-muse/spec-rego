// JSON text to a Rego value, exactly (DESIGN.md "Values"): how `data` and `input` are read, and what json.unmarshal
// and its kin build on. A number keeps its text (OPA reads JSON with UseNumber), an object becomes a RegoObject (of a
// repeated key the last value stands, as Go's decoder keeps it), and a \u escape of a lone surrogate reads as U+FFFD,
// as Go's decoder reads it. Text that is not one JSON value, whitespace around it allowed, throws a JsonSyntaxError
// with the offset of the first character that does not fit; its message is never one of OPA's, so a builtin that
// reports a bad text writes OPA's own.

import { RegoNumber } from './number.js';
import { arrayOf, objectOf } from './value.js';

/** A text that is not JSON: `offset` is the index of the first character that does not fit. */
export class JsonSyntaxError extends Error {
  constructor(offset, what) {
    super(`spec-rego: invalid JSON at offset ${offset}: ${what}`);
    this.name = 'JsonSyntaxError';
    this.offset = offset;
  }
}

const WS = /[ \t\n\r]*/y;
const NUMBER = /-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/y;
const ESCAPES = { '"': '"', '\\': '\\', '/': '/', b: '\b', f: '\f', n: '\n', r: '\r', t: '\t' };
const LITERALS = [['true', true], ['false', false], ['null', null]];

class Reader {
  constructor(text) {
    this.text = text;
    this.i = 0;
  }

  fail(what) {
    throw new JsonSyntaxError(this.i, what);
  }

  skip() {
    WS.lastIndex = this.i;
    WS.exec(this.text);
    this.i = WS.lastIndex;
  }

  eat(ch) {
    this.skip();
    if (this.text[this.i] !== ch) return false;
    this.i++;
    return true;
  }

  // The value here, read with an explicit stack rather than by recursion, so a document nested
  // thousands of levels deep does not run out of call stack. The failure points (and their offsets)
  // are the recursive reader's: a bad first character, a key that is not a string, a missing ':' or
  // a missing ',' or closing bracket where the value ends.
  value() {
    const stack = [];
    let result;
    let have = false;
    for (;;) {
      if (!have) {
        this.skip();
        const ch = this.text[this.i];
        if (ch === '[') {
          this.i++;
          if (this.eat(']')) {
            result = arrayOf([]);
            have = true;
          } else {
            stack.push({ arr: [] });
          }
          continue;
        }
        if (ch === '{') {
          this.i++;
          if (this.eat('}')) {
            result = objectOf([]);
            have = true;
          } else {
            stack.push({ obj: [], key: this.key() });
          }
          continue;
        }
        result = this.scalar();
        have = true;
        continue;
      }
      if (stack.length === 0) return result;
      const top = stack[stack.length - 1];
      if (top.arr !== undefined) top.arr.push(result);
      else {
        top.obj.push([top.key, result]);
        top.key = undefined;
      }
      have = false;
      if (this.eat(',')) {
        if (top.obj !== undefined) top.key = this.key();
        continue;
      }
      if (top.arr !== undefined) {
        if (!this.eat(']')) this.fail("',' or ']'");
        stack.pop();
        result = arrayOf(top.arr);
      } else {
        if (!this.eat('}')) this.fail("',' or '}'");
        stack.pop();
        result = objectOf(top.obj);
      }
      have = true;
    }
  }

  // A scalar value: a string, a number or one of the three literals.
  scalar() {
    const ch = this.text[this.i];
    if (ch === '"') return this.string();
    if (ch === '-' || (ch >= '0' && ch <= '9')) return this.number();
    for (const [word, v] of LITERALS) {
      if (this.text.startsWith(word, this.i)) {
        this.i += word.length;
        return v;
      }
    }
    return this.fail('a value');
  }

  // An object key and its ':', as the recursive reader read them.
  key() {
    this.skip();
    if (this.text[this.i] !== '"') this.fail('a key');
    const key = this.string();
    if (!this.eat(':')) this.fail("':'");
    return key;
  }

  number() {
    NUMBER.lastIndex = this.i;
    const m = NUMBER.exec(this.text);
    if (m === null) this.fail('a number');
    this.i = NUMBER.lastIndex;
    return new RegoNumber(m[0]);
  }

  escape() {
    const ch = this.text[this.i++];
    if (ESCAPES[ch] !== undefined) return ESCAPES[ch];
    if (ch !== 'u') {
      this.i--;
      return this.fail('an escape');
    }
    const digits = this.text.slice(this.i, this.i + 4);
    if (!/^[0-9a-fA-F]{4}$/.test(digits)) this.fail('four hex digits');
    this.i += 4;
    return String.fromCharCode(parseInt(digits, 16));
  }

  string() {
    this.i++;
    let out = '';
    let start = this.i;
    for (;;) {
      const c = this.text.charCodeAt(this.i);
      if (c === 0x22) break;
      if (Number.isNaN(c) || c < 0x20) this.fail('a string character');
      if (c !== 0x5c) {
        this.i++;
        continue;
      }
      out += this.text.slice(start, this.i);
      this.i++;
      out += this.escape();
      start = this.i;
    }
    out += this.text.slice(start, this.i);
    this.i++;
    return out.toWellFormed();
  }

}

/** The Rego value of the JSON text `text`. */
export function parseJSON(text) {
  const r = new Reader(text);
  const v = r.value();
  r.skip();
  if (r.i !== text.length) r.fail('the end of the text');
  return v;
}
