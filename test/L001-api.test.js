import assert from 'node:assert/strict';
import { test } from 'node:test';

import { rego } from '../src/index.js';
import { tokenize } from '../src/lexer/lexer.js';

test('input.x shows its value', () => {
  assert.equal(
    rego({ input: '{"x":1}', query: 'input.x' }),
    '[{"expressions":[{"text":"input.x","value":1}]}]',
  );
});

test('input.flag false is captured as a row', () => {
  assert.equal(
    rego({ input: '{"flag":false}', query: 'input.flag' }),
    '[{"expressions":[{"text":"input.flag","value":false}]}]',
  );
});

test('data.a[i] gives two rows with i bindings', () => {
  assert.equal(
    rego({ data: '{"a":[10,20]}', query: 'data.a[i]' }),
    '[{"bindings":{"i":0},"expressions":[{"text":"data.a[i]","value":10}]},'
      + '{"bindings":{"i":1},"expressions":[{"text":"data.a[i]","value":20}]}]',
  );
});

test('input.missing is undefined', () => {
  assert.equal(rego({ input: '{"x":1}', query: 'input.missing' }), '[]');
});

test('data.test over a bare package is an empty object', () => {
  assert.equal(
    rego({ modules: ['package test'], query: 'data.test' }),
    '[{"expressions":[{"text":"data.test","value":{}}]}]',
  );
});

test('two expressions give one row with both', () => {
  assert.equal(
    rego({ input: '{"x":1,"y":2}', query: 'input.x; input.y' }),
    '[{"expressions":[{"text":"input.x","value":1},{"text":"input.y","value":2}]}]',
  );
});

test('a bad query is a rego_parse_error', () => {
  assert.throws(
    () => rego({ query: 'input.' }),
    (err) => err.name === 'RegoError' && err.code === 'rego_parse_error',
  );
});

test('count over a number is the operand type error under strict', () => {
  assert.throws(
    () => rego({ input: '{"x":1}', query: 'count(input.x)', strict: true }),
    (err) => err.code === 'eval_type_error'
      && err.message === 'count: operand 1 must be one of {array, object, set, string} but got number',
  );
});

test('an empty or comment-only query is a compile error, not a parse error', () => {
  const isEmptyQuery = (err) => err.name === 'RegoError' && err.code === 'rego_compile_error'
    && err.message === 'empty query cannot be compiled';
  assert.throws(() => rego({ query: '' }), isEmptyQuery);
  assert.throws(() => rego({ query: '  \n# nothing\n' }), isEmptyQuery);
});

// L002 lexer tests, folded into this file to stay within the campaign file limit.
const pairs = (text) => tokenize(text).tokens.map((t) => [t.type, t.value]);

test('a simple module statement', () => {
  const { tokens } = tokenize('package test\np := 1');
  assert.deepEqual(
    tokens.map((t) => t.type),
    ['keyword', 'ident', 'ident', 'punct', 'number', 'eof'],
  );
  assert.equal(tokens[0].value, 'package');
  assert.equal(tokens[3].value, ':=');
  assert.equal(tokens[4].value.text, '1');
  assert.equal(tokens[5].value, null);
  assert.equal(tokens[5].text, '');
  const p = tokens[2];
  assert.deepEqual([p.start, p.end, p.line, p.col, p.text], [13, 14, 2, 1, 'p']);
});

test('nl flag: LF, CRLF and a comment-ending newline', () => {
  const { tokens } = tokenize('a\r\nb # note\nc');
  const byValue = new Map(tokens.map((t) => [t.value, t]));
  assert.equal(byValue.get('a').nl, false);
  assert.equal(byValue.get('b').nl, true);
  assert.equal(byValue.get('c').nl, true);
});

test('comments are collected aside', () => {
  const { comments } = tokenize('a # first\n#second\nb');
  assert.deepEqual(comments, [
    { text: ' first', line: 1, col: 3 },
    { text: 'second', line: 2, col: 1 },
  ]);
});

test('raw strings keep newlines and do not set nl', () => {
  const { tokens } = tokenize('x := `a\nb` + 1');
  const str = tokens.find((t) => t.type === 'string');
  assert.equal(str.value, 'a\nb');
  const plus = tokens.find((t) => t.value === '+');
  assert.equal(plus.nl, false);
  assert.equal(plus.line, 2);
});

test('string escapes and surrogate pairs', () => {
  const { tokens } = tokenize(String.raw`"a\né😀"`);
  assert.equal(tokens[0].value, 'a\né😀');
  const lone = tokenize(String.raw`"\ud800x"`);
  assert.equal(lone.tokens[0].value, '�x');
});

test('number forms', () => {
  for (const text of ['0', '1', '42', '1.5', '0.25', '1e3', '1.5E-2', '10e+7']) {
    const { tokens } = tokenize(text);
    assert.equal(tokens[0].type, 'number', text);
    assert.equal(tokens[0].value.text, text);
  }
  assert.deepEqual(pairs('and or if'), [
    ['ident', 'and'],
    ['ident', 'or'],
    ['keyword', 'if'],
    ['eof', null],
  ]);
});

test('parse errors carry rego_parse_error', () => {
  for (const text of ['01', '1e', '1e+', '1x', '"unterminated', '"bad \\q"', '`open']) {
    assert.throws(
      () => tokenize(text),
      (err) => err.name === 'RegoError' && err.code === 'rego_parse_error',
      text,
    );
  }
});

test('a leading byte order mark is skipped, as OPA skips it', () => {
  const { tokens } = tokenize('\uFEFFpackage test');
  assert.equal(tokens[0].type, 'keyword');
  assert.equal(tokens[0].value, 'package');
  assert.throws(
    () => tokenize('\uFEFF\uFEFFpackage test'),
    (err) => err.name === 'RegoError' && err.code === 'rego_parse_error',
  );
});
