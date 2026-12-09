import assert from 'node:assert/strict';
import { test } from 'node:test';

import { rego } from '../src/index.js';
import { compileProgram } from '../src/core/compile.js';
import { Context, Env } from '../src/core/env.js';
import { evalBody, evaluate } from '../src/core/eval.js';
import { parseJSON } from '../src/core/json.js';
import { objectOf, setOf } from '../src/core/value.js';
import { jsonOf, resultSet } from '../src/result.js';
import { num } from '../src/core/number.js';
import { parseModule, parseQuery } from '../src/parser/parser.js';
import { dataAt } from '../src/eval/eval.js';

function setup(query, { modules = [], data = '{}', input } = {}) {
  const mods = modules.map((src, i) => parseModule(src, i));
  const program = compileProgram(mods, parseQuery(query));
  const ctx = new Context({
    program,
    data: parseJSON(data),
    input: input === undefined ? undefined : parseJSON(input),
  });
  return { program, env: Env.of(ctx) };
}

const termValues = (query, opts) => {
  const { program, env } = setup(query, opts);
  return [...evaluate(program.query[0].term, env)].map(([v]) => v);
};

const rows = (query, opts) => {
  const { program, env } = setup(query, opts);
  return [...evalBody(program.query, env)];
};

test('scalar term evaluates to its value', () => {
  assert.deepEqual(termValues('42'), [num('42')]);
  assert.deepEqual(termValues('"hi"'), ['hi']);
});

test('input.x walks the input document', () => {
  assert.deepEqual(termValues('input.x', { input: '{"x": 42}' }), [num('42')]);
});

test('input.a[0] indexes an array', () => {
  assert.deepEqual(termValues('input.a[0]', { input: '{"a": ["z", "y"]}' }), ['z']);
});

test('data.a.b walks the base document', () => {
  assert.deepEqual(termValues('data.a.b', { data: '{"a": {"b": 7}}' }), [num('7')]);
});

test('data.a[i] binds i to each key', () => {
  const found = rows('data.a[i]', { data: '{"a": {"x": 1, "y": 2}}' });
  assert.equal(found.length, 2);
  assert.deepEqual(found.map((e) => e.lookup('i')).sort(), ['x', 'y']);
});

test('a missing key yields no pair and no row', () => {
  assert.deepEqual(termValues('input.missing', { input: '{"x": 1}' }), []);
  assert.deepEqual(rows('data.nope', { data: '{"a": 1}' }), []);
});

test('data.test over a bare package is the empty object', () => {
  const values = termValues('data.test', { modules: ['package test'] });
  assert.equal(values.length, 1);
  assert.equal(values[0].size, 0);
});

test('an Expr whose value is false does not hold', () => {
  assert.deepEqual(rows('input.flag', { input: '{"flag": false}' }), []);
  assert.equal(rows('input.flag', { input: '{"flag": true}' }).length, 1);
});

test('dataAt returns the value at a ground path', () => {
  const { env } = setup('input', { data: '{"a": {"b": 7}}' });
  assert.deepEqual(dataAt(['a', 'b'], env), num('7'));
  assert.equal(dataAt(['a', 'nope'], env), undefined);
});

test('a stub builtin call is undefined unless strict (its error is set aside)', () => {
  assert.deepEqual(termValues('count(input)', { input: '[1, 2]' }), []);
  assert.equal(rego({ query: 'count(data.x)', data: '{"x": 1}' }), '[]');
  assert.throws(
    () => rego({ query: 'count(input)', input: '[1, 2]', strict: true }),
    (err) => err.name === 'RegoError' && err.code === 'spec_rego_not_implemented',
  );
});

// The result-shaping tests (formerly test/L006-result.test.js, merged to keep the PR file count).

test('jsonOf scalars and number text preserved', () => {
  assert.equal(jsonOf(null), 'null');
  assert.equal(jsonOf(true), 'true');
  assert.equal(jsonOf(false), 'false');
  assert.equal(jsonOf(num('1.0')), '1.0');
  assert.equal(jsonOf(num('1e3')), '1e3');
});

test('jsonOf string escaping', () => {
  assert.equal(jsonOf('a"b\n'), '"a\\"b\\n"');
  assert.equal(jsonOf(''), '""');
});

test('jsonOf nested array and object', () => {
  const v = objectOf([['a', [num('1'), objectOf([['b', null]])]]]);
  assert.equal(jsonOf(v), '{"a":[1,{"b":null}]}');
  assert.equal(jsonOf([]), '[]');
  assert.equal(jsonOf(objectOf()), '{}');
});

test('jsonOf set in compare order', () => {
  assert.equal(jsonOf(setOf([num('2'), num('1'), 'a'])), '[1,2,"a"]');
  assert.equal(jsonOf(setOf()), '[]');
});

test('jsonOf non-string key', () => {
  assert.equal(jsonOf(objectOf([[num('1'), 'a']])), '{"1":"a"}');
});

test('jsonOf object keys sorted by code point of key string', () => {
  const v = objectOf([[num('2'), 'b'], [num('10'), 'a']]);
  assert.equal(jsonOf(v), '{"10":"a","2":"b"}');
  const s = objectOf([['b', num('2')], ['a', num('1')]]);
  assert.equal(jsonOf(s), '{"a":1,"b":2}');
});

test('resultSet empty and bindings omitted when empty', () => {
  assert.equal(resultSet([]), '[]');
  const row = { expressions: [{ text: 'x', value: num('1') }], bindings: new Map() };
  assert.equal(resultSet([row]), '[{"expressions":[{"text":"x","value":1}]}]');
  const noBindings = { expressions: [{ text: '1', value: num('1') }] };
  assert.equal(resultSet([noBindings]), '[{"expressions":[{"text":"1","value":1}]}]');
});

test('resultSet bindings sorted and rows sorted', () => {
  const r1 = {
    expressions: [{ text: 'y', value: num('2') }],
    bindings: new Map([['y', num('2')]]),
  };
  const r2 = {
    expressions: [{ text: 'x', value: num('1') }],
    bindings: new Map([['b', num('2')], ['a', num('1')]]),
  };
  const out = resultSet([r1, r2]);
  const expected =
    '[{"bindings":{"a":1,"b":2},"expressions":[{"text":"x","value":1}]},' +
    '{"bindings":{"y":2},"expressions":[{"text":"y","value":2}]}]';
  assert.equal(out, expected);
});

test('rego(): the simple forms of `=` and `:=` in queries and rule bodies', () => {
  assert.equal(
    rego({ query: 'x = data.a', data: '{"a": 5}' }),
    '[{"bindings":{"x":5},"expressions":[{"text":"x = data.a","value":true}]}]',
  );
  assert.equal(
    rego({ query: 'x := data.a; y = x', data: '{"a": 5}' }),
    '[{"bindings":{"x":5,"y":5},"expressions":[{"text":"x := data.a","value":true},{"text":"y = x","value":true}]}]',
  );
  assert.equal(rego({ query: 'data.a = 6', data: '{"a": 5}' }), '[]');
  assert.equal(
    rego({ modules: ['package test\np := x if { x := data.a }'], data: '{"a": 7}', query: 'data.test.p' }),
    '[{"expressions":[{"text":"data.test.p","value":7}]}]',
  );
});
