import assert from 'node:assert/strict';
import { test } from 'node:test';

import '../src/index.js';
import { compileProgram } from '../src/core/compile.js';
import { Context, Env } from '../src/core/env.js';
import { evalBody, evaluate } from '../src/core/eval.js';
import { parseJSON } from '../src/core/json.js';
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

test('the stub count builtin raises its not-implemented RegoError', () => {
  assert.throws(
    () => termValues('count(input)', { input: '[1, 2]' }),
    (err) => err.name === 'RegoError' && err.code === 'spec_rego_not_implemented',
  );
});
