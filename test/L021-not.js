// L021-not: negation holds for undefined and false, captures nested refs outside it, and binds nothing.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const q = (query, extra = {}) => rego({ query, ...extra });
const one = (text) => `[{"expressions":[{"text":${JSON.stringify(text)},"value":true}]}]`;

test('undefined and false hold, every other value does not', () => {
  assert.equal(q('not false'), one('not false'));
  assert.equal(q('not input.missing'), one('not input.missing'));
  assert.equal(q('not 1 = 2'), one('not 1 = 2'));
  assert.equal(q('not true'), '[]');
  assert.equal(q('not 0'), '[]');
  assert.equal(q('not null'), '[]');
  assert.equal(q('not [false]'), '[]');
});

test('refs nested in a call or composite are captured outside the negation', () => {
  assert.equal(q('not input.missing < 1'), '[]');
  assert.equal(q('not [input.missing]'), '[]');
  assert.equal(q('not input.missing = 1'), one('not input.missing = 1'));
});

test('a body binds a negated variable first, and negation binds nothing', () => {
  assert.match(q('not x = 2; x = 1'), /"x":1/);
  assert.throws(() => q('not x = 1'), (err) => err.code === 'rego_unsafe_var_error');
  assert.throws(
    () => q('x := 1; not x := 2'),
    (err) => err.message === 'cannot assign vars inside negated expression',
  );
});

test('rules and functions under a negation', () => {
  const modules = ['package t\nf(x) := x\np if { not data.t.f(false) }\nq if { not data.t.f(true) }'];
  assert.match(rego({ modules, query: 'data.t.p = x' }), /"x":true/);
  assert.equal(rego({ modules, query: 'data.t.q = x' }), '[]');
});
