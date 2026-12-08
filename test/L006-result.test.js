import assert from 'node:assert/strict';
import { test } from 'node:test';

import { num } from '../src/core/number.js';
import { objectOf, setOf } from '../src/core/value.js';
import { jsonOf, resultSet } from '../src/result.js';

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
