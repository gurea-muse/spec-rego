import assert from 'node:assert/strict';
import { test } from 'node:test';

import { rego } from '../src/index.js';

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

test('count over a number is a stub builtin error under strict', () => {
  assert.throws(
    () => rego({ input: '{"x":1}', query: 'count(input.x)', strict: true }),
    (err) => err.name === 'RegoError' && err.code === 'spec_rego_not_implemented',
  );
});

test('an empty or comment-only query is a compile error, not a parse error', () => {
  const isEmptyQuery = (err) => err.name === 'RegoError' && err.code === 'rego_compile_error'
    && err.message === 'empty query cannot be compiled';
  assert.throws(() => rego({ query: '' }), isEmptyQuery);
  assert.throws(() => rego({ query: '  \n# nothing\n' }), isEmptyQuery);
});
