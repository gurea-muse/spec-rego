import assert from 'node:assert/strict';
import { test } from 'node:test';

import '../src/index.js';
import { compileProgram } from '../src/core/compile.js';
import { num } from '../src/core/number.js';
import { parseModule, parseQuery } from '../src/parser/parser.js';
import { treeNodeAt } from '../src/compiler/modules.js';

const compile = (sources, query = 'input') => {
  const modules = sources.map((src, i) => parseModule(src, i));
  return compileProgram(modules, parseQuery(query));
};

const refPath = (ref) => ref.path.map((seg) => seg.value);

test('package node exists even with no rules', () => {
  const program = compile(['package test']);
  const node = treeNodeAt(program.tree, ['test']);
  assert.ok(node !== undefined);
  assert.equal(node.rules, null);
  assert.equal(treeNodeAt(program.tree, []), program.tree);
  assert.equal(treeNodeAt(program.tree, ['nope']), undefined);
});

test('object rule set is placed at package + ground prefix', () => {
  const program = compile(['package a.b\np.q[x] := 1 if { x := "k" }']);
  const node = treeNodeAt(program.tree, ['a', 'b', 'p', 'q']);
  assert.ok(node !== undefined);
  assert.equal(node.rules.kind, 'object');
  assert.equal(node.rules.rules.length, 1);
  assert.deepEqual(node.rules.path, ['a', 'b', 'p', 'q']);
  assert.ok(treeNodeAt(program.tree, ['a', 'b', 'p']) !== undefined);
});

test('complete and set rule placement', () => {
  const program = compile(['package test\np := 1\ns contains 2']);
  assert.equal(treeNodeAt(program.tree, ['test', 'p']).rules.kind, 'complete');
  assert.equal(treeNodeAt(program.tree, ['test', 's']).rules.kind, 'set');
});

test('treeNodeAt keys numbers by their text', () => {
  const program = compile(['package test\np[1] := "one"']);
  const node = treeNodeAt(program.tree, ['test', 'p', num('1')]);
  assert.ok(node !== undefined);
  assert.equal(node.key.text, '1');
  assert.equal(treeNodeAt(program.tree, ['test', 'p', num('1.0')]), undefined);
});

test('bare name in the same package resolves to a data ref', () => {
  const program = compile(['package test\nq := 1\np if { q == 1 }']);
  const p = program.modules[0].rules[1];
  const arg = p.body[0].term.args[0];
  assert.equal(arg.kind, 'Ref');
  assert.equal(arg.head.name, 'data');
  assert.deepEqual(refPath(arg), ['test', 'q']);
});

test('count call resolves to a builtin target', () => {
  const program = compile(['package test\np if { count(input) == 1 }']);
  const call = program.modules[0].rules[0].body[0].term.args[0];
  assert.equal(call.kind, 'Call');
  assert.deepEqual(call.target, { kind: 'builtin', name: 'count' });
});

test('call of a package function resolves to a function target', () => {
  const program = compile(['package test\nf(x) := x\np if { f(1) == 1 }']);
  const call = program.modules[0].rules[1].body[0].term.args[0];
  assert.deepEqual(call.target, { kind: 'function', path: ['test', 'f'] });
  assert.equal(call.fn.head.name, 'data');
  assert.deepEqual(refPath(call.fn), ['test', 'f']);
});

test('a := left side name is not resolved', () => {
  const program = compile(['package test\nx := 5\np if { x := 1; x == 1 }']);
  const body = program.modules[0].rules[1].body;
  const assign = body[0].term;
  assert.equal(assign.args[0].kind, 'Var');
  assert.equal(assign.args[0].name, 'x');
  assert.equal(body[1].term.args[0].kind, 'Var');
});

test('import alias resolves to the imported ref', () => {
  const program = compile([
    'package lib\nq := 1',
    'package test\nimport data.lib as lib\np if { lib.q == 1 }',
  ]);
  const arg = program.modules[1].rules[0].body[0].term.args[0];
  assert.equal(arg.head.name, 'data');
  assert.deepEqual(refPath(arg), ['lib', 'q']);
});

test('a rule named data or input is a compile error (rules must not shadow)', () => {
  const isShadow = (name) => (err) => err.name === 'RegoError' && err.code === 'rego_compile_error'
    && err.message === `rules must not shadow ${name} (use a different rule name)`;
  assert.throws(() => compile(['package t\ndata.foo := 1']), isShadow('data'));
  assert.throws(() => compile(['package t\ninput := 1']), isShadow('input'));
});

test('a call that resolves to no builtin and no function is a compile error', () => {
  const isUndefined = (name) => (err) => err.name === 'RegoError' && err.code === 'rego_type_error'
    && err.message === `undefined function ${name}`;
  assert.throws(() => compile(['package test\np := f(1)']), isUndefined('f'));
  assert.throws(() => compile(['package test\np if { f(1) }']), isUndefined('f'));
  assert.throws(() => compile(['package test\np := 1'], 'data.test.p(1)'), isUndefined('data.test.p'));
  const program = compile(['package test\nf(x) := x\np := count("ab")\nq := f(1)']);
  assert.ok(program.tree !== null);
});
