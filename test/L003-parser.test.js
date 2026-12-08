import assert from 'node:assert/strict';
import { test } from 'node:test';

import '../src/lang/in.js';
import { parseModule, parseQuery } from '../src/parser/parser.js';

const mod = (src) => parseModule(src, 0);
const isParseError = (err) => err.name === 'RegoError' && err.code === 'rego_parse_error';
const isNotImplemented = (err) => err.name === 'RegoError' && err.code === 'spec_rego_not_implemented';

test('complete rule kinds and package ref', () => {
  const m = mod('package test\np := 1\nq if { p == 1 }');
  assert.equal(m.kind, 'Module');
  assert.equal(m.package.head.name, 'data');
  assert.deepEqual(m.package.path.map((s) => s.value), ['test']);
  assert.equal(m.rules[0].kind, 'complete');
  assert.equal(m.rules[0].value.value.text, '1');
  assert.equal(m.rules[1].kind, 'complete');
  assert.equal(m.rules[1].value, null);
  assert.equal(m.rules[1].body.length, 1);
});

test('function, set, object and ref kinds', () => {
  const m = mod('package t\nf(x) := x + 1\ns contains 1\no[k] := 2\nr[x].q := 3');
  assert.deepEqual(m.rules.map((r) => r.kind), ['function', 'set', 'object', 'ref']);
  assert.equal(m.rules[0].args.length, 1);
  assert.equal(m.rules[1].key.value.text, '1');
  assert.equal(m.rules[2].key.name, 'k');
});

test('default rule and else chain', () => {
  const m = mod('package t\ndefault p := 0\np := 1 if { input.x } else := 2 if { input.y } else := 3');
  assert.equal(m.rules[0].default, true);
  assert.equal(m.rules[0].value.value.text, '0');
  const r = m.rules[1];
  assert.equal(r.else.value.value.text, '2');
  assert.equal(r.else.else.value.value.text, '3');
  assert.equal(r.else.else.else, null);
});

test('imports decide logic', () => {
  const m = mod('package t\nimport rego.v2\nimport future.keywords.and\nimport data.foo as bar\np := 1');
  assert.deepEqual(m.logic, ['and', 'or']);
  assert.equal(m.imports[2].alias, 'bar');
  assert.equal(m.imports[2].path.head.name, 'data');
  const m2 = mod('package t\nimport future.keywords.or\np := 1');
  assert.deepEqual(m2.logic, ['or']);
});

test('keyword ref segments', () => {
  const q = parseQuery('data.foo.if == 1');
  assert.equal(q[0].term.kind, 'Call');
  const seg = q[0].term.args[0];
  assert.equal(seg.kind, 'Ref');
  assert.deepEqual(seg.path.map((s) => s.value), ['foo', 'if']);
  const m = mod('package t\nas.foo := 1');
  assert.equal(m.rules[0].ref.head.name, 'as');
});

test('keyword rule heads right before a dot', () => {
  for (const kw of ['default', 'else', 'false', 'if', 'null', 'true']) {
    const m = mod(`package t\n${kw}.foo := 1`);
    assert.equal(m.rules[0].default, false, kw);
    assert.equal(m.rules[0].kind, 'complete', kw);
    assert.equal(m.rules[0].ref.head.name, kw, kw);
    assert.deepEqual(m.rules[0].ref.path.map((s) => s.value), ['foo'], kw);
    assert.equal(m.rules[0].value.value.text, '1', kw);
  }
  // A bare keyword is not a rule name, and `default p` stays a default rule.
  assert.throws(() => mod('package t\ntrue := 1'), isParseError);
  const d = mod('package t\ndefault p := 1');
  assert.equal(d.rules[0].default, true);
  assert.equal(d.rules[0].ref.head.name, 'p');
});

test('default marker before a keyword head name', () => {
  const m = mod('package t\ndefault default.foo(_) := 42');
  assert.equal(m.rules[0].default, true);
  assert.equal(m.rules[0].kind, 'function');
  assert.equal(m.rules[0].ref.head.name, 'default');
  assert.deepEqual(m.rules[0].ref.path.map((s) => s.value), ['foo']);
  assert.equal(m.rules[0].args.length, 1);
  assert.equal(m.rules[0].value.value.text, '42');
});

test('keyword refs at the start of a body expression', () => {
  for (const kw of ['default', 'else', 'false', 'if', 'null', 'true']) {
    const q = parseQuery(`${kw}.foo == 1`);
    const seg = q[0].term.args[0];
    assert.equal(seg.kind, 'Ref', kw);
    assert.equal(seg.head.name, kw, kw);
    assert.deepEqual(seg.path.map((s) => s.value), ['foo'], kw);
  }
  const m = mod('package t\np if { default.foo == 1; foo.default == 2 }');
  assert.equal(m.rules[0].body.length, 2);
});

test('rule without body, and p if {} has null value', () => {
  const m = mod('package t\np := 1\nq if {}');
  assert.deepEqual(m.rules[0].body, []);
  assert.equal(m.rules[1].value, null);
  assert.deepEqual(m.rules[1].body, []);
});

test('query juxtaposition works, trailing semicolon fails', () => {
  const q = parseQuery('input input');
  assert.equal(q.length, 2);
  const q2 = parseQuery('x := 1 y := 2');
  assert.equal(q2.length, 2);
  assert.equal(q2[0].term.fn.head.name, 'assign');
  assert.throws(() => parseQuery('x := 1;'), isParseError);
  // An empty query parses to an empty body; refusing it is the compiler's error, not the parser's.
  assert.deepEqual(parseQuery(''), []);
});

test('body without if is a parse error, same-line juxtaposition in braces too', () => {
  assert.throws(() => mod('package t\np { input }'), isParseError);
  assert.throws(() => mod('package t\np if { input input }'), isParseError);
  const m = mod('package t\np if { input; input }');
  assert.equal(m.rules[0].body.length, 2);
});

test('with modifiers, unary minus and wildcards', () => {
  const q = parseQuery('x := -input.y with input as 1');
  assert.equal(q[0].with.length, 1);
  assert.equal(q[0].with[0].target.head.name, 'input');
  assert.deepEqual(q[0].with[0].target.path, []);
  assert.equal(q[0].term.args[1].kind, 'Call');
  assert.equal(q[0].term.args[1].fn.head.name, 'minus');
  const q2 = parseQuery('_ == _');
  const names = [q2[0].term.args[0].name, q2[0].term.args[1].name];
  assert.ok(names[0].startsWith('_$') && names[1].startsWith('_$') && names[0] !== names[1]);
});

test('parenthesised term parses as before', () => {
  const q = parseQuery('(1 + 2) == 3');
  const inner = q[0].term.args[0];
  assert.equal(inner.kind, 'Call');
  assert.equal(inner.infix, '+');
  assert.deepEqual(inner.args.map((a) => a.value.text), ['1', '2']);
});

test('comma inside parentheses is handed to the in entry (L023 stub)', () => {
  assert.throws(() => mod('package t\np if { (0, 2 in [2]) in [true] }'), isNotImplemented);
});

test('reserved rule names and infix precedence', () => {
  // A rule named `data` parses; the modules stage refuses it (rules must not shadow data).
  const m = mod('package t\ndata.foo := 1');
  assert.equal(m.rules[0].ref.head.name, 'data');
  const q = parseQuery('1 + 2 * 3 == 7');
  const eq = q[0].term;
  assert.equal(eq.infix, '==');
  assert.equal(eq.args[0].infix, '+');
  assert.equal(eq.args[0].args[1].infix, '*');
});
