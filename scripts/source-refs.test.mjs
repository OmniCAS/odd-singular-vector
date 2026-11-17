import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import vm from 'node:vm';
import yaml from 'js-yaml';

// src/papers.js without its imports, in a context with the data it needs.
function load(names) {
  const source = fs.readFileSync(new URL('../src/papers.js', import.meta.url), 'utf8').replace(/^import .*;$/gm, '').replace(/export /g, '');
  const context = {
    byId: new Map(), tr: (zh) => zh, yaml,
    papersSource: fs.readFileSync(new URL('../content/papers.yaml', import.meta.url), 'utf8'),
    paperIndex: JSON.parse(fs.readFileSync(new URL('../content/paper-index.json', import.meta.url), 'utf8')),
  };
  vm.createContext(context);
  vm.runInContext(`${source}\n${names.map(name => `this.${name} = ${name};`).join('\n')}`, context);
  return context;
}

test('citations of the paper find the page of each numbered item, equation and section', () => {
  const { sourceRefs } = load(['sourceRefs']);
  const refs = sources => JSON.parse(JSON.stringify(sourceRefs({ sources }))).map(r => [r.label, r.page]);
  assert.deepEqual(refs(['LLW 2019 Theorem 1']), [['Theorem 1', 4]]);
  assert.deepEqual(refs(['LLW 2019 Example 10']), [['Example 10', 9]]);
  assert.deepEqual(refs(['LLW 2019 Corollary 3']), [['Corollary 3', 5]]);
  assert.deepEqual(refs(['LLW 2019 式 (3)–(7)']).map(r => r[1]), [3, 3, 3, 3, 3]);
  assert.deepEqual(refs(['LLW 2019 式 (13)–(15)']).map(r => r[1]), [6, 7, 7]);
  assert.deepEqual(refs(['LLW 2019 §2.3']), [['§2.3', 6]]);
  assert.deepEqual(refs(['LLW 2019 §2.1', 'Lemma 4']).map(r => r[1]), [2, 6]);
  assert.deepEqual(refs(['LLW 2019 Lemma 99']), [['Lemma 99', null]]);
  // A book without a file: the citation is recognised, there is no page.
  assert.deepEqual(refs(['Cheng–Wang 2012 Ch. 1']), [['Ch. 1', null]]);
});

test('every source of the registry that cites the paper has a page', () => {
  const { sourceRefs } = load(['sourceRefs']);
  const registry = yaml.load(fs.readFileSync(new URL('../content/registry.yaml', import.meta.url), 'utf8'));
  for (const concept of registry.concepts) {
    for (const ref of JSON.parse(JSON.stringify(sourceRefs({ sources: concept.sources })))) {
      if (ref.paper?.id === 'llw-2019') assert.ok(ref.page, `${concept.id}: ${ref.text}`);
    }
  }
});

test('source lists keep the original wording, one row per declared source', () => {
  const { sourceDisplayRefs, sourceRefs } = load(['sourceDisplayRefs', 'sourceRefs']);
  const sources = ['LLW 2019 式 (3)–(7)', 'LLW 2019 Example 2', 'LLW 2019 式 (3)–(7)'];
  const rows = JSON.parse(JSON.stringify(sourceDisplayRefs({ sources })));
  assert.deepEqual(rows.map(r => r.text), sources, 'separate declared rows must not be deduplicated');
  assert.deepEqual(rows.map(r => r.page), [3, 5, 3]);
  assert.equal(sourceRefs({ sources }).length, 11, 'all equation targets remain available');
});
