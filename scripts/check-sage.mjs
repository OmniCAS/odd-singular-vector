#!/usr/bin/env node
// Checks the SageMath experiments and cases: the data in content/sage/ (copied by
// scripts/sync-sage.mjs), the texts in content/experiments.yaml and content/en/experiments.yaml, and
// what the pages do with them. Every experiment has its texts; an experiment whose outcome is
// "evidence" is called a conjecture in its title; links name existing concepts, formalization items,
// computations, experiments and cases; every formula of the texts and every TeX string of the data
// renders with KaTeX; the plain names the pages convert (src/sage-format.js) agree with the TeX the
// data give. Exit code 1 on any error.
import { existsSync, readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import katex from "katex";
import yaml from "js-yaml";

import { caseId, ospShape, paperWordTeX, polyTeX, rootTeX } from "../src/sage-format.js";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const read = file => readFileSync(path.join(root, file), "utf8");
const json = file => JSON.parse(read(file));
const errors = [];
const fail = message => errors.push(message);

const conceptIds = new Set(yaml.load(read("content/registry.yaml")).concepts.map(concept => concept.id));
const computationIds = new Set((yaml.load(read("content/computations.yaml")).computations ?? []).map(entry => entry.id));
const registryFile = path.join(root, "lean/docs/formalization.json");
const itemIds = existsSync(registryFile) ? new Set(JSON.parse(readFileSync(registryFile, "utf8")).items.map(item => item.id)) : null;

// The data.
const source = json("content/sage/source.json");
if (!/^[0-9a-f]{40}$/.test(source.commit ?? "")) fail("content/sage/source.json: commit is not a full hash");
for (const key of ["repository", "branch", "committed"]) if (!source[key]) fail(`content/sage/source.json: no ${key}`);

const OUTCOMES = new Set(["confirmed", "evidence", "refuted"]);
const index = json("content/sage/experiments/index.json");
const experimentIds = new Set(index.map(entry => entry.id));
const records = new Map();
for (const entry of index) {
  const file = `content/sage/experiments/${entry.id}.json`;
  if (!existsSync(path.join(root, file))) { fail(`${file}: missing`); continue; }
  const record = json(file);
  records.set(entry.id, record);
  for (const key of ["id", "question", "method", "scale", "result", "outcome", "reproduce", "generated_at", "software", "rows"])
    if (record[key] == null) fail(`${file}: no field ${key}`);
  if (!OUTCOMES.has(record.outcome)) fail(`${file}: unknown outcome ${record.outcome}`);
  if (record.rows?.length !== entry.rows) fail(`${file}: ${record.rows?.length} rows, the index says ${entry.rows}`);
}

const caseIndex = json("content/sage/cases/index.json");
const caseIds = new Set(caseIndex.map(entry => entry.id));
const caseFiles = readdirSync(path.join(root, "content/sage/cases")).filter(name => name.endsWith(".json") && name !== "index.json").map(name => name.slice(0, -5));
for (const id of caseFiles) if (!caseIds.has(id)) fail(`content/sage/cases/${id}.json: not in the index`);

// TeX of the data.
let formulas = 0;
const renders = (where, source) => {
  formulas += 1;
  try { katex.renderToString(String(source), { throwOnError: true, strict: "ignore" }); }
  catch (error) { fail(`${where}: TeX does not render: ${String(source).slice(0, 60)} (${error.message.split("\n")[0]})`); }
};
for (const entry of caseIndex) {
  const file = `content/sage/cases/${entry.id}.json`;
  if (!existsSync(path.join(root, file))) { fail(`${file}: missing`); continue; }
  const data = json(file);
  if (caseId(data.algebra, data.beta) !== entry.id) fail(`${file}: the id does not match ${data.algebra}, ${data.beta}`);
  if (!ospShape(data.algebra)) fail(`${file}: algebra ${data.algebra} is not osp(M|2N)`);
  if (rootTeX(data.beta) !== data.beta_latex) fail(`${file}: beta ${data.beta} does not convert to its beta_latex`);
  for (const key of ["statements", "hyperplane", "rho_latex", "simple_roots_latex", "pbw_order", "f_beta_coefficient", "symbol_blocks"])
    if (data[key] == null) fail(`${file}: no field ${key}`);
  if (Boolean(data.terms_omitted) !== (data.terms == null)) fail(`${file}: terms_omitted does not match terms`);
  if (data.terms && data.terms.length !== data.n_terms) fail(`${file}: ${data.terms.length} terms, n_terms ${data.n_terms}`);
  if (ospShape(data.algebra) && data.rho_latex.length !== ospShape(data.algebra).N + Math.floor(ospShape(data.algebra).M / 2)) fail(`${file}: ρ has ${data.rho_latex.length} coordinates`);
  const where = `${file}`;
  [data.algebra_latex, data.beta_latex, data.hyperplane.latex, data.f_beta_coefficient.latex, ...data.rho_latex, ...data.simple_roots_latex,
    ...data.pbw_order.map(letter => letter.latex), ...(data.terms ?? []).flatMap(term => [term.latex, term.coefficient.latex])]
    .forEach(tex => renders(where, tex));
}

const rowsOf = id => records.get(id)?.rows ?? [];
for (const row of rowsOf("conjecture-8")) {
  if (rootTeX(row.beta) !== row.beta_latex) fail(`conjecture-8: beta ${row.beta} does not convert to ${row.beta_latex}`);
  if (!ospShape(row.algebra)) fail(`conjecture-8: algebra ${row.algebra}`);
  renders("conjecture-8", polyTeX(row.hyperplane));
}
for (const row of rowsOf("llw-formula")) renders("llw-formula", rootTeX(row.beta));
for (const row of rowsOf("example-10")) {
  if (!row.monomial_misprinted && paperWordTeX(row.printed_monomial) !== row.monomial_latex) fail(`example-10: term ${row.term}: the printed word does not convert to monomial_latex`);
  if (paperWordTeX(row.monomial) !== row.monomial_latex) fail(`example-10: term ${row.term}: the word does not convert to monomial_latex`);
  [row.monomial_latex, row.printed_coefficient_latex, row.computed_coefficient_latex, paperWordTeX(row.printed_monomial)].forEach(tex => renders("example-10", tex));
}
for (const row of rowsOf("singular-vectors")) if (!caseIds.has(row.id)) fail(`singular-vectors: case ${row.id} has no file`);
for (const row of rowsOf("gl-so-factorisation")) for (const a of row.A) [a.A_latex, a.delta_letters_latex || "1"].forEach(tex => renders("gl-so-factorisation", tex));
for (const row of rowsOf("fbeta-coefficient")) {
  renders("fbeta-coefficient", row.computed_latex);
  for (const r of row.roots) [r.gamma_latex, r.factor_latex].forEach(tex => renders("fbeta-coefficient", tex));
}

// The texts.
const texts = yaml.load(read("content/experiments.yaml")) ?? {};
const english = yaml.load(read("content/en/experiments.yaml")) ?? {};
const TEXT_FIELDS = ["title", "question", "statement", "method", "scale", "result", "note"];
const REQUIRED = ["title", "question", "method", "scale", "result"];
const mathPattern = /\\\[([\s\S]*?)\\\]|\\\(([\s\S]*?)\\\)/g;
function checkText(where, text, { en = false } = {}) {
  const value = String(text ?? "");
  for (const match of value.matchAll(mathPattern)) renders(where, (match[1] ?? match[2]).trim());
  const prose = value.replace(/```[\s\S]*?```/g, "").replace(/`[^`\n]*`/g, "");
  for (const [, id] of prose.matchAll(/\[\[([^\]|]+)(?:\|[^\]]+)?\]\]/g)) if (!conceptIds.has(id.trim())) fail(`${where}: [[${id}]] is not a concept`);
  for (const [, id] of prose.matchAll(/\(#\/exp\/([a-z0-9-]+)\)/g)) if (!experimentIds.has(id)) fail(`${where}: link to unknown experiment ${id}`);
  for (const [, id] of prose.matchAll(/\(#\/case\/([a-z0-9-]+)\)/g)) if (!caseIds.has(id)) fail(`${where}: link to unknown case ${id}`);
  for (const [, id] of prose.matchAll(/#\/computations\?at=([a-z0-9-]+)/g)) if (!computationIds.has(id)) fail(`${where}: link to unknown computation ${id}`);
  if ((value.match(/\\\(/g) ?? []).length !== (value.match(/\\\)/g) ?? []).length) fail(`${where}: unbalanced \\( \\)`);
  if (en && /[一-鿿]/.test(prose.replace(mathPattern, ""))) fail(`${where}: Chinese characters in the English text`);
}
const ordered = (texts.experiments ?? []).map(entry => entry.id);
for (const id of experimentIds) if (!ordered.includes(id)) fail(`experiment ${id} has no texts in content/experiments.yaml`);
let englishMissing = 0;
for (const entry of texts.experiments ?? []) {
  const where = `experiments.yaml ${entry.id}`;
  const record = records.get(entry.id);
  if (!record) { fail(`${where}: no data content/sage/experiments/${entry.id}.json`); continue; }
  for (const key of REQUIRED) if (!entry[key]) fail(`${where}: no ${key}`);
  for (const key of TEXT_FIELDS) if (entry[key]) checkText(`${where}.${key}`, entry[key]);
  for (const id of entry.concepts ?? []) if (!conceptIds.has(id)) fail(`${where}: unknown concept ${id}`);
  for (const id of entry.computations ?? []) if (!computationIds.has(id)) fail(`${where}: unknown computation ${id}`);
  if (itemIds) for (const id of entry.items ?? []) if (!itemIds.has(id)) fail(`${where}: unknown formalization item ${id}`);
  const en = english.experiments?.[entry.id] ?? {};
  for (const key of TEXT_FIELDS) {
    if (entry[key] && !en[key]) englishMissing += 1;
    if (en[key]) checkText(`en/experiments.yaml ${entry.id}.${key}`, en[key], { en: true });
    if (en[key] && !entry[key]) fail(`en/experiments.yaml ${entry.id}.${key}: no Chinese text`);
  }
  // A guess is called one: in the title, in both languages.
  if (record.outcome === "evidence") {
    if (!/猜测/.test(entry.title)) fail(`${where}: the outcome is evidence, the title must say 猜测`);
    if (en.title && !/[Cc]onjecture/.test(en.title)) fail(`en/experiments.yaml ${entry.id}: the outcome is evidence, the title must say conjecture`);
  }
}
for (const id of Object.keys(english.experiments ?? {})) if (!ordered.includes(id)) fail(`en/experiments.yaml: ${id} is not an experiment`);
for (const [kind, map] of [["case_notes", texts.case_notes], ["case_concepts", texts.case_concepts], ["en case_notes", english.case_notes]])
  for (const id of Object.keys(map ?? {})) if (!caseIds.has(id)) fail(`${kind}: ${id} is not a case`);
for (const [id, list] of Object.entries(texts.case_concepts ?? {})) for (const concept of list) if (!conceptIds.has(concept)) fail(`case_concepts ${id}: unknown concept ${concept}`);
for (const [id, note] of Object.entries(texts.case_notes ?? {})) checkText(`case_notes ${id}`, note);
for (const [id, note] of Object.entries(english.case_notes ?? {})) checkText(`en case_notes ${id}`, note, { en: true });

// Links to experiments and cases elsewhere on the site (concept pages, guides, computations).
const linkFiles = ["content/concepts", "content/en/concepts", "content/overview", "content/en/overview"]
  .flatMap(dir => readdirSync(path.join(root, dir)).filter(name => name.endsWith(".md")).map(name => `${dir}/${name}`))
  .concat(["content/computations.yaml", "content/en/computations.yaml"]);
for (const file of linkFiles) {
  const text = read(file);
  for (const [, id] of text.matchAll(/#\/exp\/([a-z0-9-]+)/g)) if (!experimentIds.has(id)) fail(`${file}: link to unknown experiment ${id}`);
  for (const [, id] of text.matchAll(/#\/case\/([a-z0-9-]+)/g)) if (!caseIds.has(id)) fail(`${file}: link to unknown case ${id}`);
}

for (const message of errors) console.log(`error: ${message}`);
console.log(`sage: ${index.length} experiments, ${caseIndex.length} cases, ${formulas} formulas rendered, ${englishMissing} English texts missing, ${errors.length} errors`);
process.exit(errors.length ? 1 : 0);
