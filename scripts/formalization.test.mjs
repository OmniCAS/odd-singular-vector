import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";

import yaml from "js-yaml";

import {
  PAPER_ID, PAPER_STATUS, siteIndex, certifiedTargets, challengeConfig, challengeStatements, closure, conceptIndex, coverage,
  matchesQuery, paperPage, paperRefKey, sourceURL, statusClass, statusLabel,
} from "../formalization/model.js";
import { checkAgainstCheckout, checkComputations, checkFormalization, checkLeanConcepts, checkLeanMarks, leanCheckout, siteTexts } from "./check_formalization.mjs";

const data = JSON.parse(readFileSync(new URL("../lean/docs/formalization.json", import.meta.url), "utf8"));
const registry = yaml.load(readFileSync(new URL("../content/registry.yaml", import.meta.url), "utf8"));
const paperIndex = JSON.parse(readFileSync(new URL("../content/paper-index.json", import.meta.url), "utf8"));
const conceptIds = new Set(registry.concepts.map(concept => concept.id));
const byId = new Map(data.items.map(item => [item.id, item]));
const leanConcepts = yaml.load(readFileSync(new URL("../content/lean-concepts.yaml", import.meta.url), "utf8"));
const leanConceptsEnglish = yaml.load(readFileSync(new URL("../content/en/lean-concepts.yaml", import.meta.url), "utf8"));
const computations = yaml.load(readFileSync(new URL("../content/computations.yaml", import.meta.url), "utf8"));

test("the committed registry passes the checks", () => {
  assert.deepEqual(checkFormalization(data, conceptIds), []);
});

test("the checks report broken references", () => {
  const broken = structuredClone(data);
  broken.items[0].concepts = ["no-such-concept"];
  broken.items[1].uses = ["no-such-item"];
  broken.items[2].summary = "see [[missing-concept]] and \\(\\frac{1\\)";
  broken.paperItems[0].items = ["no-such-item"];
  broken.paperItems[1].status = "done";
  const errors = checkFormalization(broken, conceptIds).join("\n");
  assert.match(errors, /unknown concept no-such-concept/);
  assert.match(errors, /uses unknown item no-such-item/);
  assert.match(errors, /\[\[missing-concept\]\] is not a concept of the site/);
  assert.match(errors, /formula does not render/);
  assert.match(errors, /refers to unknown item no-such-item/);
  assert.match(errors, /unknown status done/);
});

test("the checks report a dependency cycle", () => {
  const broken = structuredClone(data);
  const first = broken.items.find(item => (item.uses ?? []).length);
  broken.items.find(item => item.id === first.uses[0]).uses = [first.id];
  assert.match(checkFormalization(broken, conceptIds).join("\n"), /dependency cycle/);
});

test("a certified target must belong to a proved item and sit in a Challenge file", () => {
  const broken = structuredClone(data);
  broken.items.find(item => certifiedTargets(item).length).status = "stated";
  assert.match(checkFormalization(broken, conceptIds).join("\n"), /certified but its status is stated/);
  const moved = structuredClone(data);
  const proved = moved.items.find(item => certifiedTargets(item).length);
  proved.certified = [proved.lean.find(entry => !entry.file.startsWith("Challenge/")).name];
  assert.match(checkFormalization(moved, conceptIds).join("\n"), /is not in a Challenge file/);
});

test("the line numbers of the registry point at the declarations in lean/", () => {
  assert.deepEqual(checkAgainstCheckout(data, leanCheckout), []);
  const moved = structuredClone(data);
  moved.items.find(item => item.lean?.length).lean[0].line += 1;
  assert.match(checkAgainstCheckout(moved, leanCheckout).join("\n"), /is not at lean\//);
});

test("each certified target is listed in the comparator configuration the site names", () => {
  // Challenge/OspExistence.lean is checked by comparator/osp-existence.json.
  const existence = data.items.find(item => certifiedTargets(item).some(name => /hwvO_ne_zero$/.test(name)));
  if (existence) assert.equal(challengeConfig(existence, "OddSingularVector.hwvO_ne_zero"), "comparator/osp-existence.json");
  // A target moved to a Challenge file whose configuration does not list it is reported.
  const wrong = structuredClone(data);
  const item = wrong.items.find(entry => certifiedTargets(entry).length);
  const other = wrong.items.flatMap(entry => certifiedTargets(entry).map(name => ({ entry, name })))
    .find(({ entry, name }) => challengeConfig(entry, name) !== challengeConfig(item, certifiedTargets(item)[0]));
  const declaration = other.entry.lean.find(entry => entry.name === other.name);
  item.certified = [...certifiedTargets(item), other.name];
  item.lean.push({ ...declaration, file: item.lean.find(entry => entry.name === certifiedTargets(item)[0]).file });
  assert.match(checkAgainstCheckout(wrong, leanCheckout).join("\n"), /does not list/);
});

test("the three states: certified, stated only, and the rest", () => {
  const statements = challengeStatements(data);
  const short = ({ entry }) => entry.name.replace("OddSingularVector.", "");
  // Theorem 1 in six statements, each either certified or stated only.
  const theorem1 = ["primitive_S_smul_hwv", "hasWeight_S_smul_hwv", "hwv_ne_zero", "theorem_1_singular", "theorem_1_unique", "theorem_1_hom"];
  const certified = statements.certified.map(short), stated = statements.stated.map(short);
  for (const name of theorem1) assert.ok(certified.includes(name) !== stated.includes(name), name);
  // The first half has been certified since the first comparator run (comparator/singular.json).
  for (const name of ["primitive_S_smul_hwv", "hasWeight_S_smul_hwv"]) assert.ok(certified.includes(name), name);
  for (const { item, entry } of statements.certified) {
    assert.equal(item.status, "proved");
    assert.match(challengeConfig(item, entry.name), /^comparator\/[a-z0-9]+(?:-[a-z0-9]+)*\.json$/);
  }
  for (const { item } of statements.stated) assert.deepEqual(certifiedTargets(item), []);
  assert.equal(statements.certified.length, data.source.certifiedTargets);
  // The labels keep them apart.
  // A stated item for the labels (the registry may have none left).
  const proved = byId.get("thm-1-primitive"), definition = byId.get("def-uea"), planned = byId.get("plan-later");
  const open = { ...byId.get("thm-1-unique"), status: "stated", certified: undefined };
  assert.equal(new Set([proved, open, definition, planned].map(statusLabel)).size, 4);
  assert.match(statusLabel(proved), /comparator/);
  assert.equal(statusLabel(open), "Stated, not proved");
  assert.equal(statusClass(proved), "certified");
  assert.equal(statusClass(open), "stated");
  assert.equal(statusClass(definition), "definition");
});

test("the state marks of the site's texts name declarations of the registry", () => {
  assert.deepEqual(checkLeanMarks(data, siteTexts()), []);
  assert.match(checkLeanMarks(data, [["x.md", "see {{lean:no_such_theorem}}"]]).join("\n"), /\{\{lean:no_such_theorem\}\} is not a declaration/);
});

test("source links point at the exported commit", () => {
  const entry = data.items[0].lean[0];
  assert.equal(sourceURL(data, entry),
    `https://github.com/${data.repository}/blob/${data.source.commit}/${data.path ? `${data.path}/` : ""}${entry.file}#L${entry.line}`);
  assert.equal(sourceURL({ repository: "o/r", path: "lean", source: { commit: "c" } }, { file: "A.lean", line: 3 }),
    "https://github.com/o/r/blob/c/lean/A.lean#L3");
});

test("search matches titles, paper numbers and Lean names", () => {
  const item = byId.get("thm-1-unique");
  assert.ok(matchesQuery(item, ""));
  assert.ok(matchesQuery(item, "theorem 1"));
  assert.ok(matchesQuery(item, "theorem_1_unique"));
  assert.ok(!matchesQuery(item, "kac"));
});

test("paper labels map to keys of the paper index", () => {
  assert.equal(paperRefKey("Theorem 1"), "theorem 1");
  assert.equal(paperRefKey("Example 10"), "example 10");
  assert.equal(paperRefKey("(3)–(7)"), "eq 3");
  assert.equal(paperRefKey("(14), (15)"), "eq 14");
  assert.equal(paperRefKey("§2.1 记号"), "section 2.1");
  assert.equal(paperRefKey("论文默认使用"), null);
  const labels = paperIndex[PAPER_ID].labels;
  assert.equal(paperPage(labels, "Theorem 1"), 4);
  assert.equal(paperPage(labels, "Example 10"), 9);
  assert.equal(paperPage({ "chapter 2": 2 }, "§2.5"), 2);
  // Every numbered item of the inventory has a page.
  for (const entry of data.paperItems) assert.ok(paperPage(labels, entry.label), entry.label);
});

test("the main page gets the concept index, the paper inventory with pages and the counts by state", () => {
  const index = siteIndex(data, paperIndex[PAPER_ID].labels, {}, leanConcepts.concepts);
  assert.deepEqual(index.concepts, conceptIndex(data, {}, leanConcepts.concepts));
  assert.equal(index.paper.id, PAPER_ID);
  assert.equal(index.paper.items.length, data.paperItems.length);
  assert.equal(index.source.certifiedTargets, challengeStatements(data).certified.length);
  assert.equal(index.source.statedStatements, challengeStatements(data).stated.length);
  const theorem = index.paper.items.find(entry => entry.label === "Theorem 1");
  assert.equal(theorem.page, 4);
  // Each item of Theorem 1 carries its state from the registry.
  for (const item of theorem.items) {
    const source = byId.get(item.id);
    assert.equal(item.certified, certifiedTargets(source).length > 0, item.id);
    assert.equal(item.status, source.status, item.id);
  }
  assert.ok(theorem.items.find(item => item.id === "thm-1-primitive").certified);
});

test("the dependency closure of Theorem 1 contains both halves", () => {
  const uses = closure(byId, "thm-1-hom", "uses");
  for (const id of ["thm-1-singular", "thm-1-unique", "thm-1-primitive", "def-verma", "def-formula", "def-uea"]) assert.ok(uses.has(id), id);
  assert.ok(!uses.has("thm-1-hom"));
  assert.ok(closure(byId, "def-uea", "usedBy").has("thm-1-hom"));
  assert.equal(closure(byId, "no-such-item", "uses").size, 0);
});

test("coverage counts the paper inventory", () => {
  const { counts, formal, total } = coverage(data.paperItems);
  assert.equal(Object.values(counts).reduce((sum, n) => sum + n, 0), data.paperItems.length);
  assert.equal(formal, counts.certified + counts.proved + counts.stated + counts.definition);
  assert.equal(total, data.paperItems.length - counts.informal);
  for (const status of Object.keys(counts)) assert.ok(status in PAPER_STATUS);
});

test("the concept index lists the items linked to a concept, with their state", () => {
  const index = conceptIndex(data, {}, leanConcepts.concepts);
  assert.ok(index["theorem-1"].some(entry => entry.id === "thm-1-primitive" && entry.certified));
  for (const entry of index["theorem-1"]) {
    assert.equal(entry.certified, certifiedTargets(byId.get(entry.id)).length > 0, entry.id);
    assert.equal(entry.status, byId.get(entry.id).status, entry.id);
  }
  for (const [concept, entries] of Object.entries(index)) {
    assert.ok(conceptIds.has(concept), concept);
    for (const entry of entries) assert.ok(byId.has(entry.id));
  }
});

test("the concept sections \"Lean 里怎么表达\" refer to existing concepts, items and declarations", () => {
  assert.deepEqual(checkLeanConcepts(data, conceptIds, leanConcepts, leanConceptsEnglish), []);
  const broken = structuredClone(leanConcepts);
  broken.concepts["no-such-concept"] = { note: "x", decls: ["Verma"] };
  broken.concepts["verma-module"].decls.push("no_such_theorem", { name: "noSuchDef", file: "OddSingularVector/Defs/GL.lean" });
  broken.concepts["enveloping-algebra"].mathlib.push({ name: "FreeAlgebra.lift" });
  broken.concepts["theorem-5"].items.push("no-such-item");
  const errors = checkLeanConcepts(data, conceptIds, broken, leanConceptsEnglish).join("\n");
  assert.match(errors, /no-such-concept: no such concept/);
  assert.match(errors, /no-such-concept: no English note/);
  assert.match(errors, /no_such_theorem is not in the registry/);
  assert.match(errors, /noSuchDef is not declared in lean\/OddSingularVector\/Defs\/GL.lean/);
  assert.match(errors, /Mathlib entry needs name, module and code/);
  assert.match(errors, /no such item no-such-item/);
});

test("the computations refer to existing concepts, items and paper items", () => {
  assert.deepEqual(checkComputations(computations, data, conceptIds), []);
  const broken = structuredClone(computations);
  broken.computations[0].concepts.push("no-such-concept");
  broken.computations[1].paper.push("Theorem 99");
  broken.computations[2].location = "elsewhere";
  const errors = checkComputations(broken, data, conceptIds).join("\n");
  assert.match(errors, /unknown concept no-such-concept/);
  assert.match(errors, /unknown paper item Theorem 99/);
  assert.match(errors, /location must be repo or research/);
});

test("a result of the paper whose linked theorems are all certified has the status lean-certified", () => {
  // Only the paper's own results (status paper or lean-certified); a classical theorem such as PBW
  // is linked to items that use it, which does not make it certified.
  for (const concept of registry.concepts) {
    const linked = (leanConcepts.concepts[concept.id]?.items ?? []).map(id => byId.get(id)).filter(item => item?.kind === "theorem");
    if (concept.kind !== "theorem" || !["paper", "lean-certified"].includes(concept.status) || !linked.length) continue;
    const allCertified = linked.every(item => certifiedTargets(item).length);
    if (allCertified) assert.equal(concept.status, "lean-certified", concept.id);
    if (concept.status === "lean-certified") assert.ok(allCertified, concept.id);
  }
});
