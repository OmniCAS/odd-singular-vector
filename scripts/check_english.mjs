// Checks the English versions in content/en/ against the Chinese sources: every layer, kind,
// status, key result and concept named in content/en/registry.yaml exists in
// content/registry.yaml; every content/en/concepts/<id>.md is a concept; every English guide is a
// guide; the formalization overlay names existing groups, sections, items and paper items; the
// English notes of content/en/lean-concepts.yaml and the computations of
// content/en/computations.yaml exist on the Chinese side; formulas render and [[links]] resolve.
// Missing English texts are fine (the site falls back to Chinese); they are only counted.
import { existsSync, readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import katex from "katex";
import yaml from "js-yaml";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const load = file => yaml.load(readFileSync(path.join(root, file), "utf8")) ?? {};
const registry = load("content/registry.yaml");
const english = existsSync(path.join(root, "content/en/registry.yaml")) ? load("content/en/registry.yaml") : {};
const errors = [];
const fail = message => errors.push(message);

const conceptIds = new Set(registry.concepts.map(concept => concept.id));
const mathPattern = /\\\[([\s\S]*?)\\\]|\\\(([\s\S]*?)\\\)/g;
const checkText = (where, text, { itemIds = null } = {}) => {
  const source = String(text ?? "");
  for (const match of source.matchAll(mathPattern)) {
    const tex = (match[1] ?? match[2]).trim();
    try { katex.renderToString(tex, { displayMode: match[1] !== undefined, throwOnError: true, strict: "ignore" }); }
    catch { fail(`${where}: formula does not render: ${tex.slice(0, 60)}`); }
  }
  const prose = source.replace(/```[\s\S]*?```/g, "").replace(/`[^`\n]*`/g, "");
  for (const [, id] of prose.matchAll(/\[\[([^\]|]+)(?:\|[^\]]+)?\]\]/g))
    if (!conceptIds.has(id.trim())) fail(`${where}: [[${id}]] is not a concept`);
  if (itemIds) for (const [, id] of prose.matchAll(/\(#\/item\/([a-z0-9-]+)\)/g))
    if (!itemIds.has(id)) fail(`${where}: link to unknown item ${id}`);
  // Chinese left in an English text (formulas and code removed).
  if (/[一-鿿]/.test(prose.replace(mathPattern, ""))) fail(`${where}: contains Chinese characters`);
};

// The registry: layers, kinds, statuses, key results, concept summaries.
const layerIds = new Set(registry.layers.map(layer => layer.id));
for (const [id, entry] of Object.entries(english.layers ?? {})) {
  if (!layerIds.has(id)) fail(`layers.${id}: no such layer`);
  checkText(`layers.${id}`, `${entry?.title ?? ""} ${entry?.summary ?? ""}`);
}
for (const id of Object.keys(english.kinds ?? {})) if (!(id in registry.kinds)) fail(`kinds.${id}: no such kind`);
for (const id of Object.keys(english.statuses ?? {})) if (!(id in registry.statuses)) fail(`statuses.${id}: no such status`);
const targetIds = new Set((registry.targets ?? []).map(target => target.id));
for (const id of Object.keys(english.targets ?? {})) if (!targetIds.has(id)) fail(`targets.${id}: no such key result`);
for (const [id, entry] of Object.entries(english.concepts ?? {})) {
  if (!conceptIds.has(id)) fail(`concepts.${id}: no such concept`);
  checkText(`concepts.${id}.summary`, entry?.summary);
}
// English versions of source entries (`sources: { <Chinese entry>: <English> }`).
const allSources = new Set(registry.concepts.flatMap(concept => (concept.sources ?? []).map(String)));
for (const key of Object.keys(english.sources ?? {})) if (!allSources.has(key)) fail(`sources["${key}"]: no concept has this source`);
const chineseSources = [...allSources].filter(source => /[一-鿿]/.test(source));
const englishSources = chineseSources.filter(source => english.sources?.[source]).length;

// Concept bodies.
const bodyDir = path.join(root, "content/en/concepts");
const bodies = existsSync(bodyDir) ? readdirSync(bodyDir).filter(name => name.endsWith(".md")) : [];
for (const name of bodies) {
  const id = name.replace(/\.md$/, "");
  if (!conceptIds.has(id)) fail(`content/en/concepts/${name}: no such concept`);
  checkText(`content/en/concepts/${name}`, readFileSync(path.join(bodyDir, name), "utf8"));
}

// Guides (content/en/overview/<name>.md for content/overview/<name>.md).
const guideDir = path.join(root, "content/overview");
const guides = new Set(readdirSync(guideDir).filter(name => name.endsWith(".md")));
const englishGuideDir = path.join(root, "content/en/overview");
const englishGuides = existsSync(englishGuideDir) ? readdirSync(englishGuideDir).filter(name => name.endsWith(".md")) : [];
for (const name of englishGuides) {
  if (!guides.has(name)) fail(`content/en/overview/${name}: no such guide`);
  checkText(`content/en/overview/${name}`, readFileSync(path.join(englishGuideDir, name), "utf8"));
}

// The formalization registry's English texts (content/en/formalization.yaml, see
// formalization/english.js) against lean/docs/formalization.json.
const registryJson = path.join(root, "lean/docs/formalization.json");
const leanEnglishFile = path.join(root, "content/en/formalization.yaml");
let leanItems = 0, leanPaper = 0, leanTotal = 0, leanPaperTotal = 0;
let itemIds = new Set();
if (existsSync(registryJson)) {
  const data = JSON.parse(readFileSync(registryJson, "utf8"));
  itemIds = new Set((data.items ?? []).map(item => item.id));
  const lean = existsSync(leanEnglishFile) ? yaml.load(readFileSync(leanEnglishFile, "utf8")) ?? {} : {};
  const groups = new Set((data.groups ?? []).map(group => group.id));
  const sections = new Set((data.paperSections ?? []).map(section => section.id));
  const labels = new Set((data.paperItems ?? []).map(entry => entry.label));
  leanTotal = itemIds.size; leanPaperTotal = labels.size;
  for (const [id, entry] of Object.entries(lean.groups ?? {})) {
    if (!groups.has(id)) fail(`formalization groups.${id}: no such group`);
    for (const key of ["title", "summary"]) checkText(`formalization groups.${id}.${key}`, entry?.[key], { itemIds });
  }
  for (const id of Object.keys(lean.sections ?? {})) if (!sections.has(id)) fail(`formalization sections.${id}: no such section`);
  for (const [id, entry] of Object.entries(lean.items ?? {})) {
    if (!itemIds.has(id)) fail(`formalization items.${id}: no such item`);
    for (const key of ["title", "summary", "notes", "paper"]) checkText(`formalization items.${id}.${key}`, entry?.[key], { itemIds });
    if (entry?.title) leanItems += 1;
  }
  for (const [label, entry] of Object.entries(lean.paperItems ?? {})) {
    if (!labels.has(label)) fail(`formalization paperItems["${label}"]: no such paper item`);
    for (const key of ["label", "title", "note"]) checkText(`formalization paperItems["${label}"].${key}`, entry?.[key], { itemIds });
    if (entry?.title) leanPaper += 1;
  }
}

// The section "Lean 里怎么表达" (content/en/lean-concepts.yaml): one English note per Chinese note.
const leanConcepts = load("content/lean-concepts.yaml").concepts ?? {};
const leanConceptsEnglish = existsSync(path.join(root, "content/en/lean-concepts.yaml")) ? load("content/en/lean-concepts.yaml").concepts ?? {} : {};
for (const [id, entry] of Object.entries(leanConceptsEnglish)) {
  if (!leanConcepts[id]?.note) fail(`lean-concepts (English) ${id}: no Chinese note to translate`);
  checkText(`lean-concepts (English) ${id}`, entry?.note, { itemIds });
}
const leanNotes = Object.values(leanConcepts).filter(entry => entry?.note).length;

// The computations (content/en/computations.yaml).
const computationIds = new Set((load("content/computations.yaml").computations ?? []).map(entry => entry.id));
const englishComputations = existsSync(path.join(root, "content/en/computations.yaml")) ? load("content/en/computations.yaml").computations ?? {} : {};
for (const [id, entry] of Object.entries(englishComputations)) {
  if (!computationIds.has(id)) fail(`computations.${id}: no such computation`);
  for (const key of ["title", "claim", "scale", "result", "note"]) checkText(`computations.${id}.${key}`, entry?.[key]);
}

// Publication notes (content/en/papers.yaml).
const paperIds = new Set((load("content/papers.yaml").papers ?? []).map(paper => paper.id));
const englishVenues = existsSync(path.join(root, "content/en/papers.yaml")) ? load("content/en/papers.yaml").venues ?? {} : {};
for (const [id, text] of Object.entries(englishVenues)) {
  if (!paperIds.has(id)) fail(`papers venues.${id}: no such paper`);
  checkText(`papers venues.${id}`, text);
}

for (const error of errors) console.error(`error: ${error}`);
const summaries = Object.values(english.concepts ?? {}).filter(entry => entry?.summary).length;
console.log(`English: ${summaries}/${conceptIds.size} concept summaries, ${bodies.length}/${conceptIds.size} concept bodies, ` +
  `${englishGuides.length}/${guides.size} guides, ${leanItems}/${leanTotal} formalization items, ${leanPaper}/${leanPaperTotal} paper items, ` +
  `${Object.keys(leanConceptsEnglish).length}/${leanNotes} Lean notes, ${Object.keys(englishComputations).length}/${computationIds.size} computations, ` +
  `${englishSources}/${chineseSources.length} sources, ${errors.length} errors.`);
process.exit(errors.length ? 1 : 0);
