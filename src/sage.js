// The SageMath experiments and their case files (pages #/experiments, #/exp/<id>, #/cases,
// #/case/<id>). The data are in content/sage/, copied unchanged by scripts/sync-sage.mjs from the
// repository SingularVector.sage; the site's texts and links are in content/experiments.yaml (Chinese)
// and content/en/experiments.yaml. All of it is computed, not proved; an experiment whose outcome is
// "evidence" is a conjecture. The rows of an experiment and the case files are loaded on demand.
import yaml from "js-yaml";

import source from "../content/sage/source.json";
import experimentIndex from "../content/sage/experiments/index.json";
import legacyRows from "../content/sage/experiments/legacy-comparison.json";
import caseIndex from "../content/sage/cases/index.json";
import textSource from "../content/experiments.yaml?raw";
import englishSource from "../content/en/experiments.yaml?raw";
import { lang } from "./i18n.js";
import { ospShape } from "./sage-format.js";

export { source as sageSource, legacyRows };

const recordModules = import.meta.glob(["../content/sage/experiments/*.json", "!../content/sage/experiments/index.json", "!../content/sage/experiments/legacy-comparison.json"]);
const caseModules = import.meta.glob(["../content/sage/cases/*.json", "!../content/sage/cases/index.json"]);

const texts = yaml.load(textSource) ?? {};
const english = yaml.load(englishSource) ?? {};
/** The fields with a Chinese and an English text. */
export const TEXT_FIELDS = ["title", "question", "statement", "method", "scale", "result", "note"];

const meta = new Map(experimentIndex.map(entry => [entry.id, entry]));
export const experiments = (texts.experiments ?? []).filter(entry => meta.has(entry.id)).map(entry => {
  const data = meta.get(entry.id);
  const result = {
    id: entry.id,
    outcome: data.outcome,
    reproduce: data.reproduce,
    generatedAt: data.generated_at,
    software: data.software ?? {},
    rows: data.rows,
    concepts: entry.concepts ?? [],
    items: entry.items ?? [],
    computations: entry.computations ?? [],
    paper: entry.paper ?? [],
    errata: entry.errata ?? [],
  };
  for (const key of TEXT_FIELDS) {
    const zh = entry[key], en = english.experiments?.[entry.id]?.[key];
    Object.defineProperty(result, key, { get: () => (lang === "en" && en ? en : zh), enumerable: true });
  }
  return result;
});
export const experimentById = new Map(experiments.map(entry => [entry.id, entry]));

const loadedRecords = new Map();
/** The full record of an experiment (with its rows), or null. */
export function loadRecord(id) {
  if (!loadedRecords.has(id)) {
    const loader = recordModules[`../content/sage/experiments/${id}.json`];
    loadedRecords.set(id, loader ? loader().then(module => module.default) : Promise.resolve(null));
  }
  return loadedRecords.get(id);
}

/** The case files: index entries with N, M and the sign of β. */
export const cases = caseIndex.map(entry => ({
  ...entry,
  ...ospShape(entry.algebra),
  plus: entry.beta.includes("+"),
}));
export const caseById = new Map(cases.map(entry => [entry.id, entry]));

const loadedCases = new Map();
export function loadCase(id) {
  if (!loadedCases.has(id)) {
    const loader = caseModules[`../content/sage/cases/${id}.json`];
    loadedCases.set(id, loader ? loader().then(module => module.default) : Promise.resolve(null));
  }
  return loadedCases.get(id);
}

/** The note of a case page in the current language (Markdown), or "". */
export const caseNote = id => (lang === "en" && english.case_notes?.[id]) || texts.case_notes?.[id] || "";

/** The concepts of a case: conjecture-8 for δ+ε, proposition-9 for δ−ε, and those of case_concepts. */
export const caseConcepts = entry => [...new Set([entry.plus ? "conjecture-8" : "proposition-9", ...(texts.case_concepts?.[entry.id] ?? [])])];

function index(list, keys) {
  const map = new Map();
  for (const entry of list) for (const key of keys(entry)) {
    if (!map.has(key)) map.set(key, []);
    map.get(key).push(entry);
  }
  return map;
}
export const experimentsByConcept = index(experiments, entry => entry.concepts);
export const experimentsByComputation = index(experiments, entry => entry.computations);
export const experimentsByItem = index(experiments, entry => entry.items);
export const casesByConcept = index(cases, caseConcepts);
