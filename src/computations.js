// The computational checks of the site (content/computations.yaml): what LeanProver computed
// exactly about the paper's claims and their extensions. They are evidence by computation, not
// proofs in Lean, and the site always labels them so ("算出来的"). English texts are in
// content/en/computations.yaml and fall back to Chinese.
import yaml from "js-yaml";

import source from "../content/computations.yaml?raw";
import englishSource from "../content/en/computations.yaml?raw";
import { lang } from "./i18n.js";

const english = yaml.load(englishSource)?.computations ?? {};
/** The fields of an entry that have an English version. */
export const TEXT_FIELDS = ["title", "claim", "scale", "result", "note"];

const data = yaml.load(source) ?? {};

export const computations = (data.computations ?? []).map(entry => {
  const result = {
    ...entry,
    concepts: entry.concepts ?? [],
    items: entry.items ?? [],
    paper: entry.paper ?? [],
    errata: entry.errata ?? [],
  };
  for (const key of TEXT_FIELDS) {
    const zh = entry[key];
    const en = english[entry.id]?.[key];
    Object.defineProperty(result, key, { get: () => (lang === "en" && en ? en : zh), enumerable: true, configurable: true });
  }
  return result;
});

export const computationById = new Map(computations.map(entry => [entry.id, entry]));

function indexBy(key) {
  const index = new Map();
  for (const entry of computations) for (const value of entry[key]) {
    if (!index.has(value)) index.set(value, []);
    index.get(value).push(entry);
  }
  return index;
}

/** Computations by concept id, by formalization item id and by label of the paper inventory. */
export const computationsByConcept = indexBy("concepts");
export const computationsByItem = indexBy("items");
export const computationsByPaperLabel = indexBy("paper");
export const computationsByErratum = indexBy("errata");

/** Where the script of a computation is: in this repository (`repo`) or in LeanProver's research directory. */
export const LOCATIONS = {
  get repo() { return lang === "en" ? "this repository" : "本仓库"; },
  get research() { return lang === "en" ? "LeanProver's research directory (not in this repository)" : "LeanProver 的研究目录（不在本仓库）"; },
};
