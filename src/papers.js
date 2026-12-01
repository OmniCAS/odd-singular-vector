import yaml from "js-yaml";

import paperIndex from "../content/paper-index.json";
import papersSource from "../content/papers.yaml?raw";
import englishPapersSource from "../content/en/papers.yaml?raw";
import { byId } from "./data.js";
import { tr } from "./i18n.js";

// English publication notes and authors (content/en/papers.yaml). `venueText` (`authorsText`) is the note (the authors) in the current
// language: a getter, not enumerable, so that copies and JSON of a record do not depend on it.
// (scripts/source-refs.test.mjs runs this file without its imports, hence the typeof.)
const englishPapers = (typeof englishPapersSource === "string" ? yaml.load(englishPapersSource) : null) ?? {};
const englishVenues = englishPapers.venues ?? {};
const englishAuthors = englishPapers.authors ?? {};

export const papers = yaml.load(papersSource).papers.map((paper) => Object.defineProperties({
  ...paper,
  cite: paper.cite ?? [],
  pages: paperIndex[paper.id]?.pages ?? null,
  labels: paperIndex[paper.id]?.labels ?? {},
}, {
  venueText: { get: () => tr(paper.venue, englishVenues[paper.id] ?? paper.venue), enumerable: false },
  authorsText: { get: () => tr(paper.authors, englishAuthors[paper.id] ?? paper.authors), enumerable: false },
}));

export const paperById = new Map(papers.map((paper) => [paper.id, paper]));

const prefixes = papers
  .flatMap((paper) => paper.cite.map((cite) => [cite, paper]))
  .sort((a, b) => b[0].length - a[0].length);

const KIND = {
  theorem: "theorem", theorems: "theorem", thm: "theorem",
  proposition: "proposition", propositions: "proposition", prop: "proposition",
  lemma: "lemma", lemmas: "lemma",
  corollary: "corollary", corollaries: "corollary", cor: "corollary",
  definition: "definition", definitions: "definition", def: "definition",
  example: "example", examples: "example",
  remark: "remark", remarks: "remark",
  conjecture: "conjecture",
};
const NUM = "(?:[A-Z]\\.)?\\d+(?:\\.\\d+)*";
const LABEL = new RegExp(
  [
    `(Theorems?|Thm\\.?|Propositions?|Prop\\.?|Lemmas?|Corollar(?:y|ies)|Cor\\.?|Definitions?|Def\\.?|Examples?|Remarks?|Conjecture)\\s*(${NUM})`,
    `§\\s*(${NUM})`,
    "(?:Appendix|附录)\\s*([A-Z])(?![a-z])",
    "Ch(?:apter|\\.)\\s*(\\d+)",
    "(?:式|[Ee]q\\.)\\s*\\((\\d+(?:\\.\\d+)*)\\)",
    "Problem\\s*\\(([a-z])\\)",
  ].join("|"),
);
// A bare label continues the citation of the previous source item ("Remark 2.9" after "Chen–Hu v10 Definition 2.8").
const CONTINUATION = /^(Theorems?|Thm|Propositions?|Prop|Lemmas?|Corollar|Cor|Definitions?|Examples?|Remarks?|Conjecture|§|Appendix|附录|Ch\.)/;

function chapterPage(labels, n) {
  const candidates = [labels[`chapter ${n}`], labels[`section ${n}.1`]].filter(Boolean);
  return candidates.length ? Math.min(...candidates) : null;
}

function pageFor(paper, match) {
  const labels = paper.labels;
  const [, kind, kindNum, section, appendix, chapter, equation, problem] = match;
  if (kind) {
    const n = kindNum.toLowerCase();
    const key = KIND[kind.toLowerCase().replace(/\.$/, "")];
    return labels[`${key} ${n}`] ?? labels[`section ${n}`] ?? null;
  }
  if (section) {
    const n = section.toLowerCase();
    return n.includes(".") ? labels[`section ${n}`] ?? null : chapterPage(labels, n);
  }
  if (appendix) return labels[`appendix ${appendix.toLowerCase()}`] ?? labels[`section ${appendix.toLowerCase()}.1`] ?? null;
  if (chapter) return chapterPage(labels, chapter);
  if (equation) return labels[`eq ${equation}`] ?? null;
  if (problem) return labels[`problem ${problem}`] ?? null;
  return null;
}

// Expand each explicitly cited target, including inherited kinds in lists and
// ranges. The labels still need a saved index entry; missing anchors stay null.
function citationTargets(rest) {
  const matches = [...rest.matchAll(new RegExp(LABEL.source, "g"))], targets = [];
  for (let index = 0; index < matches.length; index++) {
    const match = [...matches[index]];
    targets.push([...match]);
    const slot = match[1] ? 2 : match[3] ? 3 : match[5] ? 5 : match[6] ? 6 : null;
    if (!slot) continue;
    let tail = rest.slice(matches[index].index + match[0].length, matches[index + 1]?.index);
    const continuation = new RegExp(`^\\s*([–—−-]|[、,，])\\s*\\(?(${NUM})\\)?(?![\\d.])`);
    for (;;) {
      const next = continuation.exec(tail);
      if (!next) break;
      const previous = match[slot], end = next[2];
      let numbers = [end];
      if (/[–—−-]/.test(next[1])) {
        const startParts = previous.split("."), endParts = end.split(".");
        const start = Number(startParts.pop()), finish = Number(endParts.pop());
        if (startParts.join(".") !== endParts.join(".") || !Number.isInteger(start) || !Number.isInteger(finish) || finish <= start || finish - start > 100) break;
        numbers = Array.from({ length: finish - start }, (_, i) => [...startParts, String(start + i + 1)].join("."));
      }
      for (const number of numbers) {
        const inherited = [...match];
        inherited[slot] = number;
        inherited[0] = match[1] ? `${KIND[match[1].toLowerCase().replace(/\.$/, "")] ?? match[1]} ${number}`
          : slot === 3 ? `§${number}` : slot === 5 ? `Ch. ${number}` : `${tr("式", "Eq.")} (${number})`;
        targets.push(inherited);
      }
      match[slot] = end;
      tail = tail.slice(next[0].length);
    }
  }
  return targets;
}

export function parseSource(text, previousPaper = null) {
  const hit = prefixes.find(([cite]) => text.startsWith(cite));
  const paper = hit ? hit[1] : CONTINUATION.test(text) ? previousPaper : null;
  if (!paper) return { text, paper: null, page: null };
  const rest = hit ? text.slice(hit[0].length) : text;
  const locations = citationTargets(rest).map(match => ({ label: match[0], page: pageFor(paper, match) }));
  return { text, paper, page: locations[0]?.page ?? null, label: locations[0]?.label ?? null, locations };
}

export function sourceRefs(concept) {
  let previous = null;
  const declared = concept.sources.flatMap((source, sourceIndex) => {
    const ref = parseSource(String(source), previous);
    previous = ref.paper;
    if ((ref.locations?.length ?? 0) < 2) return [ref];
    return ref.locations.map(location => ({ ...ref, ...location, sourceText: ref.text, sourceIndex,
      text: `${ref.paper.cite[0]} ${location.label}` }));
  });
  return declared;
}

// Lists retain the original citation wording and one row per declared source.
// The reader and reverse index still use sourceRefs(), with every exact target.
export function sourceDisplayRefs(concept) {
  const shown = new Set();
  return sourceRefs(concept).flatMap(ref => {
    if (ref.sourceText === undefined) return [ref];
    if (shown.has(ref.sourceIndex)) return [];
    shown.add(ref.sourceIndex);
    return [{ ...ref, text: ref.sourceText }];
  });
}

export const citations = new Map(papers.map((paper) => [paper.id, []]));
for (const concept of byId.values()) {
  const byPaper = new Map();
  for (const ref of sourceRefs(concept)) {
    if (!ref.paper) continue;
    if (!byPaper.has(ref.paper.id)) byPaper.set(ref.paper.id, []);
    byPaper.get(ref.paper.id).push(ref);
  }
  for (const [paperId, refs] of byPaper) citations.get(paperId).push({ concept, refs });
}

export function paperFileUrl(paper, page) {
  const base = `./papers/${encodeURIComponent(paper.file)}`;
  return page ? `${base}#page=${page}&zoom=page-width&view=FitH` : `${base}#view=FitH`;
}
export function paperDownloadUrl(paper) {
  const base = paperFileUrl(paper).split("#")[0];
  return `${base}${base.includes("?") ? "&" : "?"}download=1`;
}
export const isPdf = paper => !paper.kind || paper.kind === "pdf";
export const paperFormat = paper => isPdf(paper) ? "PDF" : paper.kind === "lean" ? "Lean" : "Markdown";
