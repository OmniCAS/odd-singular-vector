// Pure helpers of the formalization module (no DOM), shared with the checks and tests.
import { tr } from "../src/i18n.js";
import { englishPaperRef } from "./english.js";

/** `{ key: [zh, en] }` as an object whose values are getters following the language. */
function labelMap(pairs) {
  const result = {};
  for (const [key, [zh, en]] of Object.entries(pairs)) {
    Object.defineProperty(result, key, { get: () => tr(zh, en), enumerable: true });
  }
  return result;
}

export const STATUS_LABEL = labelMap({
  proved: ["已证明", "Proved"],
  // Written in Lean as a statement (in a Challenge file), with no proof; never certified.
  stated: ["只有陈述（未证）", "Stated, not proved"],
  planned: ["未形式化", "Not formalized"],
  "not-planned": ["不按此路线", "Not on this route"],
});

/**
 * The status label of an item, in the three states the site keeps apart: proved and certified by
 * comparator; stated only; and (for planned items) not written in Lean — what is known about those
 * is only computed (content/computations.yaml). A definition is part of the trusted base, not a
 * result: it is labelled as such rather than "proved". A definition whose status is "stated" is a
 * draft awaiting review, and is not called trusted.
 */
export function statusLabel(item) {
  if (item.kind === "definition") return item.status === "stated" ? tr("定义草稿，待审", "Draft definition, not yet reviewed") : tr("可信定义", "Trusted definition");
  if (item.status === "proved" && certifiedTargets(item).length) return tr("已证并经 comparator 认证", "Proved, certified by comparator");
  if (item.status === "stated" && item.kind === "conjecture") return tr("猜想，只有陈述", "Conjecture, stated only");
  return STATUS_LABEL[item.status] ?? item.status;
}

/** The CSS class suffix of an item's status badge (`status-f-<…>`). */
export function statusClass(item) {
  if (item.kind === "definition") return "definition";
  if (item.status === "proved" && certifiedTargets(item).length) return "certified";
  return item.status;
}

export const KIND_LABEL = labelMap({
  theorem: ["定理", "Theorem"],
  lemma: ["引理", "Lemma"],
  definition: ["定义", "Definition"],
  construction: ["构造", "Construction"],
  conjecture: ["猜想", "Conjecture"],
});

/** Status of a numbered item of the paper (the `paperItems` inventory). */
export const PAPER_STATUS = Object.fromEntries(Object.entries({
  certified: {
    label: ["已认证", "Certified"],
    hint: ["原文形式的陈述写在 Challenge 文件里，由 comparator 检查", "The statement, as the paper writes it, is in a Challenge file and checked by comparator"],
  },
  proved: {
    label: ["已证明", "Proved"],
    hint: ["在 Lean 里证明了，没有单独列为 comparator 目标", "Proved in Lean, not listed as a comparator target of its own"],
  },
  stated: {
    label: ["只有陈述", "Stated only"],
    hint: ["陈述已写成 Lean，整条还没有证明（其中已证并认证的部分见条目）", "The statement is written in Lean and not proved as a whole (the items show which parts are certified)"],
  },
  definition: {
    label: ["定义", "Definition"],
    hint: ["定义已写成 Lean（可信部分）", "The definition is written in Lean (trusted part)"],
  },
  "not-formalized": {
    label: ["未形式化", "Not formalized"],
    hint: ["还没有写成 Lean；已有的只是计算核对", "Not yet written in Lean; what exists is computation only"],
  },
  informal: {
    label: ["说明文字", "Explanatory text"],
    hint: ["说明性的段落或证明中的一步，不单独形式化", "An explanatory passage or a step of a proof, not formalized on its own"],
  },
}).map(([status, entry]) => [status, labelMap(entry)]));

/** The comparator targets of an item (the registry stores a list; older exports a string). */
export function certifiedTargets(item) {
  if (!item?.certified) return [];
  return Array.isArray(item.certified) ? item.certified : [item.certified];
}

/** The comparator configuration that checks a certified target of an item. */
export function challengeConfig(item, target = certifiedTargets(item)[0]) {
  // Challenge/<Name>.lean → comparator/<name>.json, CamelCase written with hyphens
  // (Challenge/Singular.lean → comparator/singular.json, Challenge/OspExistence.lean →
  // comparator/osp-existence.json). scripts/check_formalization.mjs checks that the file exists.
  const file = item.lean?.find(entry => entry.name === target)?.file ?? "";
  const name = /^Challenge\/(\w+)\.lean$/.exec(file)?.[1] ?? "Main";
  return `comparator/${name.replace(/([a-z0-9])([A-Z])/g, "$1-$2").toLowerCase()}.json`;
}

/**
 * The statements of the registry written in Challenge files, in three groups: `certified` (comparator
 * targets), `stated` (statements of items with status "stated": no proof), and `other` (Challenge
 * declarations of proved items that are not targets). Each entry is { item, entry }.
 */
export function challengeStatements(data) {
  const result = { certified: [], stated: [], other: [] };
  for (const item of data.items ?? []) for (const entry of item.lean ?? []) {
    if (!/^Challenge\//.test(entry.file ?? "")) continue;
    if (certifiedTargets(item).includes(entry.name)) result.certified.push({ item, entry });
    else if (item.status === "stated") result.stated.push({ item, entry });
    else result.other.push({ item, entry });
  }
  return result;
}

/** Link to the declaration at the commit the registry was exported from (`path`: the Lean
 * project's directory in the repository). */
export function sourceURL(data, entry, file = entry.file) {
  const prefix = data.path ? `${data.path}/` : "";
  return `https://github.com/${data.repository}/blob/${data.source.commit}/${prefix}${file}${entry?.line ? `#L${entry.line}` : ""}`;
}

/** Case-insensitive match of a search string against the visible fields of an item. */
export function matchesQuery(item, query) {
  const needle = query.trim().toLowerCase();
  if (!needle) return true;
  const haystack = [item.id, item.title, item.paper, item.summary, ...certifiedTargets(item),
    ...(item.lean ?? []).map(entry => entry.name)].filter(Boolean).join("\n").toLowerCase();
  return needle.split(/\s+/).every(word => haystack.includes(word));
}

/** Id of the formalized paper on the site (`content/papers.yaml`, `content/paper-index.json`). */
export const PAPER_ID = "llw-2019";

/**
 * Keys of a paper item in the site's paper index (`content/paper-index.json`, e.g. "theorem 1",
 * "eq 7", "section 2.3", "chapter 2"), from the label used in the inventory, the most specific
 * first. A subsection falls back to its section. Other items get no page unless the index lists
 * them.
 */
export function paperRefKeys(label) {
  const text = String(label ?? "");
  const named = /^(Lemma|Theorem|Proposition|Corollary|Remark|Definition|Conjecture|Example)\s+([A-Z]?\.?[0-9.]+)/.exec(text);
  if (named) return [`${named[1].toLowerCase()} ${named[2].toLowerCase().replace(/\.$/, "")}`];
  const equation = /^\(([A-Z]?\.?[0-9]+(?:\.[0-9]+)?)\)/.exec(text);
  if (equation) return [`eq ${equation[1].toLowerCase()}`];
  const section = /^§\s*([0-9]+)(?:\.([0-9]+))?/.exec(text);
  if (section) return section[2] ? [`section ${section[1]}.${section[2]}`, `chapter ${section[1]}`] : [`chapter ${section[1]}`];
  return [];
}

/** The most specific key of `paperRefKeys`, or null. */
export function paperRefKey(label) {
  return paperRefKeys(label)[0] ?? null;
}

/** Page of a paper item, from the labels of the paper index (`{ key: page }`), or null. */
export function paperPage(labels, label) {
  for (const key of paperRefKeys(label)) if (labels?.[key]) return labels[key];
  return null;
}

/** Items reachable from `id` along `key` ("uses": what it depends on; "usedBy": what uses it). */
export function closure(itemById, id, key) {
  const seen = new Set();
  const stack = [...(itemById.get(id)?.[key] ?? [])];
  while (stack.length) {
    const next = stack.pop();
    if (seen.has(next) || !itemById.has(next)) continue;
    seen.add(next);
    stack.push(...(itemById.get(next)[key] ?? []));
  }
  return seen;
}

/** The items that use each item (the inverse of `uses`), for registries that do not export it. */
export function withUsedBy(items) {
  const usedBy = new Map(items.map(item => [item.id, []]));
  for (const item of items) for (const id of item.uses ?? []) usedBy.get(id)?.push(item.id);
  for (const item of items) if (!item.usedBy) item.usedBy = usedBy.get(item.id) ?? [];
  return items;
}

/** Counts of the paper inventory by status; `formal` counts the items written in Lean (certified,
 * proved, stated or a definition) among those that can be formalized (all but explanatory text). */
export function coverage(paperItems) {
  const counts = Object.fromEntries(Object.keys(PAPER_STATUS).map(status => [status, 0]));
  for (const entry of paperItems ?? []) counts[entry.status] = (counts[entry.status] ?? 0) + 1;
  const formal = counts.certified + counts.proved + counts.stated + counts.definition;
  const total = formal + counts["not-formalized"];
  return { counts, formal, total };
}

/**
 * Maps every concept of the site to the formalization items that refer to it: the registry's
 * `concepts` fields (if any) and the site's own links `content/lean-concepts.yaml` → `items`.
 */
export function conceptIndex(data, english = {}, leanConcepts = {}) {
  const index = {};
  const itemById = new Map((data.items ?? []).map(item => [item.id, item]));
  const add = (concept, item) => {
    if (!item || (index[concept] ??= []).some(entry => entry.id === item.id)) return;
    index[concept].push({
      id: item.id,
      title: item.title,
      ...withEnglish("title", english.items?.[item.id]?.title),
      group: item.group,
      kind: item.kind,
      status: item.status,
      certified: certifiedTargets(item).length > 0,
    });
  };
  for (const item of data.items ?? []) for (const concept of item.concepts ?? []) add(concept, item);
  for (const [concept, spec] of Object.entries(leanConcepts ?? {})) for (const id of spec?.items ?? []) add(concept, itemById.get(id));
  return index;
}

/** `{ <key>_en: text }` when there is an English text (content/en/formalization.yaml), else `{}`. */
function withEnglish(key, text) {
  return text ? { [`${key}_en`]: text } : {};
}

/**
 * The inventory of the paper's numbered items as the site's reader shows it next to the paper:
 * each entry with its page (from the labels of the paper index) and its items (title and state).
 */
export function paperInventory(data, labels = {}, english = {}) {
  const itemById = new Map((data.items ?? []).map(item => [item.id, item]));
  return {
    id: PAPER_ID,
    sections: (data.paperSections ?? []).map(section => ({
      id: section.id, title: section.title, ...withEnglish("title", english.sections?.[section.id]?.title),
    })),
    items: (data.paperItems ?? []).map(entry => {
      const texts = english.paperItems?.[entry.label] ?? {};
      return {
        label: entry.label,
        ...withEnglish("label", texts.label),
        section: entry.section,
        title: entry.title,
        ...withEnglish("title", texts.title),
        status: entry.status,
        ...(entry.note ? { note: entry.note, ...withEnglish("note", texts.note) } : {}),
        page: paperPage(labels, entry.label),
        items: (entry.items ?? []).map(id => {
          const item = itemById.get(id);
          return {
            id,
            title: item?.title ?? id,
            ...withEnglish("title", english.items?.[id]?.title),
            kind: item?.kind ?? null,
            status: item?.status ?? null,
            certified: certifiedTargets(item).length > 0,
          };
        }),
      };
    }),
  };
}

/** The items as the site's search sees them (the fields `matchesQuery` looks at). */
export function searchIndex(data, english = {}) {
  return (data.items ?? []).map(item => ({
    id: item.id,
    title: item.title,
    ...withEnglish("title", english.items?.[item.id]?.title),
    paper: item.paper,
    ...withEnglish("paper", english.items?.[item.id]?.paper ?? englishPaperRef(item.paper)),
    group: item.group,
    kind: item.kind,
    status: item.status,
    summary: item.summary,
    ...withEnglish("summary", english.items?.[item.id]?.summary),
    certified: certifiedTargets(item),
    lean: (item.lean ?? []).map(entry => ({ name: entry.name, file: entry.file })),
  }));
}

/**
 * What the main page of the site embeds about the formalization (see vite.config.js). Texts
 * with an English version carry it as `<key>_en`; src/main.js picks by language.
 */
export function siteIndex(data, labels = {}, english = {}, leanConcepts = {}) {
  const statements = challengeStatements(data);
  return {
    concepts: conceptIndex(data, english, leanConcepts),
    paper: paperInventory(data, labels, english),
    items: searchIndex(data, english),
    source: {
      certifiedTargets: data.source?.certifiedTargets ?? statements.certified.length,
      statedStatements: statements.stated.length,
      leanLines: data.source?.leanLines ?? null,
      commit: data.source?.commit ?? null,
    },
  };
}

/**
 * A title with formulas (\( … \)) as plain text, for places that cannot render math (graph labels,
 * tooltips, option lists): the common commands of the registry become Unicode, other markup is
 * dropped. Not a TeX renderer; good enough for short titles.
 */
export function plainTitle(text) {
  const map = [
    [/\\mathfrak\{gl\}/g, "gl"], [/\\mathfrak\{osp\}/g, "osp"], [/\\mathfrak\s*\{?n\}?/g, "𝔫"], [/\\mathfrak\s*\{?g\}?/g, "𝔤"],
    [/\\mathfrak\s*\{?h\}?/g, "𝔥"], [/\\mathfrak\s*\{?b\}?/g, "𝔟"], [/\\mathbb\s*\{?C\}?/g, "ℂ"], [/\\mathcal\s*\{?A\}?/g, "𝒜"],
    [/\\(?:mathrm|operatorname|text)\{([^}]*)\}/g, "$1"], [/\\lambda/g, "λ"], [/\\beta/g, "β"], [/\\alpha/g, "α"],
    [/\\delta/g, "δ"], [/\\epsilon/g, "ε"], [/\\rho/g, "ρ"], [/\\theta/g, "θ"], [/\\kappa/g, "κ"], [/\\ne(?![a-z])/g, "≠"],
    [/\\le(?![a-z])/g, "≤"], [/\\pm(?![a-z])/g, "±"], [/\\mp(?![a-z])/g, "∓"], [/\\to(?![a-z])/g, "→"], [/\\otimes/g, "⊗"], [/\\oplus/g, "⊕"], [/\\in(?![a-z])/g, "∈"],
    [/\\(?:cdots|dots|ldots)/g, "…"], [/\\(?:,|;|quad|qquad)/g, " "], [/\^\{?\+\}?/g, "⁺"], [/\^\{?-\}?/g, "⁻"],
    [/_\{-([^}]*)\}/g, "₋$1"], [/\\[a-zA-Z]+/g, ""], [/[{}]/g, ""], [/\\\(|\\\)/g, ""],
  ];
  let out = String(text ?? "").replace(/\\\(|\\\)/g, "");
  for (const [pattern, replacement] of map) out = out.replace(pattern, replacement);
  return out.replace(/\s+/g, " ").trim();
}
