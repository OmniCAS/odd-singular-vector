import yaml from "js-yaml";

import registrySource from "../content/registry.yaml?raw";
import englishSource from "../content/en/registry.yaml?raw";
import { lang } from "./i18n.js";

const bodyModules = import.meta.glob("../content/concepts/*.md", {
  eager: true,
  query: "?raw",
  import: "default",
});

const bodies = new Map(
  Object.entries(bodyModules).map(([path, source]) => [
    path.split("/").at(-1).replace(/\.md$/, ""),
    source,
  ]),
);

// English versions (src/i18n.js): content/en/registry.yaml and content/en/concepts/<id>.md.
const englishBodyModules = import.meta.glob("../content/en/concepts/*.md", {
  eager: true,
  query: "?raw",
  import: "default",
});
const englishBodies = new Map(
  Object.entries(englishBodyModules).map(([path, source]) => [path.split("/").at(-1).replace(/\.md$/, ""), source]),
);
export const english = yaml.load(englishSource) ?? {};

/**
 * Gives `target` a getter `key` that returns the English text `en` in English (when there is
 * one) and the Chinese text otherwise, so that views can keep reading `concept.title` etc.
 */
function localized(target, key, zh, en) {
  Object.defineProperty(target, key, {
    get: () => (lang === "en" && en != null && en !== "" ? en : zh),
    enumerable: true,
    configurable: true,
  });
}

/** A label map (kinds, statuses) whose values follow the language. */
function localizedMap(map, englishMap = {}) {
  const result = {};
  for (const [key, zh] of Object.entries(map ?? {})) localized(result, key, zh, englishMap?.[key]);
  return result;
}

const registry = yaml.load(registrySource);

export const layers = registry.layers.map(layer => {
  const result = { ...layer };
  localized(result, "title", layer.title, english.layers?.[layer.id]?.title);
  localized(result, "summary", layer.summary, english.layers?.[layer.id]?.summary);
  return result;
});
export const kinds = localizedMap(registry.kinds, english.kinds);
export const statuses = localizedMap(registry.statuses, english.statuses);
export const targets = (registry.targets ?? []).map(target => {
  const result = { ...target };
  localized(result, "title", target.title, english.targets?.[target.id]);
  return result;
});

const LAYER_COLORS = [
  "#64748b",
  "#2563eb",
  "#0891b2",
  "#059669",
  "#ca8a04",
  "#dc2626",
  "#9333ea",
  "#db2777",
  "#0d9488",
];

const layerIndex = new Map(layers.map((layer, index) => [layer.id, index]));
export const layerById = new Map(layers.map((layer) => [layer.id, layer]));
// Stable identifiers remain in links; short labels follow the source site's
// numbered module presentation without exposing storage namespaces.
export function layerLabel(id) {
  return id;
}

export function layerColor(layerId) {
  return LAYER_COLORS[(layerIndex.get(layerId) ?? 0) % LAYER_COLORS.length];
}

function plainText(markdown) {
  return markdown
    .replace(/\[\[([^\]|]+)(?:\|([^\]]+))?\]\]/g, (_, id, text) => text ?? id)
    .replace(/[#*`>|_-]/g, " ")
    .replace(/\s+/g, " ");
}

function prepareConcept(concept, order) {
  const body = concept.body ?? bodies.get(concept.id) ?? "";
  const englishSummary = english.concepts?.[concept.id]?.summary;
  const englishBody = englishBodies.get(concept.id);
  const prepared = {
    ...concept,
    deps: concept.deps ?? [],
    sources: concept.sources ?? [],
    order,
    dependents: [],
    searchText: [
      concept.id,
      concept.title,
      concept.en,
      concept.summary,
      englishSummary,
      plainText(body),
      englishBody ? plainText(englishBody) : "",
    ]
      .join(" ")
      .toLocaleLowerCase("zh-CN"),
  };
  // In English: the title is the registry's English name, and the name in the other language
  // (`alt`) is the Chinese title; summary and body are the English versions when they exist.
  prepared.titleZh = concept.title;
  localized(prepared, "title", concept.title, concept.en);
  Object.defineProperty(prepared, "alt", { get: () => (lang === "en" ? concept.title : concept.en), enumerable: true });
  localized(prepared, "summary", concept.summary, englishSummary);
  const sources = concept.sources ?? [];
  localized(prepared, "sources", sources, sources.map(source => english.sources?.[source] ?? source));
  localized(prepared, "body", body, englishBody);
  Object.defineProperty(prepared, "translated", {
    get: () => lang !== "en" || Boolean(englishBody) || !body,
    enumerable: true,
  });
  return prepared;
}
export const concepts = registry.concepts.map(prepareConcept);

export const byId = new Map(concepts.map((concept) => [concept.id, concept]));

for (const concept of byId.values()) {
  for (const dep of concept.deps) byId.get(dep)?.dependents.push(concept.id);
}

const topoIndex = new Map();
{
  let next = 0;
  const visit = (id) => {
    if (topoIndex.has(id)) return;
    topoIndex.set(id, -1);
    for (const dep of byId.get(id)?.deps ?? []) if (byId.has(dep)) visit(dep);
    topoIndex.set(id, next++);
  };
  const roots = [...byId.values()].sort(
    (a, b) => layerIndex.get(a.layer) - layerIndex.get(b.layer) || a.order - b.order,
  );
  for (const concept of roots) visit(concept.id);
}

export function compareConcepts(a, b) {
  return (
    layerIndex.get(a.layer) - layerIndex.get(b.layer) ||
    topoIndex.get(a.id) - topoIndex.get(b.id)
  );
}

export function sortIds(ids) {
  return [...ids].map((id) => byId.get(id)).filter(Boolean).sort(compareConcepts);
}

function walk(id, next) {
  const seen = new Set();
  const stack = [...next(id)];
  while (stack.length) {
    const current = stack.pop();
    if (seen.has(current)) continue;
    seen.add(current);
    stack.push(...next(current));
  }
  seen.delete(id);
  return seen;
}

export function ancestors(id) {
  return walk(id, (current) => byId.get(current)?.deps ?? []);
}

export function descendants(id) {
  return walk(id, (current) => byId.get(current)?.dependents ?? []);
}

export function groupByLayer(items) {
  const groups = new Map(layers.map((layer) => [layer.id, []]));
  for (const item of items) {
    if (!groups.has(item.layer)) groups.set(item.layer, []);
    groups.get(item.layer).push(item);
  }
  return [...groups.entries()]
    .filter(([, list]) => list.length)
    .map(([layerId, list]) => ({ layer: layerById.get(layerId), items: list }));
}

export const edgeCount = concepts.reduce((sum, concept) => sum + concept.deps.length, 0);

export function search(query, items = concepts) {
  const terms = query.toLocaleLowerCase("zh-CN").split(/\s+/).filter(Boolean);
  if (!terms.length) return items;
  return items.filter((concept) =>
    terms.every((term) => concept.searchText.includes(term)),
  );
}
