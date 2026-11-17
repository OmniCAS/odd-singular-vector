// English texts of the formalization registry.
//
// The registry (lean/docs/formalization.json, exported from lean/docs/formalization.yaml) is
// written in Chinese and belongs to the Lean project. Its English texts live on the site's side,
// in content/en/formalization.yaml:
//
//   groups:     { <group id>: { title, summary } }
//   sections:   { <section id>: { title } }
//   items:      { <item id>: { title, summary, notes, paper } }   # paper: where in the paper
//   paperItems: { <Chinese label>: { label, title, note } }   # label only where it has Chinese
//
// Every field is optional; a missing one falls back to the Chinese text. localizeRegistry turns
// those fields of a copy of the registry into getters that follow the site's language, so the
// views keep reading `item.title`, `group.summary`, `entry.label`, …
import { lang } from "../src/i18n.js";

function localized(target, key, english) {
  if (english == null || english === "") return;
  const chinese = target[key];
  Object.defineProperty(target, key, {
    get: () => (lang === "en" ? english : chinese),
    enumerable: true,
    configurable: true,
  });
}

/**
 * A paper reference such as "§1.2，(1.2)" or "Lemma 2.2(3)；Humphreys Theorem 5.4" with its Chinese
 * punctuation in English form; null when there is nothing to change. Used when the overlay gives
 * no English `paper` for an item: these fields are lists of labels, so punctuation is all that differs.
 */
export function englishPaperRef(text) {
  if (!text) return null;
  const out = text.replace(/\s*[，、]\s*/g, ", ").replace(/\s*；\s*/g, "; ");
  return out === text ? null : out;
}

/** A copy of the registry whose texts follow the language (see above). */
export function localizeRegistry(data, english = {}) {
  const copy = structuredClone(data);
  for (const group of copy.groups ?? []) for (const key of ["title", "summary"]) localized(group, key, english.groups?.[group.id]?.[key]);
  for (const section of copy.paperSections ?? []) localized(section, "title", english.sections?.[section.id]?.title);
  for (const item of copy.items ?? []) {
    for (const key of ["title", "summary", "notes"]) localized(item, key, english.items?.[item.id]?.[key]);
    localized(item, "paper", english.items?.[item.id]?.paper ?? englishPaperRef(item.paper));
  }
  for (const entry of copy.paperItems ?? []) {
    const texts = english.paperItems?.[entry.label];
    for (const key of ["title", "note"]) localized(entry, key, texts?.[key]);
    localized(entry, "label", texts?.label);
  }
  return copy;
}

/** The English text of a registry field, for build-time indexes that carry both languages. */
export function englishOf(english, kind, id, key) {
  return english?.[kind]?.[id]?.[key] ?? null;
}
