// Language of the site: "zh" (Chinese, the default and the language of the sources) or "en".
//
// Interface text is written in place as pairs, `tr("中文", "English")`. Content (concepts, guides,
// formalization items) is Chinese in its sources; English versions live in content/en/ and are
// looked up field by field (see src/data.js), falling back to the Chinese text.
//
// The choice is kept in the browser ("site-lang"); `?lang=en` or `?lang=zh` in the page address
// (before the `#`) overrides it for that visit.

const KEY = "site-lang";
export const LANGS = ["zh", "en"];

function initialLang() {
  try {
    const query = new URLSearchParams(location.search).get("lang");
    if (LANGS.includes(query)) return query;
    const saved = localStorage.getItem(KEY);
    if (LANGS.includes(saved)) return saved;
  } catch {}
  return "zh";
}

/** The current language (a live binding: modules that import it see changes). */
export let lang = initialLang();

export const isEn = () => lang === "en";

/** The text of the current language: `tr("中文", "English")`. Without an English text, the Chinese one. */
export function tr(zh, en) {
  return lang === "en" && en != null ? en : zh;
}

/** Applies the language to the document (`lang` attribute). */
export function applyLang() {
  document.documentElement.lang = lang === "en" ? "en" : "zh-CN";
}

/** Switches the language, remembers it, and tells the page (event "site-lang-change"). */
export function setLang(next) {
  if (!LANGS.includes(next) || next === lang) return;
  lang = next;
  try { localStorage.setItem(KEY, next); } catch {}
  applyLang();
  document.dispatchEvent(new Event("site-lang-change"));
}

/** Number formatting and joining lists the way the current language does. */
export function joinList(items) {
  return items.join(lang === "en" ? ", " : "、");
}
