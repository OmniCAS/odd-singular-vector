import katex from "katex";
import MarkdownIt from "markdown-it";

const markdown = new MarkdownIt({
  html: false,
  linkify: true,
  typographer: false,
});
// Local report filenames ending in .md are not public domain names.
markdown.linkify.set({ fuzzyLink: false });

export function escapeHTML(value) {
  return String(value)
    .replaceAll("&", "&amp;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;")
    .replaceAll('"', "&quot;");
}

function formulaHTML(tex, displayMode) {
  const rendered = katex.renderToString(tex.trim(), {
    displayMode,
    throwOnError: false,
    strict: "ignore",
    trust: false,
    output: "htmlAndMathml",
  });
  const tag = displayMode ? "div" : "span";
  return `<${tag} class="${displayMode ? "math-display" : "math-inline"}">${rendered}</${tag}>`;
}

/** Plain summary text with explicit mathematical spans; never creates links
 * or block elements inside cards, table cells or the page lead. */
export function renderMathText(source) {
  let result = "", offset = 0;
  const text = String(source || "");
  for (const match of text.matchAll(/\\\([\s\S]*?\\\)|\\\[[\s\S]*?\\\]|\$\$[\s\S]*?\$\$/g)) {
    result += escapeHTML(text.slice(offset, match.index));
    result += formulaHTML(match[0].slice(2, -2), false);
    offset = match.index + match[0].length;
  }
  return result + escapeHTML(text.slice(offset));
}

function escapeLinkLabel(label) {
  return label.replace(/([[\]\\])/g, "\\$1");
}

/**
 * Renders Markdown with formulas (\\( \\), \\[ \\], $$ $$) and concept links [[id]] / [[id|text]].
 * `{{lean:<name>}}` marks the state of a Lean declaration of the registry (certified, stated
 * only, …): `leanBadge(name)` gives its HTML, so that prose need not repeat a state that changes
 * as the formalization goes on; without `leanBadge` the mark renders as nothing. Links
 * `#/exp/<id>` (the SageMath experiments) are marked like concept links when `experiment(id)`
 * is given and left as plain links otherwise (`resolve` knows concepts only).
 */
export function renderMarkdown(source, resolve, { missingLinks = "link", pageTitle, leanBadge = null, experiment = null } = {}) {
  // The page already renders this heading. Omit only an exact duplicate in
  // the displayed body; the saved note and original source stay unchanged.
  const title = /^\s*# ([^\n]+)\r?\n/.exec(source);
  if (pageTitle && title?.[1].trim() === pageTitle.trim()) source = source.slice(title[0].length);
  const fragments = [];
  const stashCode = (value) => {
    const token = `SITECODE${fragments.length}TOKEN`;
    fragments.push([token, value]);
    return token;
  };
  let prepared = source
    .replace(/(?:^|\n)(`{3,}|~{3,})[^\n]*\n[\s\S]*?\n\1[ \t]*(?=\n|$)/g, stashCode)
    .replace(/`+[^`\n]*`+/g, stashCode);

  const formulas = [];
  const stashMath = (displayMode) => (value) => {
    const token = `SITEMATH${formulas.length}TOKEN`;
    formulas.push({ token, html: formulaHTML(value.slice(2, -2), displayMode), displayMode });
    return displayMode ? `\n\n${token}\n\n` : token;
  };
  prepared = prepared
    .replace(/\\\[[\s\S]*?\\\]/g, stashMath(true))
    .replace(/\\\([\s\S]*?\\\)/g, stashMath(false))
    .replace(/\$\$[\s\S]*?\$\$/g, stashMath(true))
    .replace(/\[\[([^\]|]+)(?:\|([^\]]+))?\]\]/g, (_, rawId, text) => {
      const id = rawId.trim();
      const target = resolve?.(id);
      const label = text ?? target?.title ?? id;
      return `[${escapeLinkLabel(label)}](${target?.href ?? `#/c/${id}`})`;
    });
  for (const [token, value] of fragments) prepared = prepared.replaceAll(token, () => value);
  const badges = [];
  prepared = prepared.replace(/\{\{lean:([A-Za-z0-9_.']+)\}\}/g, (_, name) => {
    const token = `SITELEAN${badges.length}TOKEN`;
    badges.push([token, leanBadge?.(name) ?? ""]);
    return token;
  });

  let html = markdown.render(prepared);
  for (const [token, value] of badges) html = html.replaceAll(token, () => value);
  for (const formula of formulas) {
    if (formula.displayMode) {
      html = html.replace(`<p>${formula.token}</p>\n`, () => `${formula.html}\n`);
    }
    html = html.replaceAll(formula.token, () => formula.html);
  }

  html = html.replace(/<a href="#\/(c|exp)\/([a-z0-9-]+)">/g, (link, kind, id) => {
    if (kind === "exp" && !experiment) return link;
    const target = kind === "exp" ? experiment(id) : resolve?.(id);
    const title = target?.summary ? ` title="${escapeHTML(target.summary)}"` : "";
    const missing = target ? "" : " missing";
    return `<a class="wiki${kind === "exp" ? " exp" : ""}${missing}" data-id="${id}" href="#/${kind}/${id}"${title}>`;
  });
  if (missingLinks === "text") {
    html = html.replace(/<a class="wiki(?: exp)? missing"[^>]*>([\s\S]*?)<\/a>/g,
      '<span class="wiki missing" title="原文引用的页面未包含在当前项目中">$1</span>');
  }

  const headings = [];
  html = html.replace(/<h2>([\s\S]*?)<\/h2>/g, (_, inner) => {
    const id = `sec-${headings.length + 1}`;
    // Plain text of the heading (the TOC escapes it again): tags dropped, entities decoded.
    const text = inner.replace(/<[^>]+>/g, "").replace(/&quot;/g, '"').replace(/&#39;/g, "'").replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&amp;/g, "&");
    headings.push({ id, text });
    return `<h2 id="${id}">${inner}</h2>`;
  });

  return { html, headings };
}
