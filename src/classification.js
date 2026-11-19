// The two tables of the guide #/classification (content/classification.yaml): Kac's classification of
// the simple Lie superalgebras, and, type by type, the state of the odd singular vectors. A cell is a
// list of chips, one per state (certified, on paper, computed, not covered); "in the literature" is
// an extra mark. The guide's Markdown places the tables with a line `{{classification:kac}}` or
// `{{classification:status}}`.
import yaml from "js-yaml";

import source from "../content/classification.yaml?raw";
import { lang, tr } from "./i18n.js";
import { escapeHTML, renderMathText } from "./markdown.js";

export const classification = yaml.load(source);

const text = value => (value && typeof value === "object" ? (lang === "en" ? value.en ?? value.zh : value.zh) : String(value ?? ""));
const math = value => renderMathText(text(value));

/** The four states (never merged) and the mark "in the literature", in the order of the legend. */
export const STATES = {
  get certified() { return { label: tr("认证", "Certified"), note: tr("写成 Lean，comparator 接受", "written in Lean and accepted by comparator") }; },
  get paper() { return { label: tr("纸面", "On paper"), note: tr("完整的自然语言证明，经模型审稿，没有经人审查，不在 Lean 里", "a complete proof in prose, refereed by a model, not checked by a human, not in Lean") }; },
  get computed() { return { label: tr("计算", "Computed"), note: tr("只有精确计算的核对，不是证明", "exact computations only, not a proof") }; },
  get none() { return { label: tr("未覆盖", "Not covered"), note: tr("这里没有结果", "no result here") }; },
  get literature() { return { label: tr("文献已有", "In the literature"), note: tr("不是第五种状态：结论已经在文献里", "not a fifth state: the result is already in the literature") }; },
};

/** The legend of the states. */
export function legendHTML() {
  return `<ul class="cls-legend">${Object.entries(STATES).map(([key, { label, note }]) =>
    `<li><span class="cls-chip cls-${key}"><b>${escapeHTML(label)}</b></span> ${escapeHTML(note)}</li>`).join("")}</ul>`;
}

/** Kac's classification. */
export function kacTableHTML() {
  const classLabel = {
    basic: tr("basic", "basic"),
    exceptional: tr("basic，例外", "basic, exceptional"),
    strange: tr("strange", "strange"),
    cartan: tr("Cartan 型", "Cartan type"),
  };
  // `data-label` heads each cell when the table is stacked on a narrow screen (styles.css).
  const label = value => `data-label="${escapeHTML(value)}"`;
  const rows = classification.kac.map(entry => `
      <tr class="cls-kac-${entry.class}">
        <td ${label(tr("类", "Class"))}>${escapeHTML(classLabel[entry.class])}</td>
        <td class="cls-name">${renderMathText(lang === "en" && entry.nameEn ? entry.nameEn : entry.name)}</td>
        <td ${label(tr("实现", "Realization"))}>${math(entry.realization)}</td>
        <td ${label(tr("偶部", "Even part"))}>${math(entry.even)}</td>
        <td class="cls-center" ${label(tr("型", "Type"))}>${escapeHTML(String(entry.type))}</td>
        <td ${label(tr("奇根", "Odd roots"))}>${math(entry.odd)}</td>
      </tr>`).join("");
  return `
    <div class="table-scroll cls-scroll">
      <table class="cls-table cls-kac">
        <thead><tr>
          <th>${tr("类", "Class")}</th><th>${tr("记号", "Notation")}</th><th>${tr("实现", "Realization")}</th>
          <th>${renderMathText(tr("偶部 \\(\\mathfrak g_{\\bar0}\\)", "Even part \\(\\mathfrak g_{\\bar0}\\)"))}</th>
          <th>${tr("型", "Type")}</th><th>${tr("奇根", "Odd roots")}</th>
        </tr></thead>
        <tbody>${rows}</tbody>
      </table>
    </div>`;
}

/** One chip: the state, its text (linked to a page of the book) and links to the registry items. */
function chipHTML(chip, leanLink) {
  const state = STATES[chip.state];
  const body = chip.text ? math(chip.text) : "";
  const linked = body && chip.href ? `<a href="${escapeHTML(chip.href)}">${body}</a>` : body;
  // One registry item: "◆ Lean"; several: "◆ Lean 1 2 3".
  const ids = leanLink ? chip.lean ?? [] : [];
  const leanLinks = ids.map((id, index) => leanLink(id, ids.length === 1 ? "◆ Lean" : index ? String(index + 1) : "◆ Lean 1")).filter(Boolean).join(" ");
  return `<span class="cls-chip cls-${chip.state}"><b>${escapeHTML(state.label)}</b>${linked ? ` <span class="cls-text">${linked}</span>` : ""}${leanLinks ? ` <span class="cls-leans">${leanLinks}</span>` : ""}</span>`;
}

/**
 * The state of the odd singular vectors, type by type. `leanLink(id, label)` gives the link to a
 * registry item; without it (the formalization pages are not built) the chips have no Lean links.
 */
export function statusTableHTML({ leanLink = null } = {}) {
  const heads = [tr("超平面上奇异向量恰好一维", "On the hyperplane: the singular vectors form a line"), tr("显式公式", "Explicit formula"), tr("公式在哪里为零", "Where the formula vanishes")];
  // `data-label` heads each cell when the table is stacked on a narrow screen (styles.css).
  const cell = (chips, head) => `<td data-label="${escapeHTML(head)}">${(chips ?? []).map(chip => chipHTML(chip, leanLink)).join("") || "—"}</td>`;
  const groups = classification.status.map(group => {
    if (group.out) return `
        <tr class="cls-group cls-out" id="cls-${group.id}"><th colspan="5">${math(group.title)}</th></tr>
        <tr class="cls-out"><td colspan="5">${math(group.note)}</td></tr>`;
    return `
        <tr class="cls-group" id="cls-${group.id}"><th colspan="5">${math(group.title)}</th></tr>
        ${group.rows.map(row => `
        <tr>
          <td class="cls-borel" data-label="Borel">${math(row.borel)}</td>
          <td class="cls-roots" data-label="${escapeHTML(tr("奇正根 β", "Odd positive roots β"))}">${math(row.roots)}</td>
          ${cell(row.dim, heads[0])}${cell(row.formula, heads[1])}${cell(row.zeros, heads[2])}
        </tr>`).join("")}`;
  }).join("");
  return `
    <div class="table-scroll cls-scroll">
      <table class="cls-table cls-status">
        <thead><tr>
          <th>Borel</th>
          <th>${tr("奇正根 β", "Odd positive roots β")}</th>
          ${heads.map(head => `<th>${escapeHTML(head)}</th>`).join("")}
        </tr></thead>
        <tbody>${groups}</tbody>
      </table>
    </div>`;
}

/** Replaces the lines `{{classification:…}}` of the rendered guide by the tables. */
export function fillClassification(html, options) {
  return html
    .replace(/<p>\{\{classification:legend\}\}<\/p>/, () => legendHTML())
    .replace(/<p>\{\{classification:kac\}\}<\/p>/, () => kacTableHTML())
    .replace(/<p>\{\{classification:status\}\}<\/p>/, () => statusTableHTML(options));
}
