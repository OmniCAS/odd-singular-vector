// The formalization pages of the site (`#/lean`, `#/lean/graph`, `#/lean/items`, `#/lean/item/<id>`,
// `#/lean/files`, `#/lean/src/<file>`): what Theorem 1 says and in which state each part of it is,
// the dependency graph of the formalized items, the items with their Lean statements, and the Lean
// sources of the project in lean/. The data is the registry that project exports
// (lean/docs/formalization.json). The paper, item by item, is the tab "Lean 形式化" beside the
// reader (`#/paper/llw-2019?side=lean`, src/main.js). Loaded on demand by src/main.js.
//
// The site keeps three states apart everywhere: proved in Lean and certified by comparator; stated
// in Lean only; computed only (src/computations.js, not a Lean proof).
import "./formalization.css";
import yaml from "js-yaml";

import registry from "../lean/docs/formalization.json";
import englishSource from "../content/en/formalization.yaml?raw";
import leanConceptsSource from "../content/lean-concepts.yaml?raw";
import leanConceptsEnglishSource from "../content/en/lean-concepts.yaml?raw";
import paperIndex from "../content/paper-index.json";
import { localizeRegistry } from "./english.js";
import { escapeHTML, renderMarkdown, renderMathText } from "../src/markdown.js";
import { tr, joinList } from "../src/i18n.js";
import { computations, computationsByItem } from "../src/computations.js";
import {
  STATUS_LABEL, KIND_LABEL, PAPER_ID, PAPER_STATUS, certifiedTargets, challengeConfig, challengeStatements, closure,
  statusClass, statusLabel, coverage, matchesQuery, paperPage, plainTitle, sourceURL, withUsedBy,
} from "./model.js";

/** The page element and what the site provides (set by renderFormalization). */
let app = null;
let ctx = { resolve: () => null, concepts: new Map(), isCurrent: () => true, redirect: () => {} };

const READER = `#/paper/${PAPER_ID}?side=lean`;

// The registry with its texts following the site's language (English: content/en/formalization.yaml).
const data = localizeRegistry(registry, yaml.load(englishSource) ?? {});

const items = withUsedBy(data.items);
const itemById = new Map(items.map(item => [item.id, item]));
const groups = data.groups;
const groupById = new Map(groups.map(group => [group.id, group]));
const paperItems = data.paperItems ?? [];
const paperSections = data.paperSections ?? [];
const paperLabels = paperIndex[PAPER_ID]?.labels ?? {};
const statements = challengeStatements(data);

// Lean sources of the project in lean/, loaded on demand.
const sourceLoaders = {
  ...import.meta.glob("../lean/*.lean", { query: "?raw", import: "default" }),
  ...import.meta.glob("../lean/Challenge/*.lean", { query: "?raw", import: "default" }),
  ...import.meta.glob("../lean/Solution/*.lean", { query: "?raw", import: "default" }),
  ...import.meta.glob("../lean/OddSingularVector/*.lean", { query: "?raw", import: "default" }),
  ...import.meta.glob("../lean/OddSingularVector/*/*.lean", { query: "?raw", import: "default" }),
};
const sourceLoader = file => sourceLoaders[`../lean/${file}`];

// One colour per group of the registry: the trusted definitions, the first half of Theorem 1,
// the model, uniqueness and Hom, the osp group, and what is not written in Lean.
const GROUP_COLORS = {
  statement: "#6366f1",
  singular: "#2563eb",
  model: "#0891b2",
  main: "#d97706",
  osp: "#db2777",
  later: "#9333ea",
};
const groupColor = id => GROUP_COLORS[id] ?? "#64748b";

const conceptHref = id => `#/c/${id}`;
const resolveConcept = id => ctx.resolve(id);
// The registry links its items as `#/item/<id>`; on this site they are `#/lean/item/<id>`.
const leanLinks = html => html.replace(/href="#\/item\//g, 'href="#/lean/item/');

/**
 * Link to the paper in the reader, with its side panel on "Lean 形式化": at the page of a
 * labelled item when it is indexed, and with the item (its index in the inventory) highlighted.
 */
function paperHref(label, index = null) {
  const page = paperPage(paperLabels, label);
  return `${READER}${page ? `&p=${page}` : ""}${index !== null ? `&at=${index}` : ""}`;
}

/** The state of an item: certified, stated only, trusted definition, or not formalized. */
function statusBadge(item) {
  const targets = certifiedTargets(item);
  const title = targets.length ? ` title="${tr("comparator 检查的目标：", "Targets checked by comparator: ")}${escapeHTML(joinList(targets.map(shortName)))}"` : "";
  return `<span class="badge status status-f-${statusClass(item)}"${title}>${statusLabel(item)}</span>`;
}

function computedBadge(count) {
  return count ? `<span class="badge status status-f-computed" title="${tr("精确计算核对过，不是 Lean 证明", "Checked by exact computation, not a Lean proof")}">${tr(`计算核对 ${count}`, `${count} computed check${count > 1 ? "s" : ""}`)}</span>` : "";
}

function paperStatusBadge(status) {
  const entry = PAPER_STATUS[status];
  return `<span class="badge status status-p-${status}" title="${escapeHTML(entry?.hint ?? "")}">${escapeHTML(entry?.label ?? status)}</span>`;
}

function conceptChip(id) {
  const concept = ctx.concepts.get(id);
  return concept
    ? `<a class="chip" href="${conceptHref(id)}" title="${escapeHTML(concept.summary ?? "")}">${escapeHTML(concept.title)}</a>`
    : `<span class="chip">${escapeHTML(id)}</span>`;
}

function itemChip(id) {
  const item = itemById.get(id);
  return item ? `<a class="chip" href="#/lean/item/${id}">${renderMathText(item.title)}</a>` : "";
}

function sourceRoute(entry) {
  return `#/lean/src/${encodeURIComponent(entry.file)}?L=${entry.line}`;
}

function sourceLink(entry) {
  const text = `${escapeHTML(entry.file)}:${entry.line}`;
  const local = sourceLoader(entry.file) ? `<a class="f-source" href="${sourceRoute(entry)}" title="${tr("在本站查看源码", "View the source on this site")}">${text}</a>` : `<span class="f-source">${text}</span>`;
  return `${local} <a class="f-source f-external" href="${sourceURL(data, entry)}" target="_blank" rel="noopener" title="${tr("在 GitHub 上打开（私有仓库，需要权限）", "Open on GitHub (private repository, access required)")}">GitHub ↗</a>`;
}

/** Summaries: formulas, `code` spans and site-internal links [text](#/…). */
function summaryHTML(text) {
  return leanLinks(renderMathText(text ?? "")
    .replace(/`([^`\n]+)`/g, "<code>$1</code>")
    .replace(/\[([^\]\n]+)\]\((#\/[A-Za-z0-9/_?=&;.-]+)\)/g, '<a href="$2">$1</a>'));
}

/** Lean docstrings: plain text with `code` spans and **bold** labels. */
function docHTML(doc) {
  return escapeHTML(doc)
    .replace(/`([^`\n]+)`/g, "<code>$1</code>")
    .replace(/\*\*([^*\n]+)\*\*/g, "<strong>$1</strong>");
}

function shortName(name) {
  return name.replace(/^OddSingularVector\./, "");
}

function itemRow(item) {
  const main = item.lean?.[0];
  return `<tr data-id="${item.id}">
    <td><a href="#/lean/item/${item.id}">${renderMathText(item.title)}</a></td>
    <td class="f-paper">${renderMathText(item.paper ?? "")}</td>
    <td class="nowrap">${statusBadge(item)} ${computedBadge(computationsByItem.get(item.id)?.length ?? 0)}</td>
    <td>${main ? `<code>${escapeHTML(shortName(main.name))}</code>` : '<span class="muted-text">—</span>'}</td>
  </tr>`;
}

function itemTable(list) {
  return `<table class="f-table">
    <thead><tr><th>${tr("条目", "Item")}</th><th>${tr("论文", "Paper")}</th><th>${tr("状态", "Status")}</th><th>${tr("Lean 主声明", "Main Lean declaration")}</th></tr></thead>
    <tbody>${list.map(itemRow).join("")}</tbody>
  </table>`;
}

/* ---------- home ---------- */

/** What the theorem says, in Markdown (formulas in \\( \\), `[[id]]` links to the site's concepts). */
const THEOREM_TEXT = () => tr(String.raw`
设 \(\mathfrak g=\mathfrak{gl}(m|n)\)，[[weights|权]]写成 \(\lambda=(a_m,\dots,a_1\mid b_1,\dots,b_n)\)，\(\beta=\delta_s-\epsilon_t\) 是奇正根。\(\lambda\) 是 [[atypical|\(\beta\)-atypical]] 的，指 \((\lambda+\rho,\beta)=0\)，即 \(a_s+b_t+s-t=0\)。

**Theorem 1.** 这时[[formula-s|公式 (7)]]给出的 \(S_{-\beta}v_\lambda^+\) 是 [[verma-module|Verma 模]] \(M(\lambda)\) 里权为 \(\lambda-\beta\) 的[[singular-vector|奇异向量]]，并且在相差非零标量的意义下唯一；因而 \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\)。

在 Lean 里这条定理拆成六个命题：这个向量被 \(\mathfrak n^+\) 零化；它的权是 \(\lambda-\beta\)；\(v_\lambda^+\ne0\)；\(S_{-\beta}v_\lambda^+\ne0\)；唯一；Hom。前两个是 \(U(\mathfrak{gl}(m|n))\) 里的恒等式，不需要 PBW；“非零”要一个能把向量分辨出来的模，即 Verma 模的一个具体模型；“唯一”与 Hom 还要知道 \(M(\lambda)\) 由有序单项式张成（[[super-pbw|超 PBW 定理]]的另一半）。每个命题现在的状态见下面的“三种状态”。前两个命题本身不排除这个向量为零。
`, String.raw`
Let \(\mathfrak g=\mathfrak{gl}(m|n)\), write a [[weights|weight]] as \(\lambda=(a_m,\dots,a_1\mid b_1,\dots,b_n)\), and let \(\beta=\delta_s-\epsilon_t\) be an odd positive root. \(\lambda\) is [[atypical|\(\beta\)-atypical]] if \((\lambda+\rho,\beta)=0\), that is \(a_s+b_t+s-t=0\).

**Theorem 1.** Then the vector \(S_{-\beta}v_\lambda^+\) given by [[formula-s|formula (7)]] is a [[singular-vector|singular vector]] of weight \(\lambda-\beta\) in the [[verma-module|Verma module]] \(M(\lambda)\), unique up to a non-zero scalar; hence \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\).

In Lean the theorem is split into six statements: the vector is annihilated by \(\mathfrak n^+\); its weight is \(\lambda-\beta\); \(v_\lambda^+\ne0\); \(S_{-\beta}v_\lambda^+\ne0\); uniqueness; Hom. The first two are identities in \(U(\mathfrak{gl}(m|n))\) and need no PBW; “non-zero” needs a module that tells the vector apart, a concrete model of the Verma module; uniqueness and Hom also need that \(M(\lambda)\) is spanned by ordered monomials (the other half of the [[super-pbw|super PBW theorem]]). The present state of each statement is in “Three states” below. The first two statements by themselves do not exclude that the vector is zero.
`);

/** Theorem 1 as a tree of items; ids that are not in the registry are skipped. */
const ROUTE = () => [
  { id: "thm-1-hom", text: tr("(1)：同态空间是 \\(\\mathbb C\\)。由商的泛性质，\\(M(\\lambda-\\beta)\\to M(\\lambda)\\) 的同态与 \\(M(\\lambda)\\) 里权为 \\(\\lambda-\\beta\\)、被 \\(\\mathfrak n^+\\) 零化的向量一一对应，所以归结为存在与唯一。", "(1): the space of homomorphisms is \\(\\mathbb C\\). By the universal property of the quotient, homomorphisms \\(M(\\lambda-\\beta)\\to M(\\lambda)\\) correspond to the vectors of \\(M(\\lambda)\\) of weight \\(\\lambda-\\beta\\) annihilated by \\(\\mathfrak n^+\\); so it reduces to existence and uniqueness."), children: [
    { id: "thm-1-singular", text: tr("存在：\\(v_\\lambda^+\\ne0\\)，\\(S_{-\\beta}v_\\lambda^+\\ne0\\)。要证一个元素不在商掉的左理想里，需要一个能把它分辨出来的模，也就是 Verma 模的模型。", "Existence: \\(v_\\lambda^+\\ne0\\) and \\(S_{-\\beta}v_\\lambda^+\\ne0\\). To show that an element is not in the left ideal one divides by, one needs a module that tells it apart: a model of the Verma module."), children: [
      { id: "thm-1-primitive", text: tr("\\(S_{-\\beta}v_\\lambda^+\\) 被 \\(\\mathfrak n^+\\) 零化、权为 \\(\\lambda-\\beta\\)：\\(U(\\mathfrak{gl}(m|n))\\) 里的恒等式，不需要 PBW，用递推 \\(h_r^x\\) 证明。", "\\(S_{-\\beta}v_\\lambda^+\\) is annihilated by \\(\\mathfrak n^+\\) and has weight \\(\\lambda-\\beta\\): an identity in \\(U(\\mathfrak{gl}(m|n))\\), with no PBW, proved through the recursion \\(h_r^x\\)."), children: [
        { id: "def-formula", text: tr("公式 (2)–(7) 的可信定义。", "The trusted definitions of formulas (2)–(7).") },
        { id: "def-verma", text: tr("Verma 模 = \\(U\\) 模一个左理想。", "The Verma module = \\(U\\) modulo a left ideal.") },
      ] },
      { id: "model", text: tr("Verma 模的模型：一个具体的 \\(U\\)-模，其中最高权向量与 \\(S_{-\\beta}\\) 作用后的向量都能算出来，且不为零。", "A model of the Verma module: a concrete \\(U\\)-module in which the highest weight vector and its image under \\(S_{-\\beta}\\) can be computed, and are not zero.") },
      { id: "plan-model", text: tr("Verma 模的模型（超 PBW）：以 PBW 单项式为基的 \\(U\\)-模。", "A model of the Verma module (super PBW): a \\(U\\)-module with a basis of PBW monomials.") },
    ] },
    { id: "thm-1-unique", text: tr("唯一：从 \\(E_{k,k+1}w=0\\) 读出系数方程，需要知道 \\(M(\\lambda)\\) 的权空间由有序单项式张成，并且其中的“链”线性无关。", "Uniqueness: reading equations for the coefficients off \\(E_{k,k+1}w=0\\) needs that the weight spaces of \\(M(\\lambda)\\) are spanned by ordered monomials, and that the “chains” among them are linearly independent."), children: [
      { id: "span", text: tr("PBW 的“张成”一半：有序单项式张成 \\(M(\\lambda)\\)，权 \\(\\lambda-\\beta\\) 的向量是链的组合。链的线性无关在模型里取系数得到。", "The “spanning” half of PBW: ordered monomials span \\(M(\\lambda)\\), and a vector of weight \\(\\lambda-\\beta\\) is a combination of chains. The chains are linearly independent: take coefficients in the model.") },
    ] },
  ] },
  { id: "prop-9-unique", text: tr("Proposition 9（\\(\\mathfrak{osp}\\)，\\(\\beta=\\delta_s-\\epsilon_t\\)）：同一个公式给出唯一的奇异向量，Hom 一维，即 Conjecture 8 对这一类根成立。唯一性化到 \\(\\mathfrak{gl}(N|M)\\)：\\(C=\\sum_aT_{a,a}\\) 的特征值把权 \\(\\lambda-\\beta\\) 的向量限制在 \\(U(\\mathfrak{gl}(N|M))v\\) 里，再套用 Theorem 1 唯一性的论证。", "Proposition 9 (\\(\\mathfrak{osp}\\), \\(\\beta=\\delta_s-\\epsilon_t\\)): the same formula gives the unique singular vector, and Hom is one-dimensional, that is, Conjecture 8 holds for these roots. Uniqueness is reduced to \\(\\mathfrak{gl}(N|M)\\): the eigenvalue of \\(C=\\sum_aT_{a,a}\\) confines a vector of weight \\(\\lambda-\\beta\\) to \\(U(\\mathfrak{gl}(N|M))v\\), and the uniqueness argument of Theorem 1 applies."), children: [
    { id: "prop-9-singular", text: tr("存在：\\(\\mathfrak{osp}\\) 的 Verma 模非零，\\(S_{-\\beta}v_\\lambda^+\\ne0\\)。把 \\(\\mathfrak{osp}\\) 放进 \\(\\mathfrak{gl}(V)\\)，借用 Theorem 1 的模型；把 \\(\\mathfrak{gl}(N|M)\\) 块外的变量设为零，\\(S_{-\\beta}v\\) 映到 \\(\\mathfrak{gl}(N|M)\\) 模型里的 \\(S\\,\\mathrm{vac}\\ne0\\)。", "Existence: the Verma module of \\(\\mathfrak{osp}\\) is non-zero and \\(S_{-\\beta}v_\\lambda^+\\ne0\\). Place \\(\\mathfrak{osp}\\) inside \\(\\mathfrak{gl}(V)\\) and reuse the model of Theorem 1; setting the variables outside the \\(\\mathfrak{gl}(N|M)\\) block to zero sends \\(S_{-\\beta}v\\) to \\(S\\,\\mathrm{vac}\\ne0\\) in the model of \\(\\mathfrak{gl}(N|M)\\)."), children: [
      { id: "prop-9-primitive", text: tr("被 \\(\\mathfrak n^+\\) 零化、权为 \\(\\lambda-\\beta\\)：\\(E_{a,b}\\mapsto T_{a,b}\\) 把 \\(U(\\mathfrak{gl}(N|M))\\) 映到 \\(U(\\mathfrak{osp})\\)，Theorem 1 的前半对任意模成立，直接可用；其余正根向量张成的空间与 \\(\\mathfrak{gl}\\) 的括号封闭。", "Annihilated by \\(\\mathfrak n^+\\), weight \\(\\lambda-\\beta\\): \\(E_{a,b}\\mapsto T_{a,b}\\) maps \\(U(\\mathfrak{gl}(N|M))\\) to \\(U(\\mathfrak{osp})\\), and the first half of Theorem 1, proved for any module, applies; the span of the other positive root vectors is closed under brackets with \\(\\mathfrak{gl}\\)."), children: [
        { id: "def-osp", text: tr("\\(U(\\mathfrak{osp})\\) 的可信定义：生成元是论文 §2.4 的根向量矩阵，关系由矩阵的超括号给出。", "The trusted definition of \\(U(\\mathfrak{osp})\\): the generators are the root vector matrices of §2.4, the relations are given by the super brackets of the matrices.") },
        { id: "thm-1-primitive", text: tr("Theorem 1 的前半（见上）。", "The first half of Theorem 1 (above).") },
      ] },
      { id: "model", text: tr("Theorem 1 的模型（见上），现在对任意奇偶序列成立：\\(V\\) 按这个次序的奇偶序列不是标准的。", "The model of Theorem 1 (above), now valid for any parity sequence: the parity sequence of \\(V\\) in this order is not the standard one.") },
    ] },
    { id: "thm-1-unique", text: tr("Theorem 1 唯一性的论证（见上）：只用到一个 \\(U(\\mathfrak{gl})\\)-模和一个到模型的同态，原样适用。", "The uniqueness argument of Theorem 1 (above): it only uses a \\(U(\\mathfrak{gl})\\)-module with a homomorphism to the model, so it applies unchanged.") },
  ] },
  { id: "conj-8-plus", text: tr("Conjecture 8（\\(\\mathfrak{osp}\\)，\\(\\beta=\\delta_s+\\epsilon_t\\)）：Hom 一维。同态存在由 Musson 的 Šapovalov 元给出；一维（唯一性）已在 Lean 里证明并认证。", "Conjecture 8 (\\(\\mathfrak{osp}\\), \\(\\beta=\\delta_s+\\epsilon_t\\)): Hom is one-dimensional. A homomorphism exists by Musson's Šapovalov elements; one-dimensionality (uniqueness) is proved in Lean and certified.") },
  { id: "plan-later", text: tr("Kac 模（Lemma 4、Theorem 5、Remark 7）与 Corollary 3 的“唯一”：没有写成 Lean，也不计划。Kac 模的维数命题现在有纸面证明（经典论证）与计算核对；Corollary 3 的“唯一”照原文不成立（计算）。Corollary 3 的存在部分与 Example 10 已认证。", "Kac modules (Lemma 4, Theorem 5, Remark 7) and the “unique” of Corollary 3: not written in Lean, and not planned. The dimension statement for Kac modules now has a proof on paper (a classical argument) and a computed check; the “unique” of Corollary 3 is false as printed (computed). The existence half of Corollary 3 and Example 10 are certified.") },
];

function routeTree(nodes) {
  const rows = nodes.filter(node => itemById.has(node.id)).map(node => {
    const item = itemById.get(node.id);
    return `<li>
      <div class="route-node" style="--c:${groupColor(item.group)}">
        <a class="route-title" href="#/lean/item/${item.id}">${renderMathText(item.title)}</a>
        ${statusBadge(item)}
        <p>${summaryHTML(node.text)}</p>
      </div>
      ${node.children ? routeTree(node.children) : ""}
    </li>`;
  });
  return rows.length ? `<ul class="route">${rows.join("")}</ul>` : "";
}

const COVERAGE_ORDER = ["certified", "proved", "stated", "definition", "not-formalized", "informal"];

function coverageBar(list) {
  const { counts } = coverage(list);
  const total = list.length || 1;
  const segment = status => counts[status]
    ? `<i class="seg seg-${status}" style="flex:${counts[status]}" title="${PAPER_STATUS[status].label} ${counts[status]}"></i>` : "";
  const parts = Object.entries(counts).filter(([, n]) => n).map(([status, n]) => `${PAPER_STATUS[status].label} ${n}`);
  return `<div class="cov-bar" role="img" aria-label="${tr(`${parts.join("，")}，共 ${total}`, `${parts.join(", ")}; ${total} in all`)}">
    ${COVERAGE_ORDER.map(segment).join("")}</div>`;
}

function coverageLegend() {
  return `<div class="cov-legend">${COVERAGE_ORDER.map(status => [status, PAPER_STATUS[status]]).map(([status, entry]) =>
    `<span title="${escapeHTML(entry.hint)}"><i class="seg seg-${status}"></i>${escapeHTML(entry.label)}</span>`).join("")}</div>`;
}

/** The three states side by side: certified statements, stated statements, computations. */
function threeStates() {
  const statementRow = ({ item, entry }) => `<li><code>${escapeHTML(shortName(entry.name))}</code> · <a href="#/lean/item/${item.id}">${renderMathText(item.title)}</a></li>`;
  const configs = [...new Set(statements.certified.map(({ item, entry }) => challengeConfig(item, entry.name)))];
  return `<div class="f-states">
    <section class="f-state certified">
      <h3><strong>${statements.certified.length}</strong>${tr("已证并经 comparator 认证", "Proved, certified by comparator")}</h3>
      <p>${tr(`Lean 证明，由 comparator 检查（<code>${escapeHTML(joinList(configs))}</code>）：陈述与 Challenge 文件里的相同，只用三条标准公理，证明在 Lean 内核里重放通过。`, `Proved in Lean and checked by comparator (<code>${escapeHTML(joinList(configs))}</code>): the statement is the one in the Challenge file, only the three standard axioms are used, and the proof replays in the Lean kernel.`)}</p>
      ${statements.certified.length ? `<ul>${statements.certified.map(statementRow).join("")}</ul>` : `<p class="f-empty">${tr("目前没有。", "None at present.")}</p>`}
    </section>
    <section class="f-state stated">
      <h3><strong>${statements.stated.length}</strong>${tr("只有陈述", "Stated only")}</h3>
      <p>${tr("写成了 Lean 命题（Challenge 文件，证明处是 <code>sorry</code>），还没有证明。", "Written as Lean propositions (in a Challenge file, with <code>sorry</code> as proof); not proved yet.")}</p>
      ${statements.stated.length ? `<ul>${statements.stated.map(statementRow).join("")}</ul>` : `<p class="f-empty">${tr("目前没有：Challenge 文件里的陈述都已证明。", "None at present: every statement of the Challenge files is proved.")}</p>`}
    </section>
    <section class="f-state computed">
      <h3><strong>${computations.length}</strong>${tr("只是算出来的", "Computed only")}</h3>
      <p>${tr("用程序做的精确计算（有理数或多项式），不是 Lean 证明。有些在算过的情形里是完整的符号计算而不是抽样，但程序本身没有经过验证。", "Exact computations by program (rational numbers or polynomials), not Lean proofs. Some are complete symbolic computations in the cases covered, not samples, but the programs themselves are not verified.")}</p>
      <ul>${computations.map(entry => `<li><a href="#/computations?at=${entry.id}">${renderMathText(entry.title)}</a></li>`).join("")}</ul>
    </section>
  </div>`;
}

function viewHome() {
  const targets = statements.certified;
  const { formal, total } = coverage(paperItems);
  const main = itemById.get("thm-1-primitive")?.lean?.[0];
  app.innerHTML = `
    <div class="page">
      ${leanNav("home")}
      <section class="hero">
        <div>
          <h1>${tr("Lean 形式化：Liu–Luo–Wang《gl(m|n) 的奇奇异向量公式》", "Lean formalization of Liu–Luo–Wang: the odd singular vector formula for gl(m|n)")}</h1>
          <div class="hero-math">
            <p>${escapeHTML(data.paper)}</p>
            <p>${tr(`这一部分把论文和它的 Lean 形式化放在一起看：定理说什么、哪一部分已证并认证、哪一部分只有陈述、论文的每个编号条目对应哪些 Lean 声明。Lean 工程就在本站仓库（<code>${escapeHTML(data.repository)}</code>）的 <code>lean/</code> 目录里。`, `This part puts the paper and its Lean formalization side by side: what the theorem says, which part is proved and certified, which part is only stated, and which Lean declarations correspond to each numbered item of the paper. The Lean project is in the <code>lean/</code> directory of this site's repository (<code>${escapeHTML(data.repository)}</code>).`)}</p>
            <p class="f-source">${tr(`${escapeHTML(data.toolchain)}；数据取自提交 <code>${escapeHTML(data.source.commit.slice(0, 7))}</code>（${escapeHTML(data.source.date)}）。`, `${escapeHTML(data.toolchain)}; data from commit <code>${escapeHTML(data.source.commit.slice(0, 7))}</code> (${escapeHTML(data.source.date)}).`)}</p>
          </div>
          <div class="actions">
            <a class="button primary" href="${READER}">${tr("边读原文边对照", "Read the paper side by side")}</a>
            <a class="button" href="#/lean-reading">${tr("怎么读 Lean 陈述", "How to read the Lean statements")}</a>
            <a class="button" href="#/computations">${tr("计算核对", "Computations")}</a>
          </div>
        </div>
        <dl class="stats f-stats">
          <div><dt>${targets.length}</dt><dd>${tr("已证并认证的命题", "statements proved and certified")}</dd></div>
          <div><dt>${statements.stated.length}</dt><dd>${tr("只有陈述的命题", "statements stated only")}</dd></div>
          <div><dt>${computations.length}</dt><dd>${tr("项计算核对（不是证明）", "computed checks (not proofs)")}</dd></div>
          <div><dt>${data.source.leanLines}</dt><dd>${tr("行 Lean", "lines of Lean")}</dd></div>
        </dl>
      </section>

      <h2 class="section-title">${tr("定理说什么", "What the theorem says")}</h2>
      <div class="prose f-prose">
        ${leanLinks(renderMarkdown(THEOREM_TEXT(), resolveConcept).html)}
        ${main ? `<p>${tr(`已认证的第一条在 Lean 里的写法（<a href="#/lean/item/thm-1-primitive">条目</a>，<a href="#/lean-reading">逐项读法</a>）：`, `The first certified statement as Lean writes it (<a href="#/lean/item/thm-1-primitive">item</a>, <a href="#/lean-reading">read term by term</a>):`)}</p><pre class="lean"><code>${escapeHTML(main.code)}</code></pre>` : ""}
      </div>

      <h2 class="section-title">${tr("三种状态", "Three states")}</h2>
      <p class="muted-text">${tr("本站把关于论文的结论分成三种，处处分开标出：已证并经 comparator 认证的，只有 Lean 陈述的，只是算出来的。", "The site sorts what it says about the paper into three states and marks them apart everywhere: proved and certified by comparator, stated in Lean only, and computed only.")}</p>
      ${threeStates()}

      <h2 class="section-title">${tr("各定理的组成", "How the theorems are put together")}</h2>
      <p class="muted-text">${tr(`每个方框是清单里的一个条目，点开可以看 Lean 陈述和证明要点。完整的依赖关系见<a href="#/lean/graph">条目依赖图</a>；论文的证明见<a href="#/paper-guide">论文导读</a>。`, `Each box is an item of the registry; open it for its Lean statement and the outline of its proof. All the dependencies are in the <a href="#/lean/graph">dependency graph</a>; the paper's proof is described in the <a href="#/paper-guide">guide to the paper</a>.`)}</p>
      <div class="f-route">${routeTree(ROUTE())}</div>

      <h2 class="section-title">${tr("论文覆盖情况", "Coverage of the paper")}</h2>
      <p class="muted-text">${tr(`论文的 ${paperItems.length} 个编号条目按节统计，${formal}/${total} 个已写成 Lean（定义或陈述）。逐条的对应在原文阅读器右栏的“Lean 形式化”页签里，<a href="${READER}">打开</a>；点节名直接翻到那一节。`, `The ${paperItems.length} numbered items of the paper, by section; ${formal}/${total} are written in Lean (as definitions or statements). The item-by-item correspondence is in the “Lean formalization” tab of the reader's side panel (<a href="${READER}">open it</a>); click a section name to go straight to that section.`)}</p>
      ${coverageLegend()}
      <table class="f-table cov-table">
        <tbody>${paperSections.map(section => {
          const list = paperItems.filter(entry => entry.section === section.id);
          const { formal: done, total: all } = coverage(list);
          return `<tr><td class="nowrap"><a href="${READER}&sec=${section.id}">${escapeHTML(section.title)}</a></td>
            <td class="cov-cell">${coverageBar(list)}</td><td class="nowrap">${done}/${all}</td></tr>`;
        }).join("")}</tbody>
      </table>

      <h2 class="section-title">${tr("comparator 认证的命题", "Statements certified by comparator")} <a class="how-to-read" href="#/lean-reading">${tr("怎么读？", "How to read this")}</a></h2>
      <p class="muted-text">${tr("这些命题写在 Challenge 文件里，由 comparator 检查：Solution 中的陈述与之相同，只用标准公理，并在 Lean 内核中重放通过。共 36 个配置、159 条。检查的经过（在构建服务器 bleu 上）：2026-12-06，除 d21-mixed 外的 34 个配置（149 条）在提交 c4fe298 的源码上一次全部重跑通过，d21-mixed（3 条）随后在同一棵源码树上单独通过（提交 b4665cf）；2026-12-07，在提交 a19dc71 的源码树整包构建之后，d21-mixed-all（7 条）与 d21-mixed 各自单独运行并通过。36 个配置没有在一次运行里一起重跑。", "These statements are written in the Challenge files and checked by comparator: the statements in Solution are the same, only the standard axioms are used, and the proofs replay in the Lean kernel. 36 configurations, 159 statements. How they were checked (on the build server bleu): on 2026-12-06 the 34 configurations other than d21-mixed (149 statements) were run again together on the sources of commit c4fe298, and all passed, and d21-mixed (3 statements) then passed on its own on the same source tree (commit b4665cf); on 2026-12-07, after a full build of the source tree of commit a19dc71, d21-mixed-all (7 statements) and d21-mixed were each run on their own and passed. The 36 configurations have not been run together in one run.")}</p>
      <table class="f-table">
        <thead><tr><th>${tr("命题", "Statement")}</th><th>${tr("目标名", "Target")}</th><th>${tr("配置", "Configuration")}</th></tr></thead>
        <tbody>${targets.map(({ item, entry }) => `<tr>
          <td><a href="#/lean/item/${item.id}">${renderMathText(item.title)}</a></td>
          <td><code>${escapeHTML(shortName(entry.name))}</code></td>
          <td class="nowrap"><code>${escapeHTML(challengeConfig(item, entry.name))}</code></td>
        </tr>`).join("")}</tbody>
      </table>

      ${groups.map(group => {
        const list = items.filter(item => item.group === group.id);
        return `<section class="f-group" id="group-${group.id}">
          <h2 class="section-title" style="--c:${groupColor(group.id)}"><i class="group-dot"></i>${renderMathText(group.title)}</h2>
          <p>${summaryHTML(group.summary)}</p>
          ${itemTable(list)}
        </section>`;
      }).join("")}
    </div>`;
}

/* ---------- dependency graph ---------- */

/** The node class of an item in the graph (src/graph-view.js draws the shapes). */
function graphStatus(item) {
  if (item.kind === "definition") return "definition";
  if (certifiedTargets(item).length) return "lean-certified";
  return item.status;
}

async function viewGraph(params) {
  const focus = itemById.has(params.get("focus")) ? params.get("focus") : null;
  const mode = params.get("mode") ?? (focus ? "closure" : "full");
  const direction = params.get("dir") ?? "TB";
  let shown = items;
  if (focus && mode === "closure") shown = items.filter(item => item.id === focus || closure(itemById, focus, "uses").has(item.id));
  else if (focus && mode === "neighborhood") {
    const near = new Set([focus, ...closure(itemById, focus, "uses"), ...closure(itemById, focus, "usedBy")]);
    shown = items.filter(item => near.has(item.id));
  }
  const usedGroups = groups.filter(group => shown.some(item => item.group === group.id));
  const update = changes => {
    const next = new URLSearchParams(params);
    for (const [key, value] of Object.entries(changes)) {
      if (value) next.set(key, value); else next.delete(key);
    }
    location.hash = `#/lean/graph${next.size ? `?${next}` : ""}`;
  };
  app.innerHTML = `
    <div class="graph-page">
      ${leanNav("graph")}
      <div class="graph-toolbar">
        <label>${tr("聚焦", "Focus")}
          <input list="graph-options" id="graph-focus" value="${escapeHTML(focus ?? "")}" placeholder="${tr("条目名或 id", "Item name or id")}" />
        </label>
        <datalist id="graph-options">${items.map(item => `<option value="${item.id}">${escapeHTML(plainTitle(item.title))}</option>`).join("")}</datalist>
        <select id="graph-mode"${focus ? "" : " disabled"}>
          <option value="closure"${mode === "closure" ? " selected" : ""}>${tr("它依赖的条目", "What it depends on")}</option>
          <option value="neighborhood"${mode === "neighborhood" ? " selected" : ""}>${tr("依赖与下游", "Dependencies and dependents")}</option>
          <option value="full"${mode === "full" ? " selected" : ""}>${tr("全图", "Whole graph")}</option>
        </select>
        <select id="graph-dir">
          <option value="TB"${direction === "TB" ? " selected" : ""}>${tr("纵向", "Vertical")}</option>
          <option value="LR"${direction === "LR" ? " selected" : ""}>${tr("横向", "Horizontal")}</option>
        </select>
        <button class="button" id="graph-fit">${tr("适应窗口", "Fit to window")}</button>
        <a class="button" href="#/lean/graph">${tr("全图", "Whole graph")}</a>
        <a class="button" href="#/lean/graph?focus=thm-1-hom">${tr("Theorem 1 的全部", "All of Theorem 1")}</a>
        <span class="result-count">${tr(`${shown.length} 个条目`, `${shown.length} items`)}</span>
      </div>
      <div class="graph-legend">
        ${usedGroups.map(group => `<span class="legend-item"><i style="--c:${groupColor(group.id)}"></i>${renderMathText(group.title)}</span>`).join("")}
        <span class="legend-item">${tr("标签形：已证并认证；点线框：只有陈述；虚线框：未形式化；普通框：可信定义。箭头由被依赖的条目指向使用它的条目；点击节点高亮上下游", "Tag shape: proved and certified; dotted frame: stated only; dashed frame: not formalized; plain frame: trusted definition. Arrows point from an item to the items that use it; click a node to highlight its dependencies and dependents")}</span>
      </div>
      <div class="graph-body">
        <div id="graph" class="graph-canvas"><div class="graph-loading">${tr("布局中…", "Laying out…")}</div></div>
        <aside class="graph-info" id="graph-info"></aside>
      </div>
    </div>`;
  const info = app.querySelector("#graph-info");
  const showInfo = id => {
    const item = id ? itemById.get(id) : null;
    if (!item) {
      info.innerHTML = `<p class="muted-text">${tr("点击节点查看摘要。", "Click a node to see its summary.")}</p>`;
      return;
    }
    info.innerHTML = `
      <h3>${renderMathText(item.title)}</h3>
      <div class="card-en">${renderMathText(item.paper ?? "")}</div>
      <div class="badges">${statusBadge(item)}${computedBadge(computationsByItem.get(item.id)?.length ?? 0)}<span class="badge kind">${KIND_LABEL[item.kind] ?? item.kind}</span></div>
      <p>${summaryHTML(item.summary)}</p>
      <p class="muted-text">${renderMathText(groupById.get(item.group)?.title ?? "")} · ${tr(`依赖 ${closure(itemById, item.id, "uses").size} 条 · 下游 ${closure(itemById, item.id, "usedBy").size} 条`, `depends on ${closure(itemById, item.id, "uses").size} · used by ${closure(itemById, item.id, "usedBy").size}`)}</p>
      <div class="actions">
        <a class="button primary" href="#/lean/item/${item.id}">${tr("打开条目", "Open item")}</a>
        <a class="button" href="#/lean/graph?focus=${item.id}&dir=${direction}">${tr("以此聚焦", "Focus on this")}</a>
      </div>`;
  };
  showInfo(focus);
  const chooseFocus = event => {
    const value = event.target.value.trim();
    const match = itemById.get(value) ?? items.find(item => item.title === value || plainTitle(item.title) === value);
    if (match) update({ focus: match.id, mode: params.get("mode") ?? "closure" });
  };
  app.querySelector("#graph-focus").addEventListener("change", chooseFocus);
  app.querySelector("#graph-mode").addEventListener("change", event => update({ mode: event.target.value }));
  app.querySelector("#graph-dir").addEventListener("change", event => update({ dir: event.target.value }));

  const { mountGraph } = await import("../src/graph-view.js");
  const container = app.querySelector("#graph");
  if (!container) return;
  container.innerHTML = "";
  // The site's graph component draws "concepts"; an item plays that role, with its group as the
  // layer, and a node class for its state.
  const graph = mountGraph(container, {
    concepts: shown.map(item => ({
      id: item.id,
      title: plainTitle(item.title),
      layer: item.group,
      status: graphStatus(item),
      deps: item.uses ?? [],
    })),
    focusId: focus,
    highlight: focus && mode !== "closure" ? focus : null,
    direction,
    colorOf: groupColor,
    onSelect: showInfo,
  });
  app.querySelector("#graph-fit").addEventListener("click", () => graph.fit());
  return () => graph.destroy();
}

/* ---------- items ---------- */

function viewItems(params) {
  const query = params.get("q") ?? "";
  const status = params.get("status") ?? "";
  const list = items.filter(item => !status || item.status === status);
  const filter = (value, label) => {
    const next = new URLSearchParams(params);
    if (value) next.set("status", value); else next.delete("status");
    const suffix = next.toString() ? `?${next}` : "";
    return `<a class="chip${status === value ? " active" : ""}" href="#/lean/items${suffix}">${label}</a>`;
  };
  const used = Object.entries(STATUS_LABEL).filter(([value]) => items.some(item => item.status === value));
  app.innerHTML = `
    <div class="page">
      ${leanNav("items")}
      <div class="page-head"><h1>${tr("全部条目", "All items")}</h1>
        <p class="muted-text" id="lean-count"></p></div>
      <div class="f-filter lean-items-filter">
        <input type="search" id="lean-q" value="${escapeHTML(query)}" placeholder="${tr("搜索条目、论文编号、Lean 声明…", "Search items, paper numbers, Lean declarations…")}" autocomplete="off" />
        <div class="chips">${filter("", tr("全部", "All"))}${used.map(([value, label]) => filter(value, label)).join("")}</div>
      </div>
      ${list.length ? itemTable(list) : `<p class="muted-text">${tr("没有这个状态的条目。", "No items with this status.")}</p>`}
    </div>`;
  const input = app.querySelector("#lean-q");
  const count = app.querySelector("#lean-count");
  const apply = () => {
    const value = input.value.trim();
    let shown = 0;
    for (const row of app.querySelectorAll("tr[data-id]")) {
      row.hidden = !matchesQuery(itemById.get(row.dataset.id), value);
      if (!row.hidden) shown += 1;
    }
    count.textContent = tr(
      `共 ${items.length} 条${status ? `，${STATUS_LABEL[status]} ${list.length} 条` : ""}${value ? `，关键词“${value}”匹配 ${shown} 条` : ""}。“已证明”的定义条目指可信定义，不是定理。`,
      `${items.length} items${status ? `; ${STATUS_LABEL[status].toLowerCase()}: ${list.length}` : ""}${value ? `; ${shown} match “${value}”` : ""}. A definition item with status “proved” is a trusted definition, not a theorem.`,
    );
    const next = new URLSearchParams(params);
    if (value) next.set("q", value); else next.delete("q");
    history.replaceState(null, "", `#/lean/items${next.size ? `?${next}` : ""}`);
  };
  input.addEventListener("input", apply);
  apply();
}

function viewItem(id) {
  const item = itemById.get(id);
  if (!item) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("未找到条目", "Item not found")}</h1><p>${tr(`没有 id 为 <code>${escapeHTML(id)}</code> 的条目。`, `There is no item with id <code>${escapeHTML(id)}</code>.`)}<a href="#/lean/items">${tr("回到条目列表", " Back to the items")}</a></p></div>`;
    return;
  }
  const group = groupById.get(item.group);
  const notes = item.notes ? leanLinks(renderMarkdown(item.notes, resolveConcept).html) : "";
  const targets = certifiedTargets(item);
  const declarations = (item.lean ?? []).map(entry => `
    <div class="decl">
      <div class="decl-head"><code>${escapeHTML(entry.name)}</code>${targets.includes(entry.name) ? `<span class="badge status status-f-certified">${tr("comparator 目标", "comparator target")}</span>` : /^Challenge\//.test(entry.file) && item.status === "stated" ? `<span class="badge status status-f-stated">${tr("只有陈述", "stated only")}</span>` : ""}${sourceLink(entry)}</div>
      ${entry.doc ? `<p class="decl-doc">${docHTML(entry.doc)}</p>` : ""}
      <pre class="lean"><code>${escapeHTML(entry.code)}</code></pre>
    </div>`).join("");
  const inPaper = paperItems.map((entry, index) => ({ entry, index })).filter(({ entry }) => (entry.items ?? []).includes(id));
  const chips = (ids, render) => ids?.length ? `<div class="chips">${ids.map(render).join("")}</div>` : `<p class="muted-text">${tr("无", "None")}</p>`;
  const computed = computationsByItem.get(id) ?? [];
  const concepts = conceptsOfItem.get(id) ?? [];
  app.innerHTML = `
    <div class="page concept-layout">
      <article class="article">
        <div class="crumbs"><a href="#/lean">${tr("形式化", "Formalization")}</a> › <a href="#/lean/items">${renderMathText(group?.title ?? "")}</a></div>
        <header class="concept-head" style="--c:${groupColor(item.group)}">
          <h1>${renderMathText(item.title)}</h1>
          <div class="concept-en">${renderMathText(item.paper ?? "")} <code>${escapeHTML(item.id)}</code></div>
          <div class="badges">${statusBadge(item)}${computedBadge(computed.length)}<span class="badge kind">${KIND_LABEL[item.kind] ?? item.kind}</span><a class="badge link-badge" href="#/lean/graph?focus=${item.id}">${tr("依赖图 →", "Dependency graph →")}</a></div>
          <p class="lead">${summaryHTML(item.summary)}</p>
        </header>
        <div class="prose">
          ${notes ? `<h2>${item.status === "proved" && item.kind !== "definition" ? tr("证明怎么展开", "How the proof unfolds") : tr("说明", "Notes")}</h2>${notes}` : ""}
          <h2>${tr("Lean 声明", "Lean declarations")} <a class="how-to-read" href="#/lean-reading">${tr("怎么读？", "How to read this")}</a></h2>
          ${declarations || `<p class="muted-text">${tr("还没有对应的 Lean 声明。", "No Lean declarations yet.")}</p>`}
        </div>
      </article>
      <aside class="aside">
        <section class="panel"><h4>${tr("在论文里", "In the paper")} <small>${inPaper.length}</small></h4>${inPaper.length
          ? `<ul class="exp-mini">${inPaper.map(({ entry, index }) => `<li><a href="${paperHref(entry.label, index)}" title="${tr("在原文阅读器里打开，旁边是逐条对照", "Open in the paper reader, with the item-by-item correspondence beside it")}">${escapeHTML(entry.label)}${paperPage(paperLabels, entry.label) ? ` <span class="page-tag">p.${paperPage(paperLabels, entry.label)}</span>` : ""}</a> ${paperStatusBadge(entry.status)}</li>`).join("")}</ul>`
          : `<p class="muted-text">${tr("论文里没有单独编号（论文默认使用的构造）。", "Not numbered on its own in the paper (a construction the paper uses implicitly).")}</p>`}</section>
        ${computed.length ? `<section class="panel"><h4>${tr("计算核对（不是证明）", "Computed checks (not proofs)")} <small>${computed.length}</small></h4><ul class="exp-mini">${computed.map(entry =>
          `<li><a href="#/computations?at=${entry.id}">${renderMathText(entry.title)}</a></li>`).join("")}</ul></section>` : ""}
        <section class="panel"><h4>${tr("相关概念", "Related concepts")} <small>${concepts.length}</small></h4>${chips(concepts, conceptChip)}</section>
        <section class="panel"><h4>${tr("直接依赖", "Direct dependencies")} <small>${item.uses?.length ?? 0}</small></h4>${chips(item.uses, itemChip)}</section>
        <section class="panel"><h4>${tr("被这些条目使用", "Used by")} <small>${item.usedBy?.length ?? 0}</small></h4>${chips(item.usedBy, itemChip)}</section>
        ${targets.length ? `<section class="panel"><h4>${tr("认证", "Certification")} <small>${targets.length}</small></h4><ul class="exp-mini">${targets.map(target =>
          `<li><code>${escapeHTML(shortName(target))}</code> <span class="f-source">${escapeHTML(challengeConfig(item, target))}</span></li>`).join("")}</ul></section>` : ""}
      </aside>
    </div>`;
}

/* ---------- Lean files ---------- */

function declarationsByFile() {
  const byFile = new Map();
  for (const item of items) for (const entry of item.lean ?? []) {
    if (!byFile.has(entry.file)) byFile.set(entry.file, []);
    byFile.get(entry.file).push({ entry, item });
  }
  for (const rows of byFile.values()) rows.sort((a, b) => a.entry.line - b.entry.line);
  return byFile;
}

function viewFiles() {
  const files = [...declarationsByFile().entries()].sort(([a], [b]) => a.localeCompare(b));
  app.innerHTML = `
    <div class="page">
      ${leanNav("files")}
      <div class="page-head"><h1>${tr("按 Lean 文件", "By Lean file")}</h1>
        <p class="muted-text">${tr("清单里登记的声明，按源文件和行号排列。点位置在本站查看源码（本仓库的 <code>lean/</code> 目录）；“GitHub ↗”在私有仓库里打开，需要权限。要人来读的只有 <code>Challenge/</code> 与 <code>OddSingularVector/Defs/</code>，见<a href=\"#/lean-reading\">怎么读 Lean 陈述</a>。", "The declarations of the registry, by source file and line. Click a location to view the source on this site (the <code>lean/</code> directory of this repository); “GitHub ↗” opens it in the private repository, which requires access. Only <code>Challenge/</code> and <code>OddSingularVector/Defs/</code> need a human reader; see <a href=\"#/lean-reading\">how to read the Lean statements</a>.")}</p></div>
      ${files.map(([file, rows]) => `<section class="f-group">
        <h2 class="section-title"><code>${escapeHTML(file)}</code>${sourceLoader(file) ? ` <a class="f-source" href="#/lean/src/${encodeURIComponent(file)}">${tr("查看源码", "View source")}</a>` : ""}</h2>
        <table class="f-table">
          <thead><tr><th>${tr("位置", "Location")}</th><th>${tr("声明", "Declaration")}</th><th>${tr("条目", "Item")}</th></tr></thead>
          <tbody>${rows.map(({ entry, item }) => `<tr>
            <td class="nowrap">${sourceLink(entry)}</td>
            <td><code>${escapeHTML(shortName(entry.name))}</code></td>
            <td><a href="#/lean/item/${item.id}">${renderMathText(item.title)}</a></td>
          </tr>`).join("")}</tbody>
        </table>
      </section>`).join("")}
    </div>`;
}

const LEAN_KEYWORD = /\b(theorem|lemma|def|structure|inductive|instance|abbrev|namespace|section|end|open|variable|universe|import|noncomputable|private|protected|include|omit|where|by|sorry)\b/g;

function leanLineHTML(line, state) {
  // Block comments and docstrings span lines; `state.comment` carries that across lines.
  let html = "";
  let rest = line;
  while (rest.length) {
    if (state.comment) {
      const close = rest.indexOf("-/");
      const end = close < 0 ? rest.length : close + 2;
      html += `<span class="tok-comment">${escapeHTML(rest.slice(0, end))}</span>`;
      rest = rest.slice(end);
      if (close >= 0) state.comment = false;
      continue;
    }
    const block = rest.indexOf("/-");
    const lineComment = rest.indexOf("--");
    if (lineComment >= 0 && (block < 0 || lineComment < block)) {
      html += escapeHTML(rest.slice(0, lineComment)).replace(LEAN_KEYWORD, '<span class="tok-key">$1</span>');
      html += `<span class="tok-comment">${escapeHTML(rest.slice(lineComment))}</span>`;
      rest = "";
    } else if (block >= 0) {
      html += escapeHTML(rest.slice(0, block)).replace(LEAN_KEYWORD, '<span class="tok-key">$1</span>');
      rest = rest.slice(block);
      state.comment = true;
    } else {
      html += escapeHTML(rest).replace(LEAN_KEYWORD, '<span class="tok-key">$1</span>');
      rest = "";
    }
  }
  return html;
}

async function viewSource(file, params) {
  const loader = sourceLoader(file ?? "");
  if (!loader) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("没有这个文件的源码", "No source for this file")}</h1><p>${tr(`<code>${escapeHTML(file ?? "")}</code> 不在本仓库的 <code>lean/</code> 里。`, `<code>${escapeHTML(file ?? "")}</code> is not in the <code>lean/</code> directory of this repository.`)}<a href="#/lean/files">${tr("回到文件列表", " Back to the files")}</a></p></div>`;
    return false;
  }
  app.innerHTML = `<div class="page"><p class="muted-text">${tr("正在读取源码…", "Loading the source…")}</p></div>`;
  const text = await loader();
  if (!ctx.isCurrent()) return true;
  const target = Number(params.get("L")) || null;
  const marks = new Map();
  for (const { entry, item } of declarationsByFile().get(file) ?? []) {
    if (!marks.has(entry.line)) marks.set(entry.line, []);
    marks.get(entry.line).push(item);
  }
  const state = { comment: false };
  const lines = text.replace(/\n$/, "").split("\n");
  const rows = lines.map((line, index) => {
    const number = index + 1;
    const linked = marks.get(number);
    return `<tr id="L${number}" class="${[linked ? "f-decl-line" : "", number === target ? "f-hit" : ""].filter(Boolean).join(" ")}">
      <td class="ln"><a href="#/lean/src/${encodeURIComponent(file)}?L=${number}">${number}</a></td>
      <td class="mark">${linked ? linked.map(item => `<a href="#/lean/item/${item.id}" title="${escapeHTML(plainTitle(item.title))}">◆</a>`).join("") : ""}</td>
      <td class="code">${leanLineHTML(line, state) || " "}</td>
    </tr>`;
  });
  const declared = declarationsByFile().get(file) ?? [];
  app.innerHTML = `
    <div class="page">
      <div class="page-head"><div class="crumbs"><a href="#/lean">${tr("形式化", "Formalization")}</a> › <a href="#/lean/files">${tr("Lean 文件", "Lean files")}</a> › ${escapeHTML(file)}</div>
        <h1><code>${escapeHTML(file)}</code></h1>
        <p class="muted-text">${tr(`${lines.length} 行，取自本仓库的 <code>lean/${escapeHTML(file)}</code>（清单导出于提交 <code>${escapeHTML(data.source.commit.slice(0, 7))}</code>）。◆ 标出清单里登记的声明，点它打开对应的条目。`, `${lines.length} lines, from <code>lean/${escapeHTML(file)}</code> in this repository (registry exported at commit <code>${escapeHTML(data.source.commit.slice(0, 7))}</code>). ◆ marks a declaration of the registry; click it to open its item.`)}
          <a href="${escapeHTML(sourceURL(data, null, file))}" target="_blank" rel="noopener">GitHub ↗</a></p>
        ${declared.length ? `<div class="chips">${declared.map(({ entry, item }) => `<a class="chip" href="#/lean/src/${encodeURIComponent(file)}?L=${entry.line}" title="${escapeHTML(plainTitle(item.title))}">${escapeHTML(shortName(entry.name))}</a>`).join("")}</div>` : ""}
      </div>
      <div class="f-code"><table><tbody>${rows.join("")}</tbody></table></div>
    </div>`;
  const hit = target ? app.querySelector(`#L${target}`) : null;
  if (hit) hit.scrollIntoView({ block: "center" });
  return Boolean(hit);
}

/* ---------- concept pages: "Lean 里怎么表达" ---------- */

// Which declarations express a concept of the site, and which items it is linked to
// (content/lean-concepts.yaml, English notes in content/en/lean-concepts.yaml). The section is
// rendered on the concept page by src/main.js.
const leanConcepts = yaml.load(leanConceptsSource)?.concepts ?? {};
const leanConceptsEnglish = yaml.load(leanConceptsEnglishSource)?.concepts ?? {};

/** Concept ids linked to each item (the inverse of `items` in content/lean-concepts.yaml). */
const conceptsOfItem = new Map();
for (const [concept, spec] of Object.entries(leanConcepts)) for (const id of spec?.items ?? []) {
  if (!conceptsOfItem.has(id)) conceptsOfItem.set(id, []);
  conceptsOfItem.get(id).push(concept);
}

// Registry declarations by full and by short name (without `OddSingularVector.`).
const declByName = new Map();
for (const item of items) for (const entry of item.lean ?? []) {
  for (const name of [entry.name, shortName(entry.name)]) if (!declByName.has(name)) declByName.set(name, { entry, item });
}

const DECL_HEAD = /^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?(theorem|lemma|def|structure|inductive|abbrev|instance)\s+([^\s({[:]+)/;
const PROOF_KEYWORDS = new Set(["theorem", "lemma"]);
const MAX_BLOCK_LINES = 40;

/** The line index and keyword of the declaration `name` (trying its suffixes, as the exporter). */
function findDeclaration(lines, name) {
  const parts = name.split(".");
  for (let start = 0; start < parts.length; start++) {
    const candidate = parts.slice(start).join(".");
    for (let index = 0; index < lines.length; index++) {
      const match = DECL_HEAD.exec(lines[index]);
      if (match?.[2] === candidate) return { index, keyword: match[1] };
    }
  }
  return null;
}

/** A definition in full (its block, up to the next blank line); a theorem with its statement only. */
function declarationBlock(lines, index, keyword) {
  const block = [];
  for (let at = index; at < lines.length && lines[at].trim(); at++) {
    const line = lines[at];
    if (PROOF_KEYWORDS.has(keyword)) {
      if (at > index && line.trim().startsWith("|")) break;
      if (line.includes(":=")) {
        const head = line.split(":=")[0].trimEnd();
        if (head.trim()) block.push(head);
        break;
      }
    }
    if (block.length === MAX_BLOCK_LINES) { block.push("  …"); break; }
    block.push(line.trimEnd());
  }
  return block.join("\n");
}

function highlightLean(code) {
  const state = { comment: false };
  return code.split("\n").map(line => leanLineHTML(line, state)).join("\n");
}

async function conceptDeclaration(raw) {
  const spec = typeof raw === "string" ? { name: raw } : raw;
  const known = declByName.get(spec.name) ?? null;
  const file = known?.entry.file ?? spec.file;
  let found = null;
  let code = null;
  if (known && PROOF_KEYWORDS.has(known.entry.keyword)) {
    // The exported statement; a proof by pattern matching (`| …`) is left out.
    code = declarationBlock(known.entry.code.split("\n"), 0, known.entry.keyword);
    found = { index: known.entry.line - 1, keyword: known.entry.keyword };
  } else {
    const loader = sourceLoader(file ?? "");
    const lines = loader ? (await loader()).split("\n") : [];
    const atLine = known ? DECL_HEAD.exec(lines[known.entry.line - 1] ?? "") : null;
    found = atLine && spec.name.endsWith(atLine[2]) ? { index: known.entry.line - 1, keyword: atLine[1] } : findDeclaration(lines, spec.name);
    code = found ? declarationBlock(lines, found.index, found.keyword) : known?.entry.code ?? "";
  }
  return { name: spec.name, known, file, line: found ? found.index + 1 : known?.entry.line, code };
}

function conceptDeclarationHTML({ name, known, file, line, code }) {
  const item = known?.item;
  const target = item && certifiedTargets(item).includes(known.entry.name);
  const stated = item && !target && item.status === "stated" && /^Challenge\//.test(known.entry.file);
  const location = file ? sourceLink({ file, line }) : "";
  const itemLink = item ? `<a class="chip" href="#/lean/item/${item.id}" title="${tr("形式化条目", "Formalization item")}">${renderMathText(item.title)}</a>` : "";
  return `<div class="decl">
    <div class="decl-head"><code>${escapeHTML(name)}</code>${target ? `<span class="badge status status-f-certified">${tr("已证并认证", "proved, certified")}</span>` : ""}${stated ? `<span class="badge status status-f-stated">${tr("只有陈述", "stated only")}</span>` : ""}${itemLink}${location}</div>
    <pre class="lean"><code>${highlightLean(code)}</code></pre>
  </div>`;
}

function mathlibDocsURL({ name, module }) {
  return `https://leanprover-community.github.io/mathlib4_docs/${module.replaceAll(".", "/")}.html#${encodeURIComponent(name)}`;
}

function mathlibDeclarationHTML(entry) {
  return `<div class="decl">
    <div class="decl-head"><code>${escapeHTML(entry.name)}</code><span class="badge kind">Mathlib</span><span class="f-source">${escapeHTML(entry.module)}</span> <a class="f-source f-external" href="${escapeHTML(mathlibDocsURL(entry))}" target="_blank" rel="noopener">${tr("Mathlib 文档 ↗", "Mathlib docs ↗")}</a></div>
    <pre class="lean"><code>${highlightLean(entry.code ?? "")}</code></pre>
  </div>`;
}

/** Whether the concept page `id` gets the section "Lean 里怎么表达" (an entry with a note). */
export function hasConceptLean(id) {
  return Boolean(leanConcepts[id]?.note);
}

/**
 * The section "Lean 里怎么表达" of the concept page `id`: the note, the Mathlib declarations used
 * as they are, and the declarations of lean/ (definitions in full, theorems with their
 * statement). "" when the concept has no such entry. `resolve`: concept id → concept, for `[[id]]`.
 */
export async function conceptLeanHTML(id, { resolve = () => null } = {}) {
  const spec = leanConcepts[id];
  if (!spec?.note) return "";
  const note = tr(spec.note ?? "", leanConceptsEnglish[id]?.note);
  const declarations = await Promise.all((spec.decls ?? []).map(conceptDeclaration));
  return `<section class="prose concept-lean" id="lean-section">
    <h2>${tr("Lean 里怎么表达", "In Lean")} <a class="how-to-read" href="#/lean-reading">${tr("怎么读？", "How to read this")}</a></h2>
    ${note ? leanLinks(renderMarkdown(note, resolve).html) : ""}
    ${(spec.mathlib ?? []).map(mathlibDeclarationHTML).join("")}
    ${declarations.map(conceptDeclarationHTML).join("")}
  </section>`;
}

/* ---------- navigation and routing ---------- */

const LEAN_NAV = () => [
  ["home", "#/lean", tr("形式化总览", "Overview")],
  ["paper", READER, tr("论文对照", "Paper side by side")],
  ["graph", "#/lean/graph", tr("条目依赖图", "Dependency graph")],
  ["items", "#/lean/items", tr("全部条目", "All items")],
  ["files", "#/lean/files", tr("Lean 文件", "Lean files")],
];

function leanNav(active) {
  return `<nav class="lean-nav" aria-label="${tr("形式化", "Formalization")}">${LEAN_NAV().map(([id, href, label]) =>
    `<a href="${href}"${id === active ? ' class="active" aria-current="page"' : ""}>${label}</a>`).join("")}</nav>`;
}

/**
 * Renders the formalization page of `route` (`#/lean/<page>/<arg>`) into `target`. `context`:
 * `resolve` (concept id → concept, for `[[id]]` links), `concepts` (id → concept), `isCurrent`
 * (false once the site has moved on to another route), `redirect` (replace the route).
 * Returns a cleanup function or null.
 */
export async function renderFormalization(target, route, context) {
  app = target;
  ctx = context;
  const [page, arg] = route.rest ?? [];
  const params = route.params;
  if (page === "paper") {
    // The paper, item by item, is the reader's tab.
    const next = new URLSearchParams(params);
    if (next.has("section")) { next.set("sec", next.get("section")); next.delete("section"); }
    ctx.redirect(`${READER}${next.size ? `&${next}` : ""}`);
    return null;
  }
  app.classList.toggle("app-fill", page === "graph");
  let cleanup = null;
  if (page === "graph") cleanup = await viewGraph(params);
  else if (page === "items") viewItems(params);
  else if (page === "item") viewItem(arg);
  else if (page === "files") viewFiles();
  else if (page === "src") await viewSource(arg, params);
  else viewHome();
  return () => {
    cleanup?.();
    target.classList.remove("app-fill");
  };
}
