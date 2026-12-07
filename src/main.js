import "katex/dist/katex.min.css";
import "./styles.css";
import { setupComments } from "./comments.js";

const renderComments = setupComments({
  host: document.querySelector('#site-comments'),
  api: import.meta.env.VITE_CHATCOMMENT_API,
  site: import.meta.env.VITE_CHATCOMMENT_SITE,
  skip: typeof __COMMENT_SKIP__ === "undefined" ? [] : __COMMENT_SKIP__,
});

import {
  ancestors,
  byId,
  concepts,
  descendants,
  edgeCount,
  groupByLayer,
  kinds,
  layerById,
  layerLabel,
  layerColor,
  layers,
  search,
  sortIds,
  statuses,
  targets,
} from "./data.js";
import { escapeHTML, renderMarkdown, renderMathText } from "./markdown.js";
import { computationById, computations, computationsByConcept, computationsByPaperLabel, LOCATIONS } from "./computations.js";
import { casesHeadings, casesSection, computationFollowUps, experimentsHeadings, experimentsSection, sagePanel, sageTitle, viewCase, viewExperiment } from "./sage-views.js";
import { cases as sageCases, experiments as sageExperiments } from "./sage.js";
import { bookFrame, chapterSectionsHTML, chapters as bookChapters, crumbsHTML, introPage, pageHeading, pageLink, pageOfChapter, pageOfConcept, pageOfGuide, pagerHTML } from "./book.js";
import introSource from "../content/book/intro.md?raw";
import introEnglish from "../content/en/book/intro.md?raw";
import { parseHash } from "./route.js";
import { fillClassification } from "./classification.js";
import { fillThesisGame, mountThesisGame } from "./thesis-game.js";
import { viewWorkedExample, workedExamples, workedHeadings, workedSection } from "./worked.js";
import { citations, paperById, paperFileUrl, paperDownloadUrl, papers, sourceRefs, sourceDisplayRefs, isPdf, paperFormat } from "./papers.js";
import { PAPER_ID, matchesQuery, plainTitle } from "../formalization/model.js";
import { lang, tr, setLang, applyLang } from "./i18n.js";

const overviewModules = import.meta.glob("../content/overview/*.md", {
  eager: true,
  query: "?raw",
  import: "default",
});
const overviewPages = new Map(
  Object.entries(overviewModules).map(([path, source]) => [path.split("/").at(-1).replace(/\.md$/, ""), source]),
);
// English versions of the guides (content/en/overview/<name>.md).
const englishOverviewPages = new Map(
  Object.entries(import.meta.glob("../content/en/overview/*.md", { eager: true, query: "?raw", import: "default" }))
    .map(([path, source]) => [path.split("/").at(-1).replace(/\.md$/, ""), source]),
);
const searchInput = document.querySelector("#search");
const themeButton = document.querySelector("#theme");
// The formalization pages (formalization/views.js, `#/lean/...`), when the build includes them
// (see vite.config.js); they are loaded the first time one of them is opened.
const loadFormalization = __FORMALIZATION__ ? () => import("../formalization/views.js") : null;
const NAV_CARET = '<svg class="nav-caret" viewBox="0 0 10 10" aria-hidden="true"><path d="M2 3.5 5 6.5 8 3.5" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round"/></svg>';

applyLang();
document.querySelector("#tabs").innerHTML = navHTML(siteNav());
localizeChrome();
/**
 * The site's navigation: top-level entries, some with a menu. An entry's `route` (or its items'
 * routes) is the route name that marks it as the current one (see setActiveTab).
 */
function siteNav() {
  return [
    { id: "home", href: "#/", label: tr("总览", "Home"), route: "home" },
    { id: "book", href: "#/book", label: tr("正文", "Text"), route: "book" },
    { id: "compute", label: tr("计算", "Computation"), items: [
      { route: "computations", href: "#/computations", label: tr("计算核对", "Computed checks"), hint: tr("公式的验证、从小情形猜公式、osp 型的消元：算出来的，不是证明", "Checking the formula, guessing it from small cases, elimination for osp: computed, not proved") },
      { route: "experiments", href: "#/experiments", label: tr("SageMath 实验", "SageMath experiments"), hint: tr("Conjecture 8 推到 401 个情形、公式与 Example 10 的重算、猜测 C1", "Conjecture 8 in 401 cases, the formula and Example 10 recomputed, conjecture C1") },
      { route: "cases", href: "#/cases", label: tr("案例", "Cases"), hint: tr("28 个 osp 奇异向量的逐项数据", "The singular vectors of 28 cases of osp, term by term") },
      { route: "worked", href: "#/worked", label: tr("公式演算", "Worked examples"), hint: tr("osp 的链和公式代入 6 个例子、例外型的 Casimir 乘积代入 5 个例子，逐步算到 c·v，与直接求解对比；例外型全部 43 个奇正根的表", "The chain-sum formula in 6 examples for osp and the Casimir product in 5 for the exceptional types, step by step down to c·v, against the direct solution; a table of all 43 odd positive roots of the exceptional types") },
    ] },
    { id: "concepts", label: tr("概念", "Concepts"), items: [
      { route: "list", href: "#/list", label: tr("概念检索", "Browse concepts"), hint: tr("按层级、类型、状态筛选全部概念", "All concepts, filtered by layer, kind and status") },
      { route: "results", href: "#/results", label: tr("结论总表", "Results"), hint: tr("定理、猜想、例子与计算结果，按可信状态分组", "Theorems, conjectures, examples and computed results, by status") },
      { route: "graph", href: "#/graph", label: tr("依赖图", "Dependency graph"), hint: tr("概念之间的完整依赖", "How the concepts depend on each other") },
    ] },
    ...(loadFormalization ? [{ id: "lean", href: "#/lean", label: tr("形式化", "Lean"), route: "lean" }] : []),
    { id: "papers", href: "#/papers", label: tr("文献", "Papers"), route: "papers" },
  ];
}

/** The text of the page frame outside #app (brand, search box, buttons) in the current language. */
function localizeChrome() {
  document.querySelector(".brand-text strong").textContent = tr("奇奇异向量公式", "Odd singular vectors");
  document.querySelector(".brand-text small").textContent = tr("gl(m|n) · 校对 · Lean 形式化", "gl(m|n) · proofreading · Lean");
  searchInput.placeholder = tr("搜索概念、条目、正文…", "Search concepts, items, text…");
  themeButton.title = tr("切换明暗主题", "Light / dark theme");
  const langButton = document.querySelector("#lang");
  langButton.textContent = lang === "en" ? "中" : "EN";
  langButton.title = lang === "en" ? "中文" : "English";
  langButton.lang = lang === "en" ? "zh-CN" : "en";
}


function navHTML(entries) {
  return entries.map(entry => entry.items
    ? `<div class="nav-item" data-nav="${entry.id}">
        <button type="button" class="nav-top" aria-haspopup="true" aria-expanded="false">${escapeHTML(entry.label)}${NAV_CARET}</button>
        <div class="nav-menu">${entry.items.map(item => `<a href="${item.href}" data-route="${item.route}"><strong>${escapeHTML(item.label)}</strong>${item.hint ? `<small>${escapeHTML(item.hint)}</small>` : ""}</a>`).join("")}</div>
      </div>`
    : `<div class="nav-item" data-nav="${entry.id}"><a class="nav-top" href="${entry.href}" data-route="${entry.route}">${escapeHTML(entry.label)}</a></div>`).join("");
}

function closeNavMenus(except = null) {
  for (const item of document.querySelectorAll("#tabs .nav-item.open")) {
    if (item === except) continue;
    item.classList.remove("open");
    item.querySelector(".nav-top")?.setAttribute("aria-expanded", "false");
  }
}

document.addEventListener("click", event => {
  const top = event.target.closest("#tabs button.nav-top");
  if (top) {
    const item = top.parentElement;
    closeNavMenus(item);
    const open = !item.classList.contains("open");
    item.classList.toggle("open", open);
    top.setAttribute("aria-expanded", String(open));
    return;
  }
  if (!event.target.closest("#tabs .nav-menu")) closeNavMenus();
});
document.addEventListener("keydown", event => { if (event.key === "Escape") closeNavMenus(); });

const OVERVIEW_DOCS = {
  "paper-guide": {
    file: "paper",
    get crumb() { return tr("论文导读", "The paper"); },
    get title() { return tr("论文导读：Liu–Luo–Wang 证明了什么", "The paper: what Liu–Luo–Wang proved"); },
    get subtitle() { return tr("gl(m|n) 的 Verma 模里，atypical 权给出一个奇奇异向量的闭公式：记号、公式、证明的结构与用到的外部结果", "A closed formula for an odd singular vector of a Verma module of gl(m|n) at an atypical weight: notation, the formula, how the proofs go and what they use"); },
    get other() { return [["lean-reading", tr("怎么读 Lean 陈述", "How to read the Lean statements")], ["errata", tr("勘误", "Errata")], ["computations", tr("计算核对", "Computed checks")]]; },
    concepts: ["gl-mn", "atypical", "formula-s", "theorem-1", "shapovalov-element", "kac-module", "theorem-5", "conjecture-8"],
  },
  "lean-reading": {
    file: "lean-reading",
    get crumb() { return tr("怎么读 Lean 陈述", "Reading the Lean statements"); },
    get title() { return tr("怎么读 Lean 陈述", "How to read the Lean statements"); },
    get subtitle() { return tr("写给不读 Lean 的数学家：位置记号与论文记号的对照，主命题逐项读，哪些部分需要人来读和信任", "For mathematicians who do not read Lean: positions against the paper's indices, the main statements term by term, and which parts a human has to read and trust"); },
    get other() { return [["paper-guide", tr("论文导读", "The paper")], ["errata", tr("勘误", "Errata")]]; },
    concepts: ["gl-mn", "enveloping-algebra", "verma-module", "singular-vector", "atypical", "formula-s", "theorem-1", "lean-recursion"],
  },
  errata: {
    file: "errata",
    get crumb() { return tr("勘误", "Errata"); },
    get title() { return tr("勘误：arXiv 版需要更正的细节", "Errata: details of the arXiv version to correct"); },
    get subtitle() { return tr("逐条写原文、应为与依据；主结论不受影响", "Each with the printed text, the correction and its grounds; the main results are not affected"); },
    get other() { return [["paper-guide", tr("论文导读", "The paper")], ["computations", tr("计算核对", "Computed checks")]]; },
    concepts: ["weights", "shapovalov-element", "kac-module", "theorem-5", "osp", "example-10", "conjecture-8"],
  },
  classification: {
    file: "classification",
    get crumb() { return tr("各型的现状", "The state of each type"); },
    get title() { return tr("各型的奇奇异向量：已有的定理与猜想", "Odd singular vectors type by type: the theorem we have and a conjecture"); },
    get subtitle() { return tr("按分类与 Borel 收拢全书的结论：一条定理（各部分分认证、纸面、计算）、它的推论与一条猜想，以及逐格的现状", "The results of the book gathered along the classification and the Borel subalgebras: a theorem (its parts certified, on paper or computed), its corollary and a conjecture, and the state cell by cell"); },
    get other() { return [["paper-guide", tr("论文导读", "The paper")], ["computations", tr("计算核对", "Computed checks")], ["errata", tr("勘误", "Errata")]]; },
    concepts: ["superalgebra-classification", "borel-subalgebras", "conjecture-8", "chain-formula", "osp", "proposition-9", "theorem-1"],
  },
  borels: {
    file: "borels",
    get crumb() { return tr("每个 Borel 子代数", "Every Borel subalgebra"); },
    get title() { return tr("每个 Borel 子代数：gl(m|n) 的定理与二分不成立的例子", "Every Borel subalgebra: the theorem for gl(m|n), and where the dichotomy fails"); },
    get subtitle() { return tr("gl(m|n) 的每个 Borel 都有二分与显式向量；奇反射能传过去什么；D(2,1;α) 有三个奇单根的 Borel 上二分不成立，对每个 λ 的答案；两条支路与 osp(2m|2n) 的一族；osp、G(3)、F(4) 全部 Borel 的计算；F(4) 的第三个 Borel；sl(n|n) 与 psl(n|n)；最终的覆盖表", "Every Borel subalgebra of gl(m|n) has the dichotomy and an explicit vector; what odd reflections carry over; the dichotomy fails for the Borel subalgebra of D(2,1;α) with three odd simple roots, and the answer for every λ; two branches and the family in osp(2m|2n); computations for every Borel subalgebra of osp, G(3), F(4); the third Borel subalgebra of F(4); sl(n|n) and psl(n|n); the final coverage table"); },
    get other() { return [["classification", tr("各型的现状", "The state of each type")], ["computations", tr("计算核对", "Computed checks")], ["worked", tr("公式演算", "Worked examples")]]; },
    concepts: ["borel-subalgebras", "superalgebra-classification", "conjecture-8", "theorem-1", "gl-mn", "singular-vector", "chain-formula", "two-branches", "failure-set"],
  },
  "thesis-game": {
    file: "thesis-game",
    get crumb() { return tr("切割游戏", "The cutting game"); },
    get title() { return tr("osp(2|2m) 的最长奇根：发卡图上的切割游戏", "The longest odd root of osp(2|2m): a cutting game on a hairpin"); },
    get subtitle() { return tr("发卡形正根图、划分图、挖洞方程、游戏规则与唯一性的证明，可以在页面上玩", "The hairpin, partition graphs, the equations with a hole, the rules of the game and the proof of uniqueness, playable on the page"); },
    get other() { return [["classification", tr("各型的现状", "The state of each type")], ["computations", tr("计算核对", "Computed checks")], ["worked", tr("公式演算", "Worked examples")]]; },
    concepts: ["borel-subalgebras", "osp", "conjecture-8", "chain-formula", "symbol-criterion", "super-pbw", "singular-vector"],
  },
  computations: {
    file: "computations",
    get crumb() { return tr("计算核对", "Computed checks"); },
    get title() { return tr("计算核对：验证公式、猜公式与 osp 型的消元", "Computed checks: checking and guessing the formula, elimination for osp"); },
    get subtitle() { return tr("全部是精确计算（有理数或多项式），不是 Lean 证明", "All of them exact computations (rational numbers or polynomials), none of them a Lean proof"); },
    get other() { return [["experiments", tr("SageMath 实验", "SageMath experiments")], ["paper-guide", tr("论文导读", "The paper")], ["errata", tr("勘误", "Errata")]]; },
    concepts: ["formula-checks", "formula-s", "kac-dominance", "osp-elimination", "symbol-criterion", "conjecture-8", "example-10"],
  },
  experiments: {
    file: "experiments",
    get crumb() { return tr("SageMath 实验", "SageMath experiments"); },
    get title() { return tr("SageMath 实验：osp 型的奇异向量", "SageMath experiments: singular vectors of osp"); },
    get subtitle() { return tr("全部是精确计算，不是 Lean 证明；C1 是猜测", "All of them exact computations, none of them a Lean proof; C1 is a conjecture"); },
    get other() { return [["cases", tr("案例", "Cases")], ["worked", tr("公式演算", "Worked examples")], ["computations", tr("计算核对", "Computed checks")], ["errata", tr("勘误", "Errata")]]; },
    concepts: ["conjecture-8", "osp", "symbol-criterion", "osp-elimination", "example-10", "proposition-9", "formula-s"],
  },
  worked: {
    file: "worked",
    get crumb() { return tr("公式演算", "Worked examples"); },
    get title() { return tr("公式演算：链和公式与直接求解的对比", "Worked examples: the chain-sum formula against the direct solution"); },
    get subtitle() { return tr("osp 的 6 个例子与例外型的 5 个例子，逐步写成 W = … = c·v，再与直接解出的奇异向量对比；另有例外型全部 43 个奇正根的表；全部是算出来的，不是证明", "6 examples for osp and 5 for the exceptional types, written out step by step as W = … = c·v and compared with the singular vector solved for directly, and a table of all 43 odd positive roots of the exceptional types; all computed, not proved"); },
    get other() { return [["experiments", tr("SageMath 实验", "SageMath experiments")], ["cases", tr("案例", "Cases")], ["classification", tr("各型的现状", "The state of each type")]]; },
    concepts: ["chain-formula", "conjecture-8", "proposition-9", "example-10", "osp", "singular-vector", "borel-subalgebras", "superalgebra-classification"],
  },
  cases: {
    file: "cases",
    get crumb() { return tr("案例", "Cases"); },
    get title() { return tr("案例：osp 的奇异向量逐项", "Cases: singular vectors of osp, term by term"); },
    get subtitle() { return tr("28 个 (代数, 根)，精确计算，不是证明", "28 pairs (algebra, root), exact computation, not a proof"); },
    get other() { return [["experiments", tr("SageMath 实验", "SageMath experiments")], ["computations", tr("计算核对", "Computed checks")]]; },
    concepts: ["conjecture-8", "example-10", "proposition-9", "osp", "singular-vector", "verma-module"],
  },
};


const app = document.querySelector("#app");
const siteName = () => tr("gl(m|n) 的奇奇异向量公式", "The odd singular vector formula for gl(m|n)");
// The main result of the site: the default focus of the dependency graph.
const MAIN_CONCEPT = "theorem-1";

const resolve = (id) => byId.get(id);

const renderCache = new Map();
function rendered(concept) {
  const key = `${lang}:${concept.id}`;
  if (!renderCache.has(key)) {
    renderCache.set(key, renderMarkdown(concept.body, resolve, { leanBadge }));
  }
  return renderCache.get(key);
}

const statusOf = (concept) => concept.status ?? "classical";
const summaryHTML = concept => escapeHTML(concept.summary);

const STATEMENT_KINDS = new Set(["theorem", "lemma", "conjecture", "result", "example", "method"]);
// The results table, by status: first what is proved in Lean, then the paper's proofs, the open
// conjectures and what is only computed, classical results last.
const STATUS_ORDER = [
  "lean-certified",
  "paper",
  "conjecture",
  "computed",
  "literature",
  "classical",
].filter(status => statuses[status]);

function parseRoute() {
  return parseHash(location.hash);
}

function navigate(hash, replace = false) {
  if (replace) {
    history.replaceState(null, "", hash);
    render();
  } else {
    location.hash = hash;
  }
}

function layerBadge(layerId) {
  const layer = layerById.get(layerId);
  return `<span class="badge layer" style="--c:${layerColor(layerId)}">${layerLabel(layerId)} · ${escapeHTML(layer.title)}</span>`;
}
function kindBadge(kind) {
  return `<span class="badge kind">${escapeHTML(kinds[kind] ?? ({ problem: tr("问题", "Problem"), explanation: tr("解释", "Explanation") })[kind] ?? kind)}</span>`;
}
function statusBadge(concept) {
  const status = statusOf(concept);
  return `<span class="badge status status-${status}">${escapeHTML(statuses[status] ?? status)}</span>`;
}
function conceptLink(concept) {
  return `<a class="concept-link" href="#/c/${concept.id}" title="${escapeHTML(concept.summary)}" style="--c:${layerColor(concept.layer)}">${escapeHTML(concept.title)}</a>`;
}
function conceptCard(concept) {
  return `
    <a class="card concept-card" href="#/c/${concept.id}" style="--c:${layerColor(concept.layer)}">
      <div class="card-head"><strong>${escapeHTML(concept.title)}</strong></div>
      <div class="card-en">${escapeHTML(concept.alt)}</div>
      <p>${summaryHTML(concept)}</p>
      <div class="badges">${kindBadge(concept.kind)}${statusBadge(concept)}<span class="badge muted">${tr(`依赖 ${concept.deps.length} · 被引用 ${concept.dependents.length}`, `Uses ${concept.deps.length} · used by ${concept.dependents.length}`)}</span></div>
    </a>`;
}

function sourceItems(concept) {
  return sourceDisplayRefs(concept).map((ref) => {
    const text = escapeHTML(ref.text);
    if (ref.paper?.file) {
      const page = sourceLocation(ref);
      return `<a class="source-link" href="#/c/${concept.id}?paper=${ref.paper.id}${ref.page ? `&p=${ref.page}` : ""}${ref.sourceId ? `&source=${encodeURIComponent(ref.sourceId)}` : ""}" title="${tr(`在右侧打开原文：${escapeHTML(ref.paper.title)}`, `Open the source on the right: ${escapeHTML(ref.paper.title)}`)}">${text}${page}</a>`;
    }
    if (ref.paper) return `<a class="source-link plain" href="#/paper/${ref.paper.id}" title="${escapeHTML(ref.paper.title)}">${text}</a>`;
    return text;
  });
}

function paperCite(paper) {
  // The site's own paper has a Chinese and an English label (cite: [zh, en]).
  return escapeHTML((paper.own ? tr(paper.cite[0], paper.cite[1] ?? paper.cite[0]) : paper.cite[0]) ?? paper.id);
}

/** A citation label ("附录 B", "式 (1.2)") in the current language. */
const refLabel = label => (lang === "en"
  ? String(label ?? "").replace(/附录\s*/g, "Appendix ").replace(/式\s*\(/g, "Eq. (")
  : String(label ?? "").replace(/^Appendix\s+/, "附录 ").replace(/^[Ee]q\.\s*\(/, "式 ("));

function refChip(paper, ref, label = ref.label ?? ref.text, active = false) {
  const page = sourceLocation(ref);
  return `<button class="ref-chip${active ? " active" : ""}" type="button" data-pdf-jump data-paper="${paper.id}" data-page="${ref.page ?? ""}" data-source="${escapeHTML(ref.sourceId ?? "")}">${escapeHTML(refLabel(label))}${page}</button>`;
}

function sourceLocation(ref) {
  if (ref.page) return `<span class="page-tag">p.${ref.page}</span>`;
  return ref.anchor ? `<span class="page-tag">L${ref.anchor.startLine}–${ref.anchor.endLine}</span>` : "";
}

function showPdf(paperId, page, sourceId) {
  const paper = paperById.get(paperId);
  const frame = app.querySelector(".pdf-frame");
  if (!paper?.file || !frame) return false;
  const holder = document.createElement("div");
  holder.innerHTML = readerContent(paper, page, sourceId);
  const next = holder.firstElementChild;
  frame.replaceWith(next);
  loadPaperReaders();
  loadPdfFrames();
  updatePdfLocation(paperId, page, sourceId);
  return true;
}

function updatePdfLocation(paperId, page, sourceId) {
  const paper = paperById.get(paperId);
  for (const chip of app.querySelectorAll("[data-pdf-jump]")) {
    chip.classList.toggle("active", chip.dataset.paper === paperId && (Number(chip.dataset.page) || null) === page && (chip.dataset.source || "") === (sourceId || ""));
  }
  const title = app.querySelector("[data-pane-title]");
  if (title) title.innerHTML = `<strong>${paperCite(paper)}</strong> <span>${escapeHTML(paper.title)}</span>`;
  const external = app.querySelector("[data-pane-open]");
  if (external) external.href = paperFileUrl(paper, page);
  const download = app.querySelector("[data-paper-download]");
  if (download) { download.href = paperDownloadUrl(paper); download.textContent = tr(`下载 ${paperFormat(paper)}`, `Download ${paperFormat(paper)}`); }
  const full = app.querySelector("[data-pane-full]");
  if (full) full.href = paperRoute(paper, page, sourceId);
  const route = parseRoute();
  const params = new URLSearchParams(route.params);
  if (route.name === "c") params.set("paper", paperId);
  if (sourceId) params.set("source", sourceId);
  else params.delete("source");
  if (page) params.set("p", page);
  else params.delete("p");
  history.replaceState(null, "", `#/${route.name}/${route.arg}?${params}`);
}

function paperRoute(paper, page, sourceId) {
  const params = new URLSearchParams();
  if (page) params.set("p", page);
  if (sourceId) params.set("source", sourceId);
  return `#/paper/${paper.id}${params.size ? `?${params}` : ""}`;
}

function readerContent(paper, page) {
  return `<section class="pdf-frame" data-paper-reader="${paper.id}" data-page="${page || ""}" aria-label="${escapeHTML(paper.title)}"><p class="paper-status" role="status">${tr("正在读取原文…", "Loading the source…")}</p></section>`;
}

// A copy of the site can lack a paper's PDF (see README); a missing one would be answered with the
// site's own page and show the site inside the reader. The frame gets its address only after the
// file has been found to be a PDF.
const pdfChecks = new Map();
function pdfAvailable(paper) {
  if (!pdfChecks.has(paper.id)) {
    pdfChecks.set(paper.id, fetch(paperFileUrl(paper).split("#")[0], { method: "HEAD", cache: "no-store" })
      .then(response => response.ok && /^application\/pdf\b/.test(response.headers.get("content-type") || ""))
      .catch(() => false));
  }
  return pdfChecks.get(paper.id);
}

function missingPdf(paper) {
  const holder = document.createElement("div");
  const external = paper.url
    ? tr(`可以在 <a href="${escapeHTML(paper.url)}" target="_blank" rel="noopener">${paper.url.includes("arxiv.org") ? "arXiv" : "出版方"} ↗</a> 阅读。`,
      ` It can be read at <a href="${escapeHTML(paper.url)}" target="_blank" rel="noopener">${paper.url.includes("arxiv.org") ? "arXiv" : "the publisher"} ↗</a>.`)
    : "";
  holder.innerHTML = `<section class="pdf-frame pdf-missing" aria-label="${escapeHTML(paper.title)}"><p>${tr("这份站点副本没有原文的 PDF 文件（论文 PDF 不放进 Git，用 <code>npm run papers</code> 复制进来，见 README）。", "This copy of the site does not have the PDF of the source (the papers' PDFs are not kept in Git; copy them in with <code>npm run papers</code>, see the README).")}${external}</p></section>`;
  return holder.firstElementChild;
}

// The continuous reader of the paper on screen (src/paper-reader.js), if any.
let paperReader = null;

function closePaperReader() {
  paperReader?.instance.destroy();
  paperReader = null;
}

/** Mounts the continuous reader on `[data-paper-reader]`, once the PDF is known to exist. */
function loadPaperReaders() {
  const host = app.querySelector("[data-paper-reader]");
  if (!host || paperReader?.host === host) return;
  closePaperReader();
  const paper = paperById.get(host.dataset.paperReader);
  if (!paper) return;
  const entry = { host, paper, instance: { destroy() {}, goTo() {} } };
  paperReader = entry;
  pdfAvailable(paper).then(async available => {
    if (paperReader !== entry || !host.isConnected) return;
    if (!available) { host.replaceWith(missingPdf(paper)); paperReader = null; return; }
    const { mountPaperReader } = await import("./paper-reader.js");
    if (paperReader !== entry || !host.isConnected) return;
    host.replaceChildren();
    entry.instance = mountPaperReader(host, {
      url: paperFileUrl(paper).split("#")[0],
      initialPage: Number(host.dataset.page) || 1,
      onPage: page => {
        updatePdfLocation(paper.id, page, null);
        showOnPage(paper, page);
      },
      onOriginal: page => window.open(paperFileUrl(paper, page), "_blank", "noopener"),
    });
    showOnPage(paper, Number(host.dataset.page) || 1);
  });
}

/** The box "on this page" beside the reader: concepts citing the page and Lean items on it. */
function showOnPage(paper, page) {
  const box = app.querySelector("[data-on-page]");
  if (!box) return;
  const concepts = (citations.get(paper.id) ?? []).filter(({ refs }) => refs.some(ref => ref.page === page));
  const lean = formalizationPaper?.id === paper.id ? formalizationPaper.items.filter(entry => entry.page === page) : [];
  box.innerHTML = `
    <h4>${tr(`第 ${page} 页上`, `On page ${page}`)}</h4>
    ${concepts.length || lean.length ? `<ul>
      ${concepts.map(({ concept }) => `<li><a href="#/c/${concept.id}" class="concept-link" style="--c:${layerColor(concept.layer)}">${escapeHTML(concept.title)}</a></li>`).join("")}
      ${lean.map(entry => `<li><span class="badge status status-p-${entry.status}">${escapeHTML(PAPER_STATUS[entry.status]?.[0] ?? entry.status)}</span> ${escapeHTML(entry.label)}${entry.items.length ? ` · ${entry.items.map(item => `<a href="#/lean/item/${item.id}">${renderMathText(item.title)}</a>`).join(" · ")}` : ""}</li>`).join("")}
    </ul>` : `<p class="muted-text">${tr("这一页没有登记的概念或条目。", "Nothing registered on this page.")}</p>`}`;
}

function loadPdfFrames() {
  for (const frame of app.querySelectorAll("iframe.pdf-frame[data-src]")) {
    const paper = paperById.get(frame.dataset.paper);
    if (!paper) continue;
    pdfAvailable(paper).then(available => {
      if (!frame.isConnected || !frame.dataset.src) return;
      if (available) {
        frame.src = frame.dataset.src;
        frame.removeAttribute("data-src");
      } else frame.replaceWith(missingPdf(paper));
    });
  }
}


let teardown = null;
let renderToken = 0;

function setActiveTab(name) {
  closeNavMenus();
  // A hover menu stays open under the pointer after a click on one of its entries; hide it until
  // the pointer leaves.
  for (const item of document.querySelectorAll("#tabs .nav-item:hover")) {
    item.classList.add("nav-rest");
    item.addEventListener("mouseleave", () => item.classList.remove("nav-rest"), { once: true });
  }
  for (const link of document.querySelectorAll("#tabs [data-route]")) link.classList.toggle("active", link.dataset.route === name);
  for (const item of document.querySelectorAll("#tabs .nav-item")) item.classList.toggle("active", Boolean(item.querySelector(`[data-route="${name}"]`)));
}

/** The titles of the formalization items in a state ("certified": with comparator targets;
 * "stated": stated only), joined for a sentence; "—" when there are none. */
function stateTitles(state) {
  const list = formalizationItems.filter(item => state === "certified" ? (item.certified ?? []).length : item.status === state);
  return list.length ? list.map(item => item.title).join(tr("；", "; ")) : tr("目前没有", "none at present");
}

function viewHome() {
  const statusCounts = new Map();
  for (const concept of concepts) {
    const status = statusOf(concept);
    statusCounts.set(status, (statusCounts.get(status) ?? 0) + 1);
  }
  const statementCount = concepts.filter((concept) => STATEMENT_KINDS.has(concept.kind)).length;
  const certifiedTotal = formalization.source?.certifiedTargets ?? 0;
  const statedTotal = formalization.source?.statedStatements ?? 0;
  const hero = renderMarkdown(
    [
      tr("设 \\(\\mathfrak g=\\mathfrak{gl}(m|n)\\)，\\(\\beta=\\delta_s-\\epsilon_t\\) 是奇正根，权 \\(\\lambda=(a_m,\\dots,a_1\\mid b_1,\\dots,b_n)\\) 是 \\(\\beta\\)-atypical 的：\\((\\lambda+\\rho,\\beta)=0\\)，即 \\(a_s+b_t+s-t=0\\)。",
        "Let \\(\\mathfrak g=\\mathfrak{gl}(m|n)\\), let \\(\\beta=\\delta_s-\\epsilon_t\\) be an odd positive root, and let the weight \\(\\lambda=(a_m,\\dots,a_1\\mid b_1,\\dots,b_n)\\) be \\(\\beta\\)-atypical: \\((\\lambda+\\rho,\\beta)=0\\), that is \\(a_s+b_t+s-t=0\\)."),
      tr("Liu–Luo–Wang 给出闭公式 \\(S_{-\\beta}=\\sum_Jd_JE_J\\)：\\(S_{-\\beta}v_\\lambda^+\\) 是 Verma 模 \\(M(\\lambda)\\) 里权为 \\(\\lambda-\\beta\\) 的奇异向量，在相差标量的意义下唯一，因而 \\(\\mathrm{Hom}_{\\mathfrak g}(M(\\lambda-\\beta),M(\\lambda))=\\mathbb C\\)（Theorem 1）；\\(\\lambda\\) 与 \\(\\lambda-\\beta\\) 都是支配整权时，它下降为 Kac 模里唯一的奇异向量（Theorem 5）。",
        "Liu–Luo–Wang give a closed formula \\(S_{-\\beta}=\\sum_Jd_JE_J\\): \\(S_{-\\beta}v_\\lambda^+\\) is a singular vector of weight \\(\\lambda-\\beta\\) in the Verma module \\(M(\\lambda)\\), unique up to a scalar, hence \\(\\mathrm{Hom}_{\\mathfrak g}(M(\\lambda-\\beta),M(\\lambda))=\\mathbb C\\) (Theorem 1); when \\(\\lambda\\) and \\(\\lambda-\\beta\\) are both dominant integral, it descends to the unique singular vector of the Kac module (Theorem 5)."),
      tr("**本项目的结论**：对 \\(\\mathfrak{gl}(m|n)\\)、\\(\\mathfrak{osp}(\\ell|2n)\\)、\\(D(2,1;\\alpha)\\)、\\(G(3)\\)、\\(F(4)\\)，只有一个奇单根、分次深度不超过 2 的每个 Borel（另加 \\(\\mathfrak{osp}(2|2n)\\) 的“\\(\\delta\\) 在前”），每个奇正根 \\(\\beta\\) 与每个权 \\(\\lambda\\)：超平面 \\(2(\\lambda+\\rho,\\beta)=(\\beta,\\beta)\\) 上奇异向量恰好一维、有显式的张成向量，超平面之外没有。每个 basic 型在标准 Borel 下 Conjecture 8 都已在 Lean 里认证；\\(\\mathfrak{gl}(m|n)\\) 的每个 Borel 也有这个二分（纸面证明；标准的与两块对调的两个已认证，\\(\\mathfrak{sl}(m|n)\\)，\\(m\\ne n\\)，也一样）。对有几个奇单根的 Borel，二分一般不成立：\\(D(2,1;\\alpha)\\) 单根全是奇根的那个 Borel 上，超平面上 \\(\\lambda=0\\) 与 \\(\\lambda=\\beta\\) 处奇异向量恰好二维、其余处一维（对每个 \\(\\lambda\\) 的完整答案已在 Lean 里认证），所以 Conjecture 8 按任意 Borel 来读，结论在这里不成立；同样的“两条支路”在 \\(\\mathfrak{osp}(2m|2n)\\) 里给出一族失败（纸面证明），\\(\\mathfrak{osp}\\)、\\(G(3)\\)、\\(F(4)\\) 算过的全部 Borel 上的失败集合也已求出（计算）。[结论一览](#/book) · [各型的现状](#/classification) · [每个 Borel 子代数](#/borels)",
        "**The conclusions of this project**: for \\(\\mathfrak{gl}(m|n)\\), \\(\\mathfrak{osp}(\\ell|2n)\\), \\(D(2,1;\\alpha)\\), \\(G(3)\\), \\(F(4)\\), every Borel subalgebra with a single odd simple root and a grading of depth at most 2 (and also \\(\\mathfrak{osp}(2|2n)\\) “\\(\\delta\\) first”), every odd positive root \\(\\beta\\) and every weight \\(\\lambda\\): on the hyperplane \\(2(\\lambda+\\rho,\\beta)=(\\beta,\\beta)\\) the singular vectors form exactly a line, with an explicit spanning vector, and off it there are none. Conjecture 8 is certified in Lean for every basic type with its distinguished Borel subalgebra, and every Borel subalgebra of \\(\\mathfrak{gl}(m|n)\\) has the same dichotomy (proved on paper; the distinguished one and the one with the blocks exchanged are certified, and likewise for \\(\\mathfrak{sl}(m|n)\\), \\(m\\ne n\\)). For Borel subalgebras with several odd simple roots the dichotomy fails in general: for the Borel subalgebra of \\(D(2,1;\\alpha)\\) whose simple roots are all odd, the singular vectors on the hyperplane are exactly two-dimensional at \\(\\lambda=0\\) and \\(\\lambda=\\beta\\) and a line elsewhere (the complete answer for every \\(\\lambda\\) is certified in Lean), so read for an arbitrary Borel subalgebra, the conclusion of Conjecture 8 fails there; the same “two branches” give a family of failures in \\(\\mathfrak{osp}(2m|2n)\\) (proved on paper), and the failure sets for every Borel subalgebra of \\(\\mathfrak{osp}\\), \\(G(3)\\), \\(F(4)\\) in the cases computed are known (computed). [The conclusions](#/book) · [The state of each type](#/classification) · [Every Borel subalgebra](#/borels)"),
      ...(formalizationItems.length ? [tr(`本站分三种状态讲。**已证并经 comparator 认证**（${certifiedTotal} 个目标）：${stateTitles("certified")}。**只有 Lean 陈述**${statedTotal ? `（${statedTotal} 个命题）：${stateTitles("stated")}` : "：目前没有"}。**只是算出来的**：其余一切，包括公式在小情形上的验证、勘误的依据、Kac 模的计算核对和 [SageMath 实验](#/experiments)（其中有 Lean 证明之前对 \\(\\mathfrak{osp}\\) 型 Conjecture 8 的计算），都是精确计算，不是证明。[三种状态的清单](#/lean)`,
        `The site keeps three states apart. **Proved and certified by comparator** (${certifiedTotal} targets): ${stateTitles("certified")}. **Stated in Lean only**${statedTotal ? ` (${statedTotal} statements): ${stateTitles("stated")}` : ": none at present"}. **Computed only**: everything else, including the checks of the formula on small cases, the grounds of the errata, the computed checks on Kac modules and the [SageMath experiments](#/experiments) (among them the computations on Conjecture 8 for \\(\\mathfrak{osp}\\) made before the Lean proof); these are exact computations, not proofs. [The three states, item by item](#/lean)`)] : []),
    ].join("\n\n"),
    resolve,
  ).html;

  const grouped = groupByLayer(concepts);
  const countOf = new Map(grouped.map(({ layer, items }) => [layer.id, items.length]));
  const upstream = new Map(layers.map((layer) => [layer.id, new Map()]));
  for (const concept of concepts) {
    for (const dep of concept.deps) {
      const from = byId.get(dep).layer;
      if (from === concept.layer) continue;
      const counts = upstream.get(concept.layer);
      counts.set(from, (counts.get(from) ?? 0) + 1);
    }
  }

  const flowBox = (layerId) => {
    const layer = layerById.get(layerId);
    const ups = [...upstream.get(layerId).entries()]
      .sort((a, b) => a[0].localeCompare(b[0]))
      .map(([from, n]) => `${layerLabel(from)}×${n}`)
      .join(" ");
    return `
      <button class="flow-box" data-scroll="m-${layerId}" style="--c:${layerColor(layerId)}">
        <span class="flow-id">${layerLabel(layerId)}</span>
        <strong>${escapeHTML(layer.title)}</strong>
        <span class="flow-count">${tr(`${countOf.get(layerId) ?? 0} 个概念`, `${countOf.get(layerId) ?? 0} concepts`)}</span>
        ${ups ? `<span class="flow-up">${tr(`引用 ${ups}`, `Uses ${ups}`)}</span>` : `<span class="flow-up">${tr("基础", "Foundation")}</span>`}
      </button>`;
  };
  const flowColumns = [["L0"], ["L1"], ["L2"], ["L3"], ["L4", "L5"], ["L6"]].map(column => column.filter(id => layerById.has(id))).filter(column => column.length);
  const flow = flowColumns
    .map((column) => `<div class="flow-col">${column.map(flowBox).join("")}</div>`)
    .join('<div class="flow-arrow">→</div>');

  const keyRows = targets
    .map((target) => {
      const concept = byId.get(target.id);
      return `
        <a class="key-row" href="#/c/${target.id}" style="--c:${layerColor(concept.layer)}">
          <span class="key-title">${escapeHTML(target.title)}</span>
          <span class="key-badges">${statusBadge(concept)}</span>
          <span class="key-sum">${summaryHTML(concept)}</span>
          <span class="key-meta">${layerLabel(concept.layer)} · ${tr(`前置 ${ancestors(target.id).size}`, `${ancestors(target.id).size} prerequisites`)}</span>
        </a>`;
    })
    .join("");

  const modules = grouped
    .map(
      ({ layer, items }) => `
      <section class="module" id="m-${layer.id}" style="--c:${layerColor(layer.id)}">
        <header class="module-head">
          <span class="layer-id">${layerLabel(layer.id)}</span>
          <div>
            <h2>${escapeHTML(layer.title)} <small>${tr(`${items.length} 个概念`, `${items.length} concepts`)}</small></h2>
            <p>${escapeHTML(layer.summary)}</p>
          </div>
          <a class="module-link" href="#/list?layer=${layer.id}">${tr("卡片视图", "Card view")}</a>
        </header>
        <div class="module-rows">
          ${items
            .map(
              (item) => `
            <a class="row" href="#/c/${item.id}">
              <span class="row-title">${renderMathText(item.title)}</span>
              <span class="row-tags"><span class="tag">${escapeHTML(kinds[item.kind] ?? item.kind)}</span><span class="dot status-${statusOf(item)}" title="${escapeHTML(statuses[statusOf(item)])}"></span></span>
              <span class="row-sum">${summaryHTML(item)}</span>
            </a>`,
            )
            .join("")}
        </div>
      </section>`,
    )
    .join("");

  const legend = Object.entries(statuses)
    .map(
      ([key, label]) =>
        `<a class="legend-entry" href="#/results?status=${key}"><span class="dot status-${key}"></span>${escapeHTML(label)} <small>${statusCounts.get(key) ?? 0}</small></a>`,
    )
    .join("");

  const entry = (href, label, title, text) => `
    <a class="doc-entry" href="${href}">
      <span class="doc-entry-label">${label}</span>
      <strong>${escapeHTML(title)}</strong>
      <div class="doc-entry-text">${inlineMath(text)}</div>
    </a>`;
  const leanEntry = formalizationEntry(entry);
  const leanStats = formalizationItems.length ? `
            <div class="stat-lean"><dt>${certifiedTotal}</dt><dd>${tr("已证并认证的命题", "Certified statements")}</dd></div>
            <div class="stat-stated"><dt>${statedTotal}</dt><dd>${tr("只有陈述的命题", "Stated only")}</dd></div>` : "";
  const entries = `
    <section class="doc-entries${leanEntry ? " five" : ""}">
      ${entry(
        "#/paper-guide",
        tr("论文导读", "The paper"),
        tr("Liu–Luo–Wang 证明了什么", "What Liu–Luo–Wang proved"),
        tr("记号与指标约定、公式 (3)–(7)、Theorem 1 的两半（奇异性与唯一性）怎么证、Kac 模的 Theorem 5、\\(\\mathfrak{osp}\\) 与 Conjecture 8，以及证明默默用到的超 PBW 定理。",
          "Notation and indices, formulas (3)–(7), how the two halves of Theorem 1 (singularity and uniqueness) are proved, Theorem 5 on Kac modules, \\(\\mathfrak{osp}\\) and Conjecture 8, and the super PBW theorem that the proofs use tacitly."),
      )}
      ${entry(
        "#/lean-reading",
        tr("怎么读 Lean 陈述", "Reading Lean"),
        tr("位置记号与论文记号", "Positions and the paper's indices"),
        tr("Lean 用位置 \\(0,\\dots,m+n-1\\) 代替 \\(\\bar m<\\dots<\\bar1<1<\\dots<n\\)：\\(\\beta=\\delta_s-\\epsilon_t\\) 是一对位置 \\((p,q)\\)，\\(s=m-p\\)，\\(t=q-m+1\\)。主命题逐项读成数学，以及哪些文件需要人来读。",
          "Lean uses positions \\(0,\\dots,m+n-1\\) instead of \\(\\bar m<\\dots<\\bar1<1<\\dots<n\\): \\(\\beta=\\delta_s-\\epsilon_t\\) is a pair of positions \\((p,q)\\), \\(s=m-p\\), \\(t=q-m+1\\). The main statements read term by term as mathematics, and which files a human has to read."),
      )}
      ${entry(
        "#/errata",
        tr("勘误", "Errata"),
        tr("arXiv 版的细节", "Details of the arXiv version"),
        tr("Corollary 3 的“唯一”只在模去一个左理想时成立；\\(\\mathfrak{osp}\\) 根向量表里 \\(e_{\\delta_i-\\delta_j}\\) 的符号；Example 10 的两个单项式；以及记号与措辞。每条写依据。",
          "The “unique” of Corollary 3 holds only modulo a left ideal; the sign of \\(e_{\\delta_i-\\delta_j}\\) in the root vectors of \\(\\mathfrak{osp}\\); two monomials of Example 10; and points of notation and wording. Each with its grounds."),
      )}
      ${entry(
        "#/experiments",
        tr("计算", "Computation"),
        tr("算出来的，不是证明", "Computed, not proved"),
        tr(`公式 (7) 在 \\(m+n\\le7\\) 的全部 126 种情形上核对；SageMath 实验把 Conjecture 8 的 \\(\\delta_s+\\epsilon_t\\) 推到 50 个代数、401 个 (代数, 根)：对每个 \\(\\lambda\\)，奇异向量一维当且仅当 \\(\\lambda\\) 在超平面上；${sageCases.length} 个案例的逐项数据；一个关于 \\(f_\\beta\\) 系数的猜测。`,
          `Formula (7) checked in all 126 cases with \\(m+n\\le7\\); SageMath experiments push Conjecture 8 for \\(\\delta_s+\\epsilon_t\\) to 50 algebras and 401 pairs (algebra, root): for every \\(\\lambda\\), the singular vectors form one dimension exactly when \\(\\lambda\\) is on the hyperplane; the data of ${sageCases.length} cases term by term; a conjecture on the coefficient of \\(f_\\beta\\).`),
      )}
      ${leanEntry}
    </section>`;

  app.innerHTML = `
    <div class="page home-grid">
      <aside class="module-nav">
        <nav>
          <button data-scroll="top">${tr("定理与三种状态", "The theorem and the three states")}</button>
          <button data-scroll="flow">${tr("模块脉络", "How the modules connect")}</button>
          ${grouped
            .map(
              ({ layer, items }) =>
                `<button data-scroll="m-${layer.id}" style="--c:${layerColor(layer.id)}"><i></i>${layerLabel(layer.id)} ${escapeHTML(layer.title)} <small>${items.length}</small></button>`,
            )
            .join("")}
        </nav>
        <div class="legend-box">${legend}</div>
      </aside>
      <div class="home-main">
        <section class="hero" id="top">
          <div class="hero-text">
            <p class="hero-kicker">Liu–Luo–Wang, Bull. Inst. Math. Acad. Sinica (N.S.) 14 (2019) · arXiv:1903.04683</p>
            <h1>${escapeHTML(siteName())}</h1>
            <div class="hero-math">${hero}</div>
            <div class="actions">
              <a class="button primary" href="#/paper-guide">${tr("读论文导读", "Read the paper guide")}</a>
              ${loadFormalization ? `<a class="button" href="#/lean">${tr("看 Lean 形式化", "See the Lean formalization")}</a>` : ""}
              <a class="button" href="#/classification">${tr("各型的现状", "The state of each type")}</a>
              <a class="button" href="#/errata">${tr("勘误", "Errata")}</a>
              <a class="button" href="#/graph">${tr("概念依赖图", "Concept dependency graph")}</a>
            </div>
          </div>
          <dl class="stats${leanStats ? " six" : ""}">
            <div><dt>${concepts.length}</dt><dd>${tr("概念", "Concepts")}</dd></div>
            <div><dt>${edgeCount}</dt><dd>${tr("依赖关系", "Dependencies")}</dd></div>
            <div><dt>${statementCount}</dt><dd>${tr("定理、猜想与结果", "Theorems, conjectures, results")}</dd></div>
            <div class="stat-computed"><dt>${computations.length + sageExperiments.length}</dt><dd>${tr("计算核对与实验（不是证明）", "Computed checks and experiments (not proofs)")}</dd></div>
            ${leanStats}
          </dl>
        </section>

        <h2 class="section-title">${tr("从这里读起", "Start here")}</h2>
        ${entries}

        <section class="key-list">${keyRows}</section>

        <section id="flow">
          <h2 class="section-title">${tr("模块脉络", "How the modules connect")}</h2>
          <p class="section-note">${tr("箭头方向即依赖方向；“引用 L1×3”表示本模块有 3 条依赖指向 L1。", "Arrows point along dependencies; “Uses L1×3” means that 3 dependencies of the module point to L1. ")}${tr("点击模块跳转到下方清单。", "Click a module to jump to its list below.")}</p>
          <div class="flow">${flow}</div>
        </section>

        ${modules}
      </div>
    </div>`;
}


function viewOverviewDoc(route, params = new URLSearchParams()) {
  const doc = OVERVIEW_DOCS[route];
  const english = lang === "en" ? englishOverviewPages.get(doc.file) : null;
  const source = english ?? overviewPages.get(doc.file) ?? "";
  const untranslated = lang === "en" && !english && source;
  const rendered = renderMarkdown(source, resolve, { leanBadge });
  const { headings } = rendered;
  const html = route === "classification" ? fillClassification(rendered.html, { leanLink: loadFormalization ? classificationLeanLink : null })
    : route === "thesis-game" ? fillThesisGame(rendered.html) : rendered.html;
  const main = paperById.get(PAPER_ID);
  const extraHeadings = route === "computations" ? [{ id: "all-computations", text: tr("全部计算核对", "All computed checks") }]
    : route === "experiments" ? experimentsHeadings()
    : route === "cases" ? casesHeadings()
    : route === "worked" ? workedHeadings() : [];
  // A guide of the book is the opening page of its chapter.
  const page = pageOfGuide(route);
  const text = `
      <article class="article">
        ${page ? crumbsHTML(page) : `<div class="crumbs"><a href="#/">${tr("总览", "Home")}</a> › ${doc.crumb}</div>`}
        <h1>${page ? pageHeading(page) : escapeHTML(doc.title)}</h1>
        <p class="lead doc-subtitle">${escapeHTML(page ? doc.title : doc.subtitle)}</p>
        ${untranslated ? '<p class="untranslated">This page has not been translated into English yet; the text below is the Chinese original.</p>' : ""}
        <div class="prose">${html || `<p class="muted-text">${tr("正文撰写中。", "This page is being written.")}</p>`}</div>
        ${route === "computations" ? computationsTable(params.get("at")) : ""}
        ${route === "experiments" ? experimentsSection(sageContext, params.get("at")) : ""}
        ${route === "cases" ? casesSection(sageContext) : ""}
        ${route === "worked" ? workedSection(sageContext.inline) : ""}
        ${page ? chapterSectionsHTML(page.chapter) : ""}
        ${page ? pagerHTML(page) : ""}
      </article>`;
  const aside = `
      <aside class="aside${page ? " book-right" : ""}">
        <section class="panel">
          <h4>${page ? tr("本页提纲", "On this page") : tr("本页目录", "On this page")}</h4>
          <ol class="toc">${[...headings, ...extraHeadings].map((h) => `<li><button data-scroll="${h.id}">${escapeHTML(h.text)}</button></li>`).join("")}</ol>
        </section>
        <section class="panel">
          <h4>${tr("相关页面", "Related pages")}</h4>
          <ul class="exp-mini">
            ${doc.other.map(([other, label]) => pageOfGuide(other) ? `<li>${pageLink(pageOfGuide(other))}</li>` : `<li><a href="#/${other}">${escapeHTML(label)}</a></li>`).join("")}
            ${main ? `<li><a href="#/paper/${main.id}">${tr("论文原文", "The paper itself")}</a></li>` : ""}
            ${loadFormalization ? `<li><a href="#/lean">${tr("形式化总览：三种状态", "Formalization overview: the three states")}</a></li>` : ""}
          </ul>
        </section>
        ${route === "lean-reading" && loadFormalization ? `
        <section class="panel">
          <h4>${tr("要人来读的文件", "The files a human reads")}</h4>
          <ul class="exp-mini">
            ${definitionFiles().map(file => `<li><a href="#/lean/src/${encodeURIComponent(file)}">${escapeHTML(file)}</a> <span class="mini-state status-p-definition">${tr("可信定义", "trusted definitions")}</span></li>`).join("")}
            ${challengeFiles().map(([file, { certified, stated }]) => `<li><a href="#/lean/src/${encodeURIComponent(file)}">${escapeHTML(file)}</a>${certified.length ? ` <span class="mini-state status-p-certified">${tr(`${certified.length} 条已证并认证`, `${certified.length} certified`)}</span>` : ""}${stated.length ? ` <span class="mini-state status-p-stated">${tr(`${stated.length} 条只有陈述`, `${stated.length} stated only`)}</span>` : ""}</li>`).join("")}
          </ul>
        </section>` : ""}
        <section class="panel">
          <h4>${tr("核心概念", "Key concepts")}</h4>
          ${page ? sectionLinks(doc.concepts.filter((id) => byId.has(id))) : `<div class="chips">${doc.concepts.filter((id) => byId.has(id)).map((id) => conceptLink(byId.get(id))).join("")}</div>`}
        </section>
      </aside>`;
  app.innerHTML = page ? bookFrame(page, text, aside) : `<div class="page concept-layout">${text}${aside}</div>`;
  if (route === "thesis-game") mountThesisGame(app);
  revealBookToc();
}

/** The introduction of the book (#/book): the results, how far they are verified, the structure. */
function viewBookIntro() {
  const certified = formalization.source?.certifiedTargets ?? 0;
  let source = lang === "en" ? introEnglish : introSource;
  source = certified ? source.replaceAll("{{certified}}", String(certified)) : source.replace(/（共 \{\{certified\}\}[^）]*）|\s*\(\{\{certified\}\}[^)]*\)/g, "");
  const { html, headings } = renderMarkdown(source, resolve, { leanBadge });
  const main = `
      <article class="article">
        ${crumbsHTML(introPage)}
        <h1>${pageHeading(introPage)}</h1>
        <div class="prose">${html}</div>
        ${pagerHTML(introPage)}
      </article>`;
  const aside = `
      <aside class="aside book-right">
        <section class="panel">
          <h4>${tr("本页提纲", "On this page")}</h4>
          <ol class="toc">${headings.map((h) => `<li><button data-scroll="${h.id}">${escapeHTML(h.text)}</button></li>`).join("")}</ol>
        </section>
      </aside>`;
  app.innerHTML = bookFrame(introPage, main, aside);
}

/** The opening page of a chapter without a guide (#/book/<id>): a short introduction and its sections. */
function viewBookChapter(id) {
  const page = pageOfChapter(id);
  if (!page) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("未找到这一章", "Chapter not found")}</h1><p><a href="#/book">${tr("回到正文", "Back to the text")}</a></p></div>`;
    return;
  }
  if (page.chapter.guide) {
    navigate(page.chapter.href, true);
    return;
  }
  const chapter = page.chapter;
  const main = `
      <article class="article">
        ${crumbsHTML(page)}
        <h1>${pageHeading(page)}</h1>
        <div class="prose book-chapter-intro">${renderMarkdown(chapter.intro, resolve, { leanBadge }).html}</div>
        ${chapterSectionsHTML(chapter)}
        ${pagerHTML(page)}
      </article>`;
  const siblings = bookChapters.filter((other) => other.part === chapter.part);
  const aside = `
      <aside class="aside book-right">
        <section class="panel">
          <h4>${escapeHTML([chapter.part.label, chapter.part.title].filter(Boolean).join(" "))}</h4>
          <ul class="book-links">${siblings.map((other) => `<li${other === chapter ? ' class="current"' : ""}>${pageLink(pageOfChapter(other.id))}</li>`).join("")}</ul>
        </section>
      </aside>`;
  app.innerHTML = bookFrame(page, main, aside);
  revealBookToc();
}

/** Concepts as links to their sections in the book, in the order of the book. */
function sectionLinks(ids) {
  const inBook = ids.map((id) => pageOfConcept(id)).filter(Boolean).sort((a, b) => a.index - b.index);
  return `<ul class="book-links">${inBook.map((page) => `<li>${pageLink(page)}</li>`).join("")}</ul>`;
}

/** Keeps the current entry of the table of contents in view inside the left column. */
function revealBookToc() {
  const left = app.querySelector(".book-left");
  const current = left?.querySelector(".current");
  if (left && current) left.scrollTop = Math.max(0, current.offsetTop - left.clientHeight / 3);
}


function viewResults(params) {
  const status = params.get("status") ?? "";
  const items = concepts.filter(
    (concept) => STATEMENT_KINDS.has(concept.kind) && (!status || statusOf(concept) === status),
  );
  const groups = STATUS_ORDER.map((key) => ({
    key,
    items: items.filter((concept) => statusOf(concept) === key).sort((a, b) =>
      layers.findIndex((l) => l.id === a.layer) - layers.findIndex((l) => l.id === b.layer) || a.order - b.order,
    ),
  })).filter((group) => group.items.length);

  const chip = (key, label) =>
    `<a class="chip${status === key ? " active" : ""}" href="#/results${key ? `?status=${key}` : ""}">${escapeHTML(label)}</a>`;

  app.innerHTML = `
    <div class="page">
      <div class="page-head">
        <h1>${tr("结论总表", "Results")}</h1>
        <p class="section-note">${tr("全部定理、引理、猜想、例子与研究结论，按可信状态分组。经典结果放在最后。", "All theorems, lemmas, conjectures, examples and research results, grouped by status. Classical results come last.")}</p>
        <div class="chip-row">${chip("", tr("全部", "All"))}${STATUS_ORDER.map((key) => chip(key, statuses[key])).join("")}</div>
      </div>
      ${groups
        .map(
          (group) => `
        <section class="result-group">
          <h2 class="group-title"><span class="badge status status-${group.key}">${escapeHTML(statuses[group.key])}</span> <small>${group.items.length}</small></h2>
          <table class="result-table">
            <thead><tr><th>${tr("结论", "Result")}</th><th>${tr("层级", "Layer")}</th><th>${tr("类型", "Kind")}</th><th>${tr("内容", "Statement")}</th><th>${tr("出处", "Source")}</th></tr></thead>
            <tbody>
              ${group.items
                .map(
                  (concept) => `
                <tr>
                  <td class="col-title"><a href="#/c/${concept.id}">${escapeHTML(concept.title)}</a><div class="card-en">${escapeHTML(concept.alt)}</div></td>
                  <td><span class="layer-dot" style="--c:${layerColor(concept.layer)}">${layerLabel(concept.layer)}</span></td>
                  <td>${escapeHTML(kinds[concept.kind] ?? concept.kind)}</td>
                  <td>${summaryHTML(concept)}</td>
                  <td class="col-source">${sourceItems(concept).join("<br>")}</td>
                </tr>`,
                )
                .join("")}
            </tbody>
          </table>
        </section>`,
        )
        .join("")}
    </div>`;
}

function viewList(params) {
  const query = params.get("q") ?? "";
  const layer = params.get("layer") ?? "";
  const kind = params.get("kind") ?? "";
  const status = params.get("status") ?? "";
  const catalog = { concepts, layers };
  const availableKinds = kinds;

  const results = search(query, catalog.concepts).filter(
    (concept) =>
      (!layer || concept.layer === layer) &&
      (!kind || concept.kind === kind) &&
      (!status || statusOf(concept) === status),
  );

  const option = (value, label, current) =>
    `<option value="${value}"${value === current ? " selected" : ""}>${escapeHTML(label)}</option>`;
  // Lean items match in either language.
  const bilingual = item => ({ ...item, title: `${item.title_zh ?? ""} ${item.title_en ?? item.title}`, summary: `${item.summary_zh ?? ""} ${item.summary_en ?? item.summary ?? ""}` });
  const leanResults = query ? formalizationItems.filter(item => matchesQuery(bilingual(item), query)) : [];

  app.innerHTML = `
    <div class="page">
      <div class="filters">
        <div class="chip-row">
          <button class="chip${layer ? "" : " active"}" data-filter="layer" data-value="">${tr("全部层级", "All layers")}</button>
          ${catalog.layers
            .map(
              (item) =>
                `<button class="chip${layer === item.id ? " active" : ""}" style="--c:${layerColor(item.id)}" data-filter="layer" data-value="${item.id}">${layerLabel(item.id)} ${renderMathText(item.title)}</button>`,
            )
            .join("")}
        </div>
        <div class="filter-row">
          <select data-filter="kind">${option("", tr("全部类型", "All kinds"), kind)}${Object.entries(availableKinds)
            .map(([key, label]) => option(key, label, kind))
            .join("")}</select>
          <select data-filter="status">${option("", tr("全部状态", "All statuses"), status)}${Object.entries(statuses)
            .map(([key, label]) => option(key, label, status))
            .join("")}</select>
          <span class="result-count">${tr(`${results.length} / ${catalog.concepts.length} 个概念`, `${results.length} / ${catalog.concepts.length} concepts`)}${leanResults.length ? tr(`，${leanResults.length} 个 Lean 条目`, `, ${leanResults.length} Lean items`) : ""}${query ? tr(`，关键词“${escapeHTML(query)}”`, `, search “${escapeHTML(query)}”`) : ""}</span>
        </div>
      </div>
      ${
        results.length
          ? groupByLayer(results)
              .map(
                ({ layer: group, items }) => `
            <section class="list-group">
              <h2 class="group-title" style="--c:${layerColor(group.id)}">${layerLabel(group.id)} · ${escapeHTML(group.title)} <small>${items.length}</small></h2>
              <div class="grid cards">${items.map(conceptCard).join("")}</div>
            </section>`,
              )
              .join("")
          : `<p class="empty">${tr("没有匹配的概念。", "No matching concepts.")}</p>`
      }
      ${leanResults.length ? `
        <section class="list-group">
          <h2 class="group-title" style="--c:#2563eb">${tr("Lean 形式化条目", "Lean formalization items")} <small>${leanResults.length}</small></h2>
          <div class="grid cards">${leanResults.map(leanCard).join("")}</div>
        </section>` : ""}
    </div>`;

  const update = (key, value) => {
    const next = new URLSearchParams(params);
    if (value) next.set(key, value);
    else next.delete(key);
    navigate(`#/list${next.toString() ? `?${next}` : ""}`, true);
  };
  app.querySelectorAll("[data-filter]").forEach((element) => {
    const key = element.dataset.filter;
    if (element.tagName === "BUTTON") {
      element.addEventListener("click", () => update(key, element.dataset.value));
    } else {
      element.addEventListener("change", () => update(key, element.value));
    }
  });
}

function paperPane(concept, paper, page, sourceId) {
  const refs = sourceRefs(concept).filter((ref) => ref.paper?.file);
  return `
      <section class="paper-pane">
        <div class="paper-pane-head">
          <div class="paper-pane-title" data-pane-title><strong>${paperCite(paper)}</strong> <span>${escapeHTML(paper.title)}</span></div>
          <div class="paper-pane-actions">
            <a data-pane-full href="${paperRoute(paper, page, sourceId)}">${tr("全屏阅读", "Full screen")}</a>
            <a data-pane-open href="${paperFileUrl(paper, page)}" target="_blank" rel="noopener">${tr("新窗口", "New window")}</a>
            <a data-paper-download href="${paperDownloadUrl(paper)}" download>${tr(`下载 ${paperFormat(paper)}`, `Download ${paperFormat(paper)}`)}</a>
            <a href="#/c/${concept.id}">${tr("关闭原文", "Close the source")}</a>
          </div>
        </div>
        <div class="paper-pane-refs">${refs
          .map((ref) => refChip(ref.paper, ref, ref.text, ref.paper.id === paper.id && ref.page === page && (ref.sourceId || "") === (sourceId || "")))
          .join("")}</div>
        ${readerContent(paper, page, sourceId)}
      </section>`;
}

function viewConcept(id, params = new URLSearchParams()) {
  const concept = byId.get(id);
  if (!concept) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("未找到概念", "Concept not found")}</h1><p>${tr(`没有 id 为 <code>${escapeHTML(id)}</code> 的概念。`, `There is no concept with id <code>${escapeHTML(id)}</code>. `)}<a href="#/list">${tr("回到目录", "Back to the concepts")}</a></p></div>`;
    return;
  }
  const { html, headings } = rendered(concept);
  const page = pageOfConcept(id);
  const closure = sortIds(ancestors(id));
  const downstream = descendants(id);

  const closureHTML = closure.length
    ? groupByLayer(closure)
        .map(
          ({ layer, items }) => `
          <div class="closure-group">
            <div class="closure-layer" style="--c:${layerColor(layer.id)}">${layerLabel(layer.id)} ${escapeHTML(layer.title)}</div>
            <div class="chips">${items.map((item) => conceptLink(item)).join("")}</div>
          </div>`,
        )
        .join("")
    : `<p class="muted-text">${tr("无前置依赖。", "No prerequisites.")}</p>`;

  const requested = paperById.get(params.get("paper") ?? "");
  const openPaper = requested?.file ? requested : null;
  const openPage = Number(params.get("p")) || null;

  const main = `
      <article class="article">
        ${page ? crumbsHTML(page) : `<div class="crumbs"><a href="#/">${tr("总览", "Home")}</a></div>`}
        <header class="concept-head" style="--c:${layerColor(concept.layer)}">
          <h1>${page ? pageHeading(page) : escapeHTML(concept.title)}</h1>
          <div class="concept-en">${escapeHTML(concept.alt)} <code>${concept.id}</code></div>
          <div class="badges">${layerBadge(concept.layer)}${kindBadge(concept.kind)}${statusBadge(concept)}<a class="badge link-badge" href="#/graph?focus=${id}">${tr("依赖图 →", "Dependency graph →")}</a></div>
          <p class="lead">${summaryHTML(concept)}</p>
          ${concept.translated ? "" : '<p class="untranslated">This page has not been translated into English yet; the text below is the Chinese original.</p>'}
        </header>
        <div class="prose">${html || `<p class="muted-text">${tr("正文撰写中。", "This page is being written.")}</p>`}</div>
        ${conceptLeanSlot(id)}
        ${page ? pagerHTML(page) : ""}
      </article>`;
  const aside = openPaper ? paperPane(concept, openPaper, openPage, params.get("source")) : `<aside class="aside book-right">
        ${
          headings.length
            ? `<section class="panel">
          <h4>${tr("本页提纲", "On this page")}</h4>
          <ol class="toc">${headings.map((h) => `<li><button data-scroll="${h.id}">${escapeHTML(h.text)}</button></li>`).join("")}</ol>
        </section>`
            : ""
        }
        ${formalizationPanel(id)}
        <section class="panel">
          <h4>${tr("用到的节", "Uses")} <small>${concept.deps.length}</small></h4>
          ${concept.deps.length ? sectionLinks(concept.deps) : `<p class="muted-text">${tr("无", "None")}</p>`}
        </section>
        <section class="panel">
          <h4>${tr("被用到的节", "Used by")} <small>${concept.dependents.length}</small></h4>
          ${concept.dependents.length ? sectionLinks(concept.dependents) : `<p class="muted-text">${tr("无", "None")}</p>`}
          ${downstream.size > concept.dependents.length ? `<p class="muted-text">${tr(`间接影响 ${downstream.size} 个概念。`, `Indirectly affects ${downstream.size} concepts.`)}</p>` : ""}
        </section>
        ${computationsPanel(id)}
        ${sagePanel(id, sageContext)}
        <section class="panel">
          <h4>${tr("出处", "Sources")} <small>${tr("点击在右侧打开原文", "Click to open the source on the right")}</small></h4>
          <ul class="sources">${sourceItems(concept).map((item) => `<li>${item}</li>`).join("")}</ul>
        </section>
        <section class="panel">
          <details>
            <summary><h4>${tr("完整前置依赖", "All prerequisites")} <small>${closure.length}</small></h4></summary>
            <p class="muted-text">${tr("传递闭包，按层级与拓扑序排列。", "The transitive closure, ordered by layer and topologically.")}</p>
            ${closureHTML}
          </details>
        </section>
      </aside>`;
  app.innerHTML = page
    ? bookFrame(page, main, aside, { withPaper: Boolean(openPaper) })
    : `<div class="page concept-layout${openPaper ? " with-paper" : ""}">${main}${aside}</div>`;
  fillConceptLean(id, app, app.querySelector(".aside .toc"));
  revealBookToc();
}

function inlineMath(text) {
  return renderMarkdown(text ?? "", resolve).html.replace(/^<p>|<\/p>\n?$/g, "");
}

/** What the pages of the SageMath experiments (src/sage-views.js) need from this module. */
const sageContext = {
  inline: text => renderMarkdown(text ?? "", resolve, { leanBadge }).html.replace(/^<p>|<\/p>\n?$/g, ""),
  block: text => renderMarkdown(text ?? "", resolve, { leanBadge }).html,
  conceptLink: id => (byId.has(id) ? conceptLink(byId.get(id)) : ""),
  itemLink: id => {
    const item = loadFormalization ? formalizationItems.find(entry => entry.id === id) : null;
    return item ? `<a href="#/lean/item/${item.id}">${renderMathText(item.title)}</a> ${leanStateBadge(item)}` : "";
  },
  computationLink: id => (computationById.has(id) ? `<a href="#/computations?at=${id}">${renderMathText(computationById.get(id).title)}</a>` : ""),
};

// What the main page shows about the formalization module, embedded by the build when the module
// is part of the site (see vite.config.js): the index "concept id → formalization items" and the
// inventory of the formalized paper's numbered items.
const formalization = (() => {
  try { return JSON.parse(document.querySelector("#site-formalization")?.textContent ?? "{}"); }
  catch { return {}; }
})();
/** Turns every `<key>` with a sibling `<key>_en` into a getter that follows the language. */
function localizeEmbedded(value) {
  if (Array.isArray(value)) { value.forEach(localizeEmbedded); return value; }
  if (!value || typeof value !== "object") return value;
  for (const key of Object.keys(value)) {
    if (key.endsWith("_en")) continue;
    const english = value[`${key}_en`];
    if (typeof value[key] === "string" && english) {
      const chinese = value[key];
      Object.defineProperty(value, `${key}_zh`, { value: chinese, enumerable: false });
      Object.defineProperty(value, key, { get: () => (lang === "en" ? english : chinese), enumerable: true, configurable: true });
    } else localizeEmbedded(value[key]);
  }
  return value;
}
localizeEmbedded(formalization);
const formalizationConcepts = formalization.concepts ?? {};
const formalizationPaper = formalization.paper ?? null;
const formalizationItems = formalization.items ?? [];
// Concepts whose page has the section "Lean 里怎么表达" (content/lean-concepts.yaml).
const formalizationConceptLean = new Set(formalization.conceptLean ?? []);

/** The state of every declaration of the registry, by name without the namespace. */
const leanDeclarations = new Map();
for (const item of formalizationItems) for (const entry of item.lean ?? []) {
  const state = item.kind === "definition" ? (item.status === "stated" ? "draft" : "definition")
    : (item.certified ?? []).includes(entry.name) ? "certified"
    : item.status === "stated" ? "stated"
    : item.status === "proved" ? "proved" : "not-formalized";
  leanDeclarations.set(entry.name.replace(/^OddSingularVector\./, ""), { state, item, file: entry.file });
}
const DECLARATION_STATE = {
  get certified() { return tr("已证并经 comparator 认证", "proved, certified by comparator"); },
  get stated() { return tr("只有陈述（未证）", "stated only, not proved"); },
  get proved() { return tr("已证明（不是单独的认证目标）", "proved (not a comparator target of its own)"); },
  get definition() { return tr("可信定义", "trusted definition"); },
  get draft() { return tr("定义草稿，待审", "draft definition, not yet reviewed"); },
  get "not-formalized"() { return tr("未形式化", "not formalized"); },
};

/** A link to a registry item from a chip of the classification page (src/classification.js). */
function classificationLeanLink(id, label) {
  const item = formalizationItems.find(entry => entry.id === id);
  return item ? `<a class="cls-lean" href="#/lean/item/${item.id}" title="${escapeHTML(plainTitle(item.title))}">${escapeHTML(label)}</a>` : "";
}

/** The mark {{lean:<name>}} of the prose: the current state of that declaration, linked to its item. */
function leanBadge(name) {
  const known = leanDeclarations.get(name);
  if (known?.state === "stated" && known.item.kind === "conjecture") {
    const label = escapeHTML(tr("猜想，只有陈述", "conjecture, stated only"));
    return loadFormalization ? `<a class="mini-state status-p-stated" href="#/lean/item/${known.item.id}" title="${escapeHTML(plainTitle(known.item.title))}">${label}</a>` : `<span class="mini-state status-p-stated">${label}</span>`;
  }
  if (!known) return loadFormalization ? `<span class="mini-state status-p-not-formalized">${escapeHTML(tr("不在清单里", "not in the registry"))}</span>` : "";
  const label = escapeHTML(DECLARATION_STATE[known.state]);
  return loadFormalization
    ? `<a class="mini-state status-p-${known.state}" href="#/lean/item/${known.item.id}" title="${escapeHTML(plainTitle(known.item.title))}">${label}</a>`
    : `<span class="mini-state status-p-${known.state}">${label}</span>`;
}

/** The files of the trusted definitions (OddSingularVector/Defs/), from the registry. */
function definitionFiles() {
  return [...new Set([...leanDeclarations.values()].filter(({ state, file }) => state === "definition" && /\/Defs\//.test(file ?? "")).map(({ file }) => file))].sort();
}

/** The Challenge files with the number of statements in each state (the page "怎么读 Lean 陈述"). */
function challengeFiles() {
  const files = new Map();
  for (const [name, { state, file }] of leanDeclarations) {
    if (!/^Challenge\//.test(file ?? "") || !["certified", "stated"].includes(state)) continue;
    if (!files.has(file)) files.set(file, { certified: [], stated: [] });
    files.get(file)[state].push(name);
  }
  return [...files.entries()].sort(([a], [b]) => a.localeCompare(b));
}

/** Placeholder for the section "Lean 里怎么表达" of a concept, filled by fillConceptLean. */
function conceptLeanSlot(id) {
  return loadFormalization && formalizationConceptLean.has(id) ? '<div data-concept-lean></div>' : "";
}

/** Fills the placeholder in `root` with the section, from the formalization module (loaded on demand). */
function fillConceptLean(id, root, toc = null) {
  const slot = root?.querySelector("[data-concept-lean]");
  if (!slot) return;
  loadFormalization()
    .then(module => module.conceptLeanHTML(id, { resolve }))
    .then(html => {
      if (!slot.isConnected) return;
      if (!html) { slot.remove(); return; }
      slot.outerHTML = html;
      toc?.insertAdjacentHTML("beforeend", `<li><button data-scroll="lean-section">${tr("Lean 里怎么表达", "In Lean")}</button></li>`);
    })
    .catch(() => slot.remove());
}

/** Home page entry of the formalization module (empty when the module is not part of the site). */
function formalizationEntry(entry) {
  if (!loadFormalization || !formalizationItems.length) return "";
  return entry(
    "#/lean",
    tr("形式化", "Lean"),
    tr("Theorem 1 与 Proposition 9 的 Lean 形式化", "Theorem 1 and Proposition 9 in Lean"),
    tr("Theorem 1、Proposition 9 与 Conjecture 8 的 \\(\\mathfrak{osp}\\) 情形拆成若干条 Lean 命题，每条标明状态：已证并经 comparator 认证，或只有陈述。按论文逐条对照，附条目依赖图和 Lean 源码。",
      "Theorem 1, Proposition 9 and the \\(\\mathfrak{osp}\\) case of Conjecture 8 split into Lean statements, each marked with its state: proved and certified by comparator, or stated only. Item by item against the paper, with the items' dependency graph and the Lean source."),
  );
}

/** How the site states the status of a formalization item outside the formalization pages. */
function leanState(item) {
  if (item.kind === "definition") return item.status === "stated" ? tr("定义草稿，待审", "draft definition, not yet reviewed") : tr("可信定义", "trusted definition");
  if (item.status === "stated" && item.kind === "conjecture") return tr("猜想，只有陈述", "conjecture, stated only");
  if (item.certified === true || item.certified?.length) return tr("已证并经 comparator 认证", "proved, certified by comparator");
  if (item.status === "stated") return tr("只有陈述（未证）", "stated only, not proved");
  if (item.status === "proved") return tr("已证明", "proved");
  return tr("未形式化", "not formalized");
}

/** The class of that state among the `status-p-*` colours (src/styles.css). */
function leanStateClass(item) {
  if (item.kind === "definition") return "definition";
  if (item.certified === true || item.certified?.length) return "certified";
  if (item.status === "stated") return "stated";
  if (item.status === "proved") return "proved";
  return "not-formalized";
}

function leanStateBadge(item) {
  return `<span class="mini-state status-p-${leanStateClass(item)}">${escapeHTML(leanState(item))}</span>`;
}

function formalizationPanel(conceptId) {
  const items = formalizationConcepts[conceptId] ?? [];
  if (!items.length) return "";
  return `
        <section class="panel">
          <h4>${tr("Lean 形式化", "Lean formalization")} <small>${items.length}</small> <a class="how-to-read" href="#/lean-reading">${tr("怎么读？", "How to read this")}</a></h4>
          <ul class="exp-mini">${items.map((item) => `<li><a href="#/lean/item/${item.id}">${renderMathText(item.title)}</a> ${leanStateBadge(item)}</li>`).join("")}</ul>
        </section>`;
}


const PAPER_STATUS = {
  get certified() { return [tr("已认证", "Certified"), tr("对应的 Lean 陈述由 comparator 检查；只覆盖一部分时，范围写在说明里", "The corresponding Lean statement is checked by comparator; when it covers only part of the item, the note gives the scope")]; },
  get proved() { return [tr("已证明", "Proved"), tr("在 Lean 里证明了，没有单独列为 comparator 目标", "Proved in Lean, not listed as a separate comparator target")]; },
  get stated() { return [tr("只有陈述", "Stated only"), tr("陈述已写成 Lean，整条还没有证明（已证并认证的部分见下面的条目）", "The statement is written in Lean and not proved as a whole (the items below show which parts are certified)")]; },
  get definition() { return [tr("定义", "Definition"), tr("定义已写成 Lean（可信部分）", "The definition is written in Lean (trusted part)")]; },
  get "not-formalized"() { return [tr("未形式化", "Not formalized"), tr("没有写成 Lean；已有的只是计算核对", "Not written in Lean; what exists is computation only")]; },
  get informal() { return [tr("说明文字", "Commentary"), tr("说明性的段落或证明中的一步，不单独形式化", "An expository passage or a step of a proof, not formalized on its own")]; },
};

/**
 * The paper's numbered items next to the reader: status, page, formalization items with their
 * state, and the computations about them. Entries are `#lean-entry-<index>` (index in the
 * inventory), sections `#lean-sec-<id>`; the reader's parameters `at` and `sec` scroll to them.
 */
function formalizationReaderPanel(paper) {
  const inventory = formalizationPaper;
  if (inventory?.id !== paper.id) return "";
  const counts = {};
  for (const entry of inventory.items) counts[entry.status] = (counts[entry.status] ?? 0) + 1;
  const badge = status => `<span class="badge status status-p-${status}" title="${escapeHTML(PAPER_STATUS[status]?.[1] ?? "")}">${escapeHTML(PAPER_STATUS[status]?.[0] ?? status)}</span>`;
  const row = (entry, index) => {
    const computed = computationsByPaperLabel.get(entry.label_zh ?? entry.label) ?? [];
    return `
          <li id="lean-entry-${index}" data-status="${entry.status}">
            <div class="lean-row-head">
              ${entry.page && paper.file ? refChip(paper, { page: entry.page }, entry.label) : `<span class="ref-chip static">${escapeHTML(entry.label)}</span>`}
              ${badge(entry.status)}
            </div>
            <div class="lean-row-title">${renderMathText(entry.title)}</div>
            ${entry.note ? `<div class="lean-row-note">${renderMathText(entry.note).replace(/`([^`\n]+)`/g, "<code>$1</code>").replace(/\[([^\]\n]+)\]\(#\/item\/([a-z0-9-]+)\)/g, '<a href="#/lean/item/$2">$1</a>')}</div>` : ""}
            ${entry.items.length ? `<div class="lean-row-items">${entry.items.map(item => `<span><a href="#/lean/item/${item.id}">${renderMathText(item.title)}</a>${leanStateBadge(item)}</span>`).join("")}</div>` : ""}
            ${computed.length ? `<div class="lean-row-items">${computed.map(entry => `<span><a href="#/computations?at=${entry.id}">${renderMathText(entry.title)}</a><span class="mini-state status-p-computed">${tr("算出来的", "computed")}</span></span>`).join("")}</div>` : ""}
          </li>`;
  };
  const filter = (status, label) => `<button type="button" class="chip${status ? "" : " active"}" data-lean-filter="${status}">${escapeHTML(label)}</button>`;
  return `
      <p class="muted-text lean-summary">${tr(`论文的 ${inventory.items.length} 个编号条目逐条对应 Lean：点编号在左边翻到那一页，点条目看 Lean 陈述和证明要点。每个条目后面标出它的状态：已证并认证、只有陈述、可信定义或未形式化；“算出来的”是计算核对，不是证明。`, `The paper's ${inventory.items.length} numbered items, each matched with Lean: click a number to turn to its page on the left, click an item to see the Lean statement and the outline of the proof. Each item carries its state: certified, stated only, trusted definition or not formalized; “computed” marks a computation, not a proof. `)}<a href="#/lean">${tr("形式化总览 →", "Formalization overview →")}</a> <a class="how-to-read" href="#/lean-reading">${tr("怎么读？", "How to read this")}</a></p>
      <div class="chips lean-filter" role="group" aria-label="${tr("按状态筛选", "Filter by status")}">${filter("", tr(`全部 ${inventory.items.length}`, `All ${inventory.items.length}`))}${Object.keys(PAPER_STATUS).filter(status => counts[status]).map(status => filter(status, `${PAPER_STATUS[status][0]} ${counts[status]}`)).join("")}</div>
      ${inventory.sections.map(section => {
        const list = inventory.items.map((entry, index) => ({ entry, index })).filter(({ entry }) => entry.section === section.id);
        return list.length ? `<section class="lean-sec" id="lean-sec-${section.id}"><h5 class="lean-section">${escapeHTML(section.title)}</h5><ul class="cite-list lean-list">${list.map(({ entry, index }) => row(entry, index)).join("")}</ul></section>` : "";
      }).join("")}`;
}


/** A formalization item as a search result. */
function leanCard(item) {
  const state = leanState(item);
  const summary = renderMathText((item.summary ?? "").replace(/\[([^\]]+)\]\(#\/item\/[a-z0-9-]+\)/g, "$1")).replace(/`([^`\n]+)`/g, "<code>$1</code>");
  return `
    <a class="card concept-card" href="#/lean/item/${item.id}" style="--c:#2563eb">
      <div class="card-head"><strong>${renderMathText(item.title)}</strong></div>
      <div class="card-en">${renderMathText(item.paper ?? "")}</div>
      <p>${summary}</p>
      <div class="badges"><span class="badge kind">Lean</span><span class="badge muted">${state}</span></div>
    </a>`;
}

/** The panel "计算核对" of a concept page: the computations about the concept (not proofs). */
function computationsPanel(conceptId) {
  const list = computationsByConcept.get(conceptId) ?? [];
  if (!list.length) return "";
  return `
        <section class="panel">
          <h4>${tr("计算核对（不是证明）", "Computed checks (not proofs)")} <small>${list.length}</small></h4>
          <ul class="exp-mini">${list.map((entry) => `<li><a href="#/computations?at=${entry.id}">${renderMathText(entry.title)}</a></li>`).join("")}</ul>
        </section>`;
}

/** All computations on #/computations, one card each (`#comp-<id>`); `highlight` is marked. */
function computationsTable(highlight) {
  const field = (label, html) => `<dt>${label}</dt><dd>${html}</dd>`;
  return `
    <section class="comp-list" id="all-computations">
      <h2 class="group-title"><span class="badge status status-computed">${tr("算出来的", "Computed")}</span> ${tr("全部计算核对", "All computed checks")} <small>${computations.length}</small></h2>
      <p class="section-note">${tr("每一项都是精确计算（有理数或多项式运算），不是 Lean 证明。“规模”写明算到哪里为止；没有算到的情形不能据此下结论。", "Every entry is an exact computation (with rational numbers or polynomials), not a Lean proof. “Scale” says how far it goes; nothing follows for the cases it does not cover.")}</p>
      ${computations.map((entry) => `
        <article class="comp-card${entry.id === highlight ? " comp-hit" : ""}" id="comp-${entry.id}">
          <header>
            <h3>${renderMathText(entry.title)}</h3>
            ${entry.concepts.length ? `<div class="chips">${sortIds(entry.concepts).map((concept) => conceptLink(concept)).join("")}</div>` : ""}
          </header>
          <dl>
            ${field(tr("核对什么", "What it checks"), inlineMath(entry.claim))}
            ${field(tr("规模", "Scale"), inlineMath(entry.scale))}
            ${field(tr("结果", "Result"), inlineMath(entry.result))}
            ${entry.note ? field(tr("说明", "Note"), inlineMath(entry.note)) : ""}
            ${field(tr("脚本", "Script"), `<code>${escapeHTML(entry.script)}</code> <span class="muted-text">${escapeHTML(LOCATIONS[entry.location] ?? "")}</span>`)}
            ${computationFollowUps(entry.id, sageContext) ? field(tr("后续", "Continued in"), computationFollowUps(entry.id, sageContext)) : ""}
          </dl>
        </article>`).join("")}
    </section>`;
}

// The site's own paper (`own: true`): the name of its external link (the folder in the repository).
const externalLabel = (paper) => (paper.own ? tr("源文件", "Source") : paper.url.includes("arxiv.org") ? "arXiv" : "DOI");

function viewPapers(params) {
  const catalog = papers;
  const own = catalog.filter((paper) => paper.own);
  const withFile = catalog.filter((paper) => paper.file && !paper.own);
  const withoutFile = catalog.filter((paper) => !paper.file);
  const row = (paper) => {
    const cited = citations.get(paper.id).length;
    const external = paper.url ? `<a href="${escapeHTML(paper.url)}" target="_blank" rel="noopener">${externalLabel(paper)} ↗</a>` : "";
    return `
      <tr>
        <td class="col-title"><a href="#/paper/${paper.id}">${paperCite(paper)}</a>${paper.role === "main" ? ` <span class="badge kind">${tr("主论文", "Main paper")}</span>` : ""}${paper.license ? ` <span class="badge kind">${escapeHTML(paper.license)}</span>` : ""}${formalizationPaper?.id === paper.id ? ` <a class="badge status status-p-certified" href="#/paper/${paper.id}?side=lean" title="${escapeHTML(tr("这篇论文的 Lean 形式化：阅读时在右栏逐条对照", "The Lean formalization of this paper, item by item beside the reader"))}">◆ Lean</a>` : ""}</td>
        <td><div class="paper-title">${escapeHTML(paper.title)}</div><div class="card-en">${escapeHTML(paper.authorsText)} · ${escapeHTML(paper.venueText ?? paper.venue)}</div></td>
        <td class="col-num">${paper.pages ? tr(`${paper.pages} 页`, `${paper.pages} pp.`) : "—"}</td>
        <td class="col-num">${cited ? `<a href="#/paper/${paper.id}">${tr(`${cited} 个概念`, `${cited} concepts`)}</a>` : "—"}</td>
        <td class="col-actions">${paper.file ? `<a href="#/paper/${paper.id}">${tr("阅读", "Read")}</a><a href="${paperFileUrl(paper)}" target="_blank" rel="noopener">${paperFormat(paper)}</a>` : ""}${external}</td>
      </tr>`;
  };
  const table = (items) => `
    <table class="result-table paper-table">
      <thead><tr><th>${tr("文献", "Reference")}</th><th>${tr("题目", "Title")}</th><th>${tr("页数", "Pages")}</th><th>${tr("被引用", "Cited by")}</th><th></th></tr></thead>
      <tbody>${items.map(row).join("")}</tbody>
    </table>`;
  app.innerHTML = `
    <div class="page">
      <div class="page-head">
        <h1>${tr("文献", "Papers")}</h1>
        <p class="section-note">${tr("本站引用的论文与专著。", "The papers and books cited on this site. ")}${tr("有原文的可在页内阅读；已登记页码的出处可在概念旁打开原文对照。未登记位置的引用不会推测页码。", "Those with a file can be read on the site; a source with a recorded page can be opened next to the concept. Pages are not guessed for citations without a recorded location.")}</p>
      </div>
      ${own.length ? `<section class="result-group">
        <h2 class="group-title">${tr("本站的论文", "This site's paper")} <small>${own.length}</small></h2>
        ${table(own)}
      </section>` : ""}
      <section class="result-group">
        <h2 class="group-title">${tr("原文可读", "Readable on the site")} <small>${withFile.length}</small></h2>
        ${table(withFile)}
      </section>
      <section class="result-group">
        <h2 class="group-title">${tr("仅书目信息", "Bibliographic entry only")} <small>${withoutFile.length}</small></h2>
        ${table(withoutFile)}
      </section>
    </div>`;
}

function viewPaper(id, params) {
  const paper = paperById.get(id);
  if (!paper) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("未找到文献", "Paper not found")}</h1><p>${tr(`没有 id 为 <code>${escapeHTML(id)}</code> 的文献。`, `There is no paper with id <code>${escapeHTML(id)}</code>. `)}<a href="#/papers">${tr("回到文献列表", "Back to the papers")}</a></p></div>`;
    return;
  }
  const page = Number(params.get("p")) || null;
  const cited = citations.get(paper.id);
  const external = paper.url ? `<a class="button-link" href="${escapeHTML(paper.url)}" target="_blank" rel="noopener">${externalLabel(paper)} ↗</a>` : "";
  const lean = formalizationReaderPanel(paper);
  const side = params.get("side") ?? (params.has("at") || params.has("sec") ? "lean" : null);
  const aside = `
    <aside class="reader-side" data-paper="${paper.id}">
      <div class="crumbs"><a href="#/papers">${tr("文献", "Papers")}</a> › ${paperCite(paper)}</div>
      <h1 class="reader-title">${escapeHTML(paper.title)}</h1>
      <p class="muted-text">${escapeHTML(paper.authorsText)} · ${escapeHTML(paper.venueText ?? paper.venue)}</p>
      ${paper.license ? `<p class="muted-text">${tr("许可：", "Licence: ")}${paper.license_url ? `<a href="${escapeHTML(paper.license_url)}" target="_blank" rel="noopener">${escapeHTML(paper.license)}</a>` : escapeHTML(paper.license)}</p>` : ""}
      <div class="reader-actions">
        ${paper.file ? `<a class="button-link" data-pane-open href="${paperFileUrl(paper, page)}" target="_blank" rel="noopener">${tr(`新窗口打开 ${paperFormat(paper)}`, `Open ${paperFormat(paper)} in a new window`)}</a>` : ""}
        ${paper.file ? `<a class="button-link" href="${paperDownloadUrl(paper)}" download>${tr(`下载 ${paperFormat(paper)}`, `Download ${paperFormat(paper)}`)}</a>` : ""}
        ${external}
      </div>
      ${paper.file && isPdf(paper) ? '<section class="on-page" data-on-page aria-live="polite"></section>' : ""}
      ${lean ? `<div class="reader-tabs" role="tablist">
        <button type="button" role="tab" data-reader-tab="concepts" aria-selected="${side !== "lean"}">${tr("引用本文的概念", "Concepts citing this paper")} <small>${cited.length}</small></button>
        <button type="button" role="tab" data-reader-tab="lean" aria-selected="${side === "lean"}">${tr("Lean 形式化", "Lean formalization")} <small>${formalizationPaper.items.length}</small></button>
      </div>
      <div data-reader-panel="lean"${side === "lean" ? "" : " hidden"}>${lean}</div>
      <div data-reader-panel="concepts"${side === "lean" ? " hidden" : ""}>` : ""}
      ${lean ? "" : `<h4>${tr("引用本文的概念", "Concepts citing this paper")} <small>${cited.length}</small></h4>`}
      ${
        cited.length
          ? `<ul class="cite-list">${cited
              .map(
                ({ concept, refs }) => `
            <li>
              <a href="#/c/${concept.id}${paper.file ? `?paper=${paper.id}${refs[0].page ? `&p=${refs[0].page}` : ""}${refs[0].sourceId ? `&source=${encodeURIComponent(refs[0].sourceId)}` : ""}` : ""}" style="--c:${layerColor(concept.layer)}" class="cite-concept">${escapeHTML(concept.title)}</a>
              <div class="cite-refs">${refs.map((ref) => (paper.file ? refChip(paper, ref) : `<span class="ref-chip static">${escapeHTML(refLabel(ref.label ?? ref.text))}</span>`)).join("")}</div>
            </li>`,
              )
              .join("")}</ul>`
          : `<p class="muted-text">${tr("暂无概念引用。", "No concept cites it yet.")}</p>`
      }
      ${lean ? "</div>" : ""}
      <div class="reader-concept" data-reader-concept hidden></div>
    </aside>`;
  app.innerHTML = paper.file
    ? `<div class="reader"><section class="reader-main">${readerContent(paper, page, params.get("source"))}</section>${aside}</div>`
    : `<div class="reader no-file"><section class="reader-main reader-empty"><p>${tr("本站没有这份文献的原文文件。", "This site does not have a file of this paper.")}${external ? tr("可通过右侧链接查看出版信息。", " The link on the right leads to its publication details.") : ""}</p></section>${aside}</div>`;
  for (const chip of app.querySelectorAll("[data-pdf-jump]")) chip.classList.toggle("active", params.get("source")
    ? chip.dataset.source === params.get("source") && (!page || Number(chip.dataset.page) === page)
    : !!page && Number(chip.dataset.page) === page);
  readerTrail = [];
  if (byId.has(params.get("c") ?? "")) openReaderConcept(params.get("c"));
  if (lean && side === "lean") {
    const at = params.get("at");
    const hit = at !== null ? app.querySelector(`#lean-entry-${CSS.escape(at)}`)
      : params.get("sec") ? app.querySelector(`#lean-sec-${CSS.escape(params.get("sec"))}`) : null;
    if (hit) {
      if (at !== null) hit.classList.add("lean-hit");
      requestAnimationFrame(() => hit.scrollIntoView({ block: at !== null ? "center" : "start" }));
    }
  }
}

// Concepts opened from the reader's side panel stay in that panel, next to the PDF: the concept's
// summary and text, and its citations of this paper as page chips that turn the PDF on the left.
// The trail of concepts opened one from another gives the "back" button; `c` in the URL keeps the
// last one across reloads.
let readerTrail = [];

function readerConceptHTML(concept, paper, previous) {
  const { html } = rendered(concept);
  const refs = (citations.get(paper.id) ?? []).find(entry => entry.concept.id === concept.id)?.refs ?? [];
  const first = refs[0];
  const full = `#/c/${concept.id}?paper=${paper.id}${first?.page ? `&p=${first.page}` : ""}${first?.sourceId ? `&source=${encodeURIComponent(first.sourceId)}` : ""}`;
  return `
    <div class="reader-concept-bar">
      <button type="button" class="button-link" data-reader-back>${previous ? `← ${escapeHTML(previous.title)}` : tr("← 返回列表", "← Back to the list")}</button>
      <a class="button-link" data-reader-full href="${full}" title="${tr("打开概念的完整页面（原文在右侧）", "Open the concept's full page (with the paper on the right)")}">${tr("完整页面 →", "Full page →")}</a>
    </div>
    <header class="concept-head" style="--c:${layerColor(concept.layer)}">
      <h2 class="reader-concept-title">${escapeHTML(concept.title)}</h2>
      <div class="concept-en">${escapeHTML(concept.alt)} <code>${concept.id}</code></div>
      <div class="badges">${layerBadge(concept.layer)}${kindBadge(concept.kind)}${statusBadge(concept)}</div>
      <p class="lead">${summaryHTML(concept)}</p>
      ${concept.translated ? "" : '<p class="untranslated">This page has not been translated into English yet; the text below is the Chinese original.</p>'}
    </header>
    ${refs.length ? `<section class="reader-concept-refs"><h4>${tr("在本文中", "In this paper")} <small>${tr("点击翻到原文页", "click to turn the PDF to the page")}</small></h4><div class="cite-refs">${refs.map(ref => refChip(paper, ref)).join("")}</div></section>` : ""}
    <div class="prose">${html || `<p class="muted-text">${tr("正文撰写中。", "This page is being written.")}</p>`}</div>
    ${conceptLeanSlot(concept.id)}`;
}

function setReaderConceptParam(id) {
  const route = parseRoute();
  if (route.name !== "paper") return;
  const params = new URLSearchParams(route.params);
  if (id) params.set("c", id);
  else params.delete("c");
  history.replaceState(null, "", `#/${route.name}/${route.arg}${params.size ? `?${params}` : ""}`);
}

function openReaderConcept(id, push = true) {
  const side = app.querySelector(".reader-side");
  const box = side?.querySelector("[data-reader-concept]");
  const concept = byId.get(id);
  const paper = paperById.get(side?.dataset.paper ?? "");
  if (!box || !concept || !paper) return false;
  if (push && readerTrail.at(-1) !== id) readerTrail.push(id);
  box.innerHTML = readerConceptHTML(concept, paper, readerTrail.length > 1 ? byId.get(readerTrail.at(-2)) : null);
  fillConceptLean(id, box);
  box.hidden = false;
  side.classList.add("showing-concept");
  side.closest(".reader")?.classList.add("wide-side");
  side.scrollTop = 0;
  setReaderConceptParam(id);
  return true;
}

function closeReaderConcept() {
  const side = app.querySelector(".reader-side");
  const box = side?.querySelector("[data-reader-concept]");
  readerTrail = [];
  if (!box) return;
  box.hidden = true;
  box.replaceChildren();
  side.classList.remove("showing-concept");
  side.closest(".reader")?.classList.remove("wide-side");
  setReaderConceptParam(null);
}

function readerBack() {
  readerTrail.pop();
  if (readerTrail.length) openReaderConcept(readerTrail.at(-1), false);
  else closeReaderConcept();
}

async function viewGraph(params) {
  const focus = byId.has(params.get("focus")) ? params.get("focus") : null;
  const from = byId.has(params.get("from")) ? params.get("from") : null;
  const to = byId.has(params.get("to")) ? params.get("to") : null;
  const pathMode = Boolean(from && to);
  const mode = pathMode ? "path" : focus ? (params.get("mode") ?? "closure") : "full";
  const direction = params.get("dir") ?? "TB";
  const onlyLean = params.get("lean") === "1";
  const catalog = { concepts, layers };
  const chosenLayers = new Set((params.get("layers") ?? "").split(",").filter(id => catalog.layers.some(layer => layer.id === id)));
  const hasLean = id => (formalizationConcepts[id] ?? []).length > 0;

  // Which concepts the graph shows.
  let shown;
  let pathNote = "";
  if (pathMode) {
    const onPath = (a, b) => [...new Set([a, ...descendants(a)])].filter(id => id === b || ancestors(b).has(id));
    let ids = onPath(from, to);
    if (ids.length < 2) ids = onPath(to, from);
    shown = ids.length >= 2 ? sortIds(new Set(ids)) : [];
    pathNote = shown.length
      ? tr(`${shown.length} 个概念在 ${byId.get(from).title} 与 ${byId.get(to).title} 之间的依赖路径上。`, `${shown.length} concepts lie on dependency paths between ${byId.get(from).title} and ${byId.get(to).title}.`)
      : tr("这两个概念之间没有依赖路径。", "There is no dependency path between these two concepts.");
  } else if (focus && mode === "closure") {
    shown = [...sortIds(ancestors(focus)), byId.get(focus)];
  } else if (focus && mode === "neighborhood") {
    shown = sortIds(new Set([...ancestors(focus), ...descendants(focus), focus]));
  } else {
    shown = catalog.concepts;
  }
  if (chosenLayers.size) shown = shown.filter(concept => chosenLayers.has(concept.layer) || concept.id === focus || concept.id === from || concept.id === to);
  if (onlyLean) shown = shown.filter(concept => hasLean(concept.id) || concept.id === focus || concept.id === from || concept.id === to);

  const updateParams = (changes) => {
    const next = new URLSearchParams(params);
    for (const [key, value] of Object.entries(changes)) {
      if (value) next.set(key, value);
      else next.delete(key);
    }
    navigate(`#/graph${next.size ? `?${next}` : ""}`, true);
  };
  const conceptOptions = catalog.concepts.map(item => `<option value="${renderMathText(item.title)}">${escapeHTML(item.alt ?? "")}</option>`).join("");
  const findConcept = value => {
    const text = value.trim().toLowerCase();
    if (!text) return null;
    return byId.get(value.trim()) ?? catalog.concepts.find(item => item.title.toLowerCase() === text || (item.alt ?? "").toLowerCase() === text) ?? null;
  };
  const modeButton = (value, label, enabled = true) => `<button type="button" class="seg${mode === value ? " active" : ""}" data-graph-mode="${value}"${enabled ? "" : " disabled"}>${label}</button>`;
  const layerChip = layer => `<button type="button" class="chip${chosenLayers.has(layer.id) ? " active" : ""}" style="--c:${layerColor(layer.id)}" data-graph-layer="${layer.id}" title="${escapeHTML(layer.summary ?? "")}">${layerLabel(layer.id)} ${escapeHTML(layer.title)}</button>`;

  app.innerHTML = `
    <div class="graph-page">
      <div class="graph-toolbar">
        <input type="search" id="graph-search" list="graph-options" value="${escapeHTML(focus ? byId.get(focus).title : "")}" placeholder="${tr("找概念：输入名称，回车聚焦", "Find a concept: type a name, Enter to focus")}" autocomplete="off" />
        <datalist id="graph-options">${conceptOptions}</datalist>
        <div class="segmented" role="group" aria-label="${tr("显示范围", "What to show")}">
          ${modeButton("full", tr("全图", "Whole graph"))}
          ${modeButton("closure", tr("前置依赖", "Prerequisites"), Boolean(focus))}
          ${modeButton("neighborhood", tr("前置与下游", "Both directions"), Boolean(focus))}
        </div>
        <button type="button" class="button" id="graph-dir" title="${tr("切换布局方向", "Switch the layout direction")}">${direction === "TB" ? tr("纵向 ↕", "Vertical ↕") : tr("横向 ↔", "Horizontal ↔")}</button>
        <div class="zoom-buttons" role="group" aria-label="${tr("缩放", "Zoom")}">
          <button type="button" class="button" data-zoom="out" aria-label="${tr("缩小", "Zoom out")}">−</button>
          <button type="button" class="button" data-zoom="fit">${tr("适应窗口", "Fit")}</button>
          <button type="button" class="button" data-zoom="in" aria-label="${tr("放大", "Zoom in")}">+</button>
        </div>
        <span class="result-count">${tr(`${shown.length} 个概念`, `${shown.length} concepts`)}</span>
      </div>
      <div class="graph-toolbar graph-toolbar-2">
        <div class="chips graph-layers">${catalog.layers.map(layerChip).join("")}</div>
        ${loadFormalization ? `<button type="button" class="chip lean-chip${onlyLean ? " active" : ""}" data-graph-lean title="${tr("只看有相关 Lean 条目的概念", "Only concepts with related Lean items")}">◆ Lean</button>` : ""}
        <details class="graph-path"${pathMode ? " open" : ""}>
          <summary>${tr("依赖路径", "Dependency path")}</summary>
          <label>${tr("从", "From")} <input list="graph-options" id="graph-from" value="${escapeHTML(from ? byId.get(from).title : "")}" placeholder="${tr("前置概念", "Prerequisite")}" /></label>
          <label>${tr("到", "to")} <input list="graph-options" id="graph-to" value="${escapeHTML(to ? byId.get(to).title : "")}" placeholder="${tr("结论", "Result")}" /></label>
          <button type="button" class="button" id="graph-path-go">${tr("显示路径", "Show paths")}</button>
          ${pathMode ? `<button type="button" class="button" id="graph-path-clear">${tr("清除", "Clear")}</button>` : ""}
        </details>
      </div>
      ${pathNote ? `<p class="graph-note">${escapeHTML(pathNote)}</p>` : ""}
      <div class="graph-legend">
        <span class="legend-item">${tr("箭头由前置指向引用方。悬停看直接依赖，点击看全部上下游。", "Arrows point from a prerequisite to what uses it. Hover for direct links, click for everything upstream and downstream.")}</span>
        ${loadFormalization ? `<span class="legend-item"><i class="legend-lean"></i>${tr("有相关的 Lean 条目", "Has related Lean items")}</span>` : ""}
      </div>
      <div class="graph-body">
        <div id="graph" class="graph-canvas"><div class="graph-loading">${shown.length ? tr("布局中…", "Laying out…") : tr("没有可显示的概念。", "Nothing to show.")}</div></div>
        <aside class="graph-info" id="graph-info"></aside>
      </div>
    </div>`;

  let graph = null;
  const info = app.querySelector("#graph-info");
  const conceptChip = id => {
    const concept = byId.get(id);
    return concept ? `<button type="button" class="chip" style="--c:${layerColor(concept.layer)}" data-graph-select="${id}" title="${escapeHTML(concept.alt ?? "")}">${escapeHTML(concept.title)}</button>` : "";
  };
  const showInfo = (id) => {
    const concept = id ? byId.get(id) : null;
    if (!concept) {
      info.innerHTML = `<div class="graph-help">
        <h3>${tr("怎么用", "How to use")}</h3>
        <ul>
          <li>${tr("点击节点：看摘要，高亮全部前置（橙色）与下游。", "Click a node: summary, and everything upstream (orange) and downstream highlighted.")}</li>
          <li>${tr("在搜索框里输入：匹配的节点被标出；回车聚焦到它的前置依赖。", "Type in the search box: matching nodes are marked; Enter focuses on the prerequisites of the match.")}</li>
          <li>${tr("层级与 ◆ Lean 按钮筛选节点；“依赖路径”列出两个概念之间的全部依赖路径。", "Layer chips and ◆ Lean filter the nodes; “Dependency path” shows every path between two concepts.")}</li>
        </ul>
        <p><button type="button" class="chip" data-graph-select="${MAIN_CONCEPT}">${escapeHTML(byId.get(MAIN_CONCEPT)?.title ?? "")}</button></p>
      </div>`;
      return;
    }
    const lean = formalizationConcepts[concept.id] ?? [];
    const refs = sourceDisplayRefs(concept).filter(ref => ref.paper?.file && ref.page);
    const main = MAIN_CONCEPT;
    info.innerHTML = `
      <h3>${escapeHTML(concept.title)}</h3>
      <div class="card-en">${escapeHTML(concept.alt ?? "")}</div>
      <div class="badges">${layerBadge(concept.layer)}${kindBadge(concept.kind)}${statusBadge(concept)}</div>
      <p>${summaryHTML(concept)}</p>
      <div class="actions">
        <a class="button primary" href="#/c/${concept.id}">${tr("概念页", "Concept page")}</a>
        <button type="button" class="button" data-graph-focus="${concept.id}">${tr("以此聚焦", "Focus on this")}</button>
        ${concept.id !== main && ancestors(main).has(concept.id) ? `<button type="button" class="button" data-graph-path="${concept.id}">${tr("到主定理的路径", "Path to the main theorem")}</button>` : ""}
      </div>
      <h4>${tr("直接前置", "Uses directly")} <small>${concept.deps.length}</small></h4>
      <div class="chips">${concept.deps.map(conceptChip).join("") || `<span class="muted-text">${tr("无", "None")}</span>`}</div>
      <h4>${tr("直接被使用", "Used directly by")} <small>${concept.dependents.length}</small></h4>
      <div class="chips">${concept.dependents.map(conceptChip).join("") || `<span class="muted-text">${tr("无", "None")}</span>`}</div>
      <p class="muted-text">${tr(`全部前置 ${ancestors(concept.id).size} 个 · 全部下游 ${descendants(concept.id).size} 个`, `${ancestors(concept.id).size} prerequisites in all · ${descendants(concept.id).size} dependents in all`)}</p>
      ${lean.length ? `<h4>${tr("Lean 形式化", "Lean formalization")} <small>${lean.length}</small> <a class="how-to-read" href="#/lean-reading">${tr("怎么读？", "How to read this")}</a></h4>
        <ul class="exp-mini">${lean.map(item => `<li><a href="#/lean/item/${item.id}">${renderMathText(item.title)}</a> <span class="muted-text">${leanState(item)}</span></li>`).join("")}</ul>` : ""}
      ${refs.length ? `<h4>${tr("出处", "Sources")}</h4>
        <div class="chips">${refs.slice(0, 8).map(ref => `<a class="chip" href="#/paper/${ref.paper.id}?p=${ref.page}">${escapeHTML(paperCite(ref.paper))} p.${ref.page}</a>`).join("")}</div>` : ""}`;
  };
  showInfo(focus ?? (pathMode ? to : null));

  // Toolbar.
  const search = app.querySelector("#graph-search");
  search.addEventListener("input", () => {
    const text = search.value.trim().toLowerCase();
    graph?.mark(text ? shown.filter(concept => concept.searchText.includes(text) || concept.title.toLowerCase().includes(text)).map(concept => concept.id) : []);
  });
  search.addEventListener("keydown", event => {
    if (event.key !== "Enter") return;
    const match = findConcept(search.value) ?? shown.find(concept => concept.title.toLowerCase().includes(search.value.trim().toLowerCase()));
    if (match) updateParams({ focus: match.id, mode: mode === "full" || mode === "path" ? "closure" : mode, from: null, to: null });
  });
  search.addEventListener("change", () => {
    const match = findConcept(search.value);
    if (match && match.id !== focus) updateParams({ focus: match.id, mode: mode === "full" || mode === "path" ? "closure" : mode, from: null, to: null });
  });
  app.querySelector("#graph-dir").addEventListener("click", () => updateParams({ dir: direction === "TB" ? "LR" : null }));
  for (const button of app.querySelectorAll("[data-graph-mode]")) button.addEventListener("click", () => {
    const value = button.dataset.graphMode;
    updateParams(value === "full" ? { mode: null, focus: null, from: null, to: null } : { mode: value });
  });
  for (const chip of app.querySelectorAll("[data-graph-layer]")) chip.addEventListener("click", () => {
    const next = new Set(chosenLayers);
    if (next.has(chip.dataset.graphLayer)) next.delete(chip.dataset.graphLayer); else next.add(chip.dataset.graphLayer);
    updateParams({ layers: [...next].join(",") });
  });
  app.querySelector("[data-graph-lean]")?.addEventListener("click", () => updateParams({ lean: onlyLean ? null : "1" }));
  app.querySelector("#graph-path-go").addEventListener("click", () => {
    const a = findConcept(app.querySelector("#graph-from").value), b = findConcept(app.querySelector("#graph-to").value);
    if (a && b) updateParams({ from: a.id, to: b.id, focus: null, mode: null });
  });
  app.querySelector("#graph-path-clear")?.addEventListener("click", () => updateParams({ from: null, to: null }));
  for (const button of app.querySelectorAll("[data-zoom]")) button.addEventListener("click", () => {
    if (button.dataset.zoom === "fit") graph?.fit();
    else graph?.zoom(button.dataset.zoom === "in" ? 1.25 : 0.8);
  });
  info.addEventListener("click", event => {
    const select = event.target.closest("[data-graph-select]");
    if (select) {
      const id = select.dataset.graphSelect;
      if (shown.some(concept => concept.id === id) && graph) graph.select(id);
      else updateParams({ focus: id, mode: "neighborhood", from: null, to: null });
      return;
    }
    const focusButton = event.target.closest("[data-graph-focus]");
    if (focusButton) { updateParams({ focus: focusButton.dataset.graphFocus, mode: "closure", from: null, to: null }); return; }
    const path = event.target.closest("[data-graph-path]");
    if (path) updateParams({ from: path.dataset.graphPath, to: MAIN_CONCEPT, focus: null, mode: null });
  });

  if (!shown.length) return;
  const { mountGraph } = await import("./graph-view.js");
  const container = app.querySelector("#graph");
  if (!container) return;
  container.innerHTML = "";
  graph = mountGraph(container, {
    concepts: shown.map(concept => ({ ...concept, formalized: hasLean(concept.id) })),
    focusId: focus ?? (pathMode ? to : null),
    highlight: focus && mode !== "closure" ? focus : null,
    initialCenter: focus ?? (pathMode ? to : MAIN_CONCEPT),
    direction,
    colorOf: layerColor,
    onSelect: showInfo,
  });
  teardown = () => graph.destroy();
}

function render() {
  closePaperReader();
  if (teardown) {
    teardown();
    teardown = null;
  }
  const route = parseRoute();
  const routes = {
    home: () => viewHome(),
    "paper-guide": () => viewOverviewDoc("paper-guide", route.params),
    "lean-reading": () => viewOverviewDoc("lean-reading", route.params),
    errata: () => viewOverviewDoc("errata", route.params),
    classification: () => viewOverviewDoc("classification", route.params),
    borels: () => viewOverviewDoc("borels", route.params),
    "thesis-game": () => viewOverviewDoc("thesis-game", route.params),
    computations: () => viewOverviewDoc("computations", route.params),
    experiments: () => viewOverviewDoc("experiments", route.params),
    cases: () => viewOverviewDoc("cases", route.params),
    worked: () => (route.arg
      ? viewWorkedExample(app, { inline: sageContext.inline, leanBadge, conceptLink: id => (byId.has(id) ? conceptLink(byId.get(id)) : "") }, route.arg, () => token === renderToken)
      : viewOverviewDoc("worked", route.params)),
    exp: () => viewExperiment(app, sageContext, route.arg, () => token === renderToken),
    case: () => viewCase(app, sageContext, route.arg, () => token === renderToken),
    results: () => viewResults(route.params),
    list: () => viewList(route.params),
    c: () => viewConcept(route.arg, route.params),
    book: () => (route.arg ? viewBookChapter(route.arg) : viewBookIntro()),
    graph: () => viewGraph(route.params),
    papers: () => viewPapers(route.params),
    paper: () => viewPaper(route.arg, route.params),
    ...(loadFormalization ? {
      lean: async () => {
        const { renderFormalization } = await loadFormalization();
        if (token !== renderToken) return;
        const cleanup = await renderFormalization(app, route, {
          resolve,
          concepts: byId,
          isCurrent: () => token === renderToken,
          redirect: hash => navigate(hash, true),
        });
        if (token === renderToken && cleanup) teardown = cleanup; else cleanup?.();
      },
    } : {}),
  };
  const token = ++renderToken;
  const name = routes[route.name] ? route.name : "home";
  // Concept pages and the guides of the book are pages of the book ("正文"); a guide that is also
  // in a menu of the top bar (计算核对) keeps that menu.
  const inMenu = siteNav().some((entry) => entry.route === name || entry.items?.some((item) => item.route === name));
  setActiveTab({ c: "book", paper: "papers", exp: "experiments", case: "cases" }[name] ?? (!inMenu && pageOfGuide(name) ? "book" : name));
  if (name === "list") {
    const query = route.params.get("q") ?? "";
    if (searchInput.value !== query) searchInput.value = query;
  }
  document.body.dataset.route = name;
  routes[name]();
  loadPaperReaders();
  loadPdfFrames();
  const title =
    name === "lean"
      ? tr("Lean 形式化", "Lean formalization")
      : name === "c" && byId.get(route.arg)
        ? byId.get(route.arg).title
        : name === "paper" && paperById.get(route.arg)
          ? paperById.get(route.arg).cite[0]
          : name === "worked" && route.arg
            ? (entry => (entry ? `${tr(`公式演算 · 例 ${entry.number}`, `Worked example ${entry.number}`)}${tr("：", ": ")}${entry.algebra}` : tr("公式演算", "Worked examples")))(workedExamples.find(entry => entry.id === route.arg))
          : (name === "exp" || name === "case") && sageTitle(name, route.arg)
            ? sageTitle(name, route.arg)
          : OVERVIEW_DOCS[name]
            ? pageOfGuide(name)?.title ?? OVERVIEW_DOCS[name].crumb
            : name === "book"
              ? (route.arg ? pageOfChapter(route.arg)?.title : introPage.title) ?? tr("正文", "Text")
            : { list: tr("概念检索", "Concepts"), results: tr("结论总表", "Results"), graph: tr("依赖图", "Dependency graph"), papers: tr("文献", "Papers") }[name] ?? null;
  document.title = title ? `${title} · ${siteName()}` : tr(`${siteName()} · 概念、校对与形式化`, `${siteName()} · concepts, proofreading and formalization`);
  void renderComments(location.hash, lang);
  document.querySelector('#comments-jump').textContent = tr('留言', 'Comments');
  // `#/computations?at=<id>` (and `#/experiments?at=<id>`) opens the page at that entry.
  const at = name === "computations" || name === "experiments" ? route.params.get("at") : null;
  const hit = at ? document.getElementById(`${name === "computations" ? "comp" : "exp"}-${at}`) : null;
  if (hit) requestAnimationFrame(() => hit.scrollIntoView({ block: "center" }));
  else window.scrollTo(0, 0);
}


app.addEventListener("click", (event) => {
  const tocButton = event.target.closest("[data-book-toc]");
  const layout = event.target.closest(".book-layout");
  if (tocButton && layout) {
    const open = !layout.classList.contains("toc-open");
    layout.classList.toggle("toc-open", open);
    tocButton.setAttribute("aria-expanded", String(open));
    return;
  }
  if (layout?.classList.contains("toc-open") && !event.target.closest(".book-left")) {
    layout.classList.remove("toc-open");
    layout.querySelector("[data-book-toc]")?.setAttribute("aria-expanded", "false");
  }
  if (event.target.closest(".reader-side")) {
    if (event.target.closest("[data-reader-back]")) {
      readerBack();
      return;
    }
    const link = event.target.closest('a[href^="#/c/"]');
    if (link && !link.hasAttribute("data-reader-full") && event.button === 0 && !event.metaKey && !event.ctrlKey && !event.shiftKey && !event.altKey) {
      const id = decodeURIComponent(link.getAttribute("href").slice(4).split("?")[0]);
      if (openReaderConcept(id)) {
        event.preventDefault();
        return;
      }
    }
  }
  const leanFilter = event.target.closest("[data-lean-filter]");
  if (leanFilter) {
    const status = leanFilter.dataset.leanFilter;
    for (const chip of app.querySelectorAll("[data-lean-filter]")) chip.classList.toggle("active", chip === leanFilter);
    for (const entry of app.querySelectorAll(".lean-list > li")) entry.hidden = Boolean(status) && entry.dataset.status !== status;
    for (const section of app.querySelectorAll(".lean-sec")) section.hidden = !section.querySelector(".lean-list > li:not([hidden])");
    return;
  }
  const tab = event.target.closest("[data-reader-tab]");
  if (tab) {
    const side = tab.dataset.readerTab;
    for (const button of app.querySelectorAll("[data-reader-tab]")) button.setAttribute("aria-selected", String(button === tab));
    for (const panel of app.querySelectorAll("[data-reader-panel]")) panel.hidden = panel.dataset.readerPanel !== side;
    const route = parseRoute();
    const params = new URLSearchParams(route.params);
    if (side === "lean") params.set("side", "lean");
    else params.delete("side");
    history.replaceState(null, "", `#/${route.name}/${route.arg}${params.size ? `?${params}` : ""}`);
    return;
  }
  const jump = event.target.closest("[data-pdf-jump]");
  if (jump && paperReader?.paper.id === jump.dataset.paper && !jump.dataset.source && Number(jump.dataset.page)) {
    paperReader.instance.goTo(Number(jump.dataset.page));
    return;
  }
  if (jump && showPdf(jump.dataset.paper, Number(jump.dataset.page) || null, jump.dataset.source)) return;
  if (jump) {
    const route = parseRoute();
    if (route.name === "c") navigate(`#/c/${route.arg}?paper=${jump.dataset.paper}${jump.dataset.page ? `&p=${jump.dataset.page}` : ""}${jump.dataset.source ? `&source=${encodeURIComponent(jump.dataset.source)}` : ""}`);
    return;
  }
  const button = event.target.closest("[data-scroll]");
  if (button) {
    event.preventDefault();
    document.getElementById(button.dataset.scroll)?.scrollIntoView({ behavior: "smooth", block: "start" });
  }
});

let searchTimer = null;
searchInput.addEventListener("input", () => {
  clearTimeout(searchTimer);
  searchTimer = setTimeout(() => {
    const route = parseRoute();
    const params = route.name === "list" ? new URLSearchParams(route.params) : new URLSearchParams();
    const value = searchInput.value.trim();
    if (value) params.set("q", value);
    else params.delete("q");
    navigate(`#/list${params.toString() ? `?${params}` : ""}`, route.name === "list");
  }, 180);
});
document.addEventListener("keydown", (event) => {
  const active = document.activeElement;
  const editing = active?.matches("input, textarea, select") || active?.isContentEditable;
  if (event.key === "/" && !editing && !event.defaultPrevented && !event.isComposing && !event.ctrlKey && !event.metaKey && !event.altKey) {
    event.preventDefault();
    searchInput.focus();
  }
});

themeButton.addEventListener("click", () => {
  const root = document.documentElement;
  const dark =
    root.dataset.theme === "dark" ||
    (!root.dataset.theme && matchMedia("(prefers-color-scheme: dark)").matches);
  root.dataset.theme = dark ? "light" : "dark";
  localStorage.setItem("site-theme", root.dataset.theme);
  document.dispatchEvent(new Event("site-theme-change"));
  const current = parseRoute();
  if (current.name === "graph" || (current.name === "lean" && current.rest[0] === "graph")) render();
});

document.querySelector("#lang").addEventListener("click", () => setLang(lang === "en" ? "zh" : "en"));
document.addEventListener("site-lang-change", () => {
  document.querySelector("#tabs").innerHTML = navHTML(siteNav());
  localizeChrome();
  render();
});

window.addEventListener("hashchange", render);
render();
