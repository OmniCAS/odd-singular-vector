// The pages of the SageMath experiments (src/sage.js): the list on #/experiments and the cases on
// #/cases (both inside the guide pages of main.js), one experiment on #/exp/<id>, one case on
// #/case/<id>, and the panels of concept pages. Everything shown here is computed; the badge of an
// experiment says "算出来的" or, for a guess, "猜测". `ctx` gives the renderers of main.js:
//   inline(markdown) → inline HTML, block(markdown) → block HTML (both with {{lean:…}} marks),
//   conceptLink(id) → HTML, itemLink(id) → HTML or "" (formalization items), computationTitle(id).
import katex from "katex";

import { escapeHTML } from "./markdown.js";
import { tr } from "./i18n.js";
import {
  caseById, caseConcepts, caseNote, cases, casesByConcept, experimentById, experiments, experimentsByComputation,
  experimentsByConcept, legacyRows, loadCase, loadRecord, sageSource,
} from "./sage.js";
import { algebraTeX, caseId, ospShape, paperWordTeX, polyTeX, rootTeX, splitCase, weightTeX } from "./sage-format.js";

const tex = (source, display = false) =>
  katex.renderToString(String(source ?? ""), { throwOnError: false, strict: "ignore", displayMode: display, output: "html" });

const OUTCOMES = {
  confirmed: {
    cls: "status-computed",
    get label() { return tr("算出来的", "Computed"); },
    get hint() { return tr("在所述范围内由精确计算得到；程序没有经过验证，不是 Lean 证明", "Obtained by exact computation within the stated range; the program is not verified, and this is not a Lean proof"); },
  },
  evidence: {
    cls: "status-conjecture",
    get label() { return tr("猜测", "Conjecture"); },
    get hint() { return tr("由数据猜出的公式，在所列情形上算出来成立；不是证明", "A formula guessed from the data that the computation confirms in the cases listed; not a proof"); },
  },
  refuted: {
    cls: "status-conjecture",
    get label() { return tr("否定", "Refuted"); },
    get hint() { return tr("所检验的说法被计算否定", "The claim tested is refuted by the computation"); },
  },
};
const outcome = key => OUTCOMES[key] ?? OUTCOMES.confirmed;
export const outcomeBadge = key => `<span class="badge status ${outcome(key).cls}" title="${escapeHTML(outcome(key).hint)}">${escapeHTML(outcome(key).label)}</span>`;
const outcomeMini = key => `<span class="mini-state ${key === "confirmed" ? "status-p-computed" : "status-p-guess"}">${escapeHTML(outcome(key).label)}</span>`;

const mark = value => (value === true
  ? `<span class="sage-ok" title="${tr("成立", "holds")}">✓</span>`
  : value === false ? `<span class="sage-no" title="${tr("不成立", "fails")}">✗</span>` : '<span class="muted-text">—</span>');
/** "k/n" for the rows where `key` is true; marked when not all are. */
function tally(rows, key) {
  const k = rows.filter(row => row[key] === true).length;
  return `<span class="${k === rows.length ? "sage-all" : "sage-some"}">${k}/${rows.length}</span>`;
}
function groupBy(rows, key) {
  const map = new Map();
  for (const row of rows) {
    const k = key(row);
    if (!map.has(k)) map.set(k, []);
    map.get(k).push(row);
  }
  return map;
}
const caseTeX = (algebra, beta) => `${algebraTeX(algebra)},\\ ${rootTeX(beta)}`;
/** A case "osp(6|4):d2+e1" (or algebra and root), linked to its case page when there is one. */
function caseCell(algebra, beta) {
  const id = caseId(algebra, beta);
  const label = tex(caseTeX(algebra, beta));
  return caseById.has(id) ? `<a href="#/case/${id}">${label}</a>` : label;
}
const fraction = value => String(value).replace(/^(-?)(\d+)\/(\d+)$/, "$1\\frac{$2}{$3}");
const seconds = value => (value == null ? "—" : `${Number(value) < 0.01 ? "<0.01" : Number(value).toFixed(2)} s`);
const table = (head, body, cls = "") => `<div class="sage-scroll"><table class="sage-table ${cls}"><thead><tr>${head.map(cell => `<th>${cell}</th>`).join("")}</tr></thead><tbody>${body}</tbody></table></div>`;

/** Repository, branch and commit the data come from (content/sage/source.json). */
function sourceLine() {
  const short = sageSource.commit.slice(0, 7);
  const date = sageSource.committed?.slice(0, 10) ?? "";
  const base = `https://github.com/${escapeHTML(sageSource.repository)}`;
  const repo = `<a href="${base}">${escapeHTML(sageSource.repository)}</a>`;
  const commit = `<a href="${base}/tree/${sageSource.commit}" title="${sageSource.commit}"><code>${short}</code></a>`;
  return tr(`数据：${repo}，分支 <code>${escapeHTML(sageSource.branch)}</code>，提交 ${commit}（${date}），由 <code>scripts/sync-sage.mjs</code> 原样复制。`,
    `Data: ${repo}, branch <code>${escapeHTML(sageSource.branch)}</code>, commit ${commit} (${date}), copied unchanged by <code>scripts/sync-sage.mjs</code>.`);
}

// ---------------------------------------------------------------- #/experiments

/** The headings that experimentsSection adds to the page's table of contents. */
export const experimentsHeadings = () => [
  { id: "all-experiments", text: tr("全部实验", "All experiments") },
  { id: "sage-legacy", text: tr("与 2022 年旧工具的比对", "Comparison with the 2022 tools") },
];

/** The cards of all experiments and the comparison with the old tools (below the guide text). */
export function experimentsSection(ctx, highlight) {
  const counts = Object.keys(OUTCOMES).map(key => [key, experiments.filter(entry => entry.outcome === key).length]).filter(([, n]) => n);
  return `
    <section class="comp-list" id="all-experiments">
      <h2 class="group-title">${tr("全部实验", "All experiments")} <small>${experiments.length}</small></h2>
      <p class="section-note">${counts.map(([key, n]) => `${outcomeBadge(key)} ${n}`).join("　")}　${sourceLine()}</p>
      ${experiments.map(entry => `
        <article class="comp-card sage-card sage-${entry.outcome}${entry.id === highlight ? " comp-hit" : ""}" id="exp-${entry.id}">
          <header>
            <h3><a href="#/exp/${entry.id}">${ctx.inline(entry.title)}</a></h3>
            ${outcomeBadge(entry.outcome)}
          </header>
          <dl>
            <dt>${tr("问题", "Question")}</dt><dd>${ctx.inline(entry.question)}</dd>
            <dt>${tr("规模", "Scale")}</dt><dd>${ctx.inline(entry.scale)}</dd>
            <dt>${tr("结果", "Result")}</dt><dd>${ctx.inline(entry.result)}</dd>
          </dl>
          <p class="sage-more"><a href="#/exp/${entry.id}">${tr(`方法、复现命令与逐例结果（${entry.rows} 行）→`, `Method, command and the results case by case (${entry.rows} rows) →`)}</a></p>
        </article>`).join("")}
    </section>
    ${legacySection()}`;
}

function legacySection() {
  const kernel = value => {
    const points = /^1 at (\d+) random points$/.exec(String(value));
    return typeof value === "number" ? String(value) : points ? tr(`${points[1]} 个随机点上都是 1`, `1 at ${points[1]} random points`) : escapeHTML(value);
  };
  const ratio = value => tex([value].flat().join(","));
  const body = legacyRows.map(row => `
    <tr>
      <td><code>${escapeHTML(row.old)}</code></td>
      <td>${tex(caseTeX(row.new, row.beta_new_notation))}</td>
      <td>${row.old_candidate_words} / ${row.new_dim_weight_space}</td>
      <td>${row.old_equations}</td>
      <td>${kernel(row.old_kernel_dim_on_H)}</td>
      <td>${mark(row.old_solution_proportional_to_new)} ${ratio(row.ratio)}</td>
      <td>${escapeHTML(row.t_old_system)} s / ${escapeHTML(row.t_total)} s</td>
      <td>${row.mode === "points" ? tr("随机点", "random points") : tr("符号", "symbolic")}</td>
    </tr>`).join("");
  return `
    <section class="comp-list" id="sage-legacy">
      <h2 class="group-title">${tr("与 2022 年旧工具的比对", "Comparison with the 2022 tools")} <small>${legacyRows.length}</small></h2>
      <p class="section-note">${tr(
        `这个仓库 2022 年的工具原样保留在 <code>legacy/2022/</code>。<code>legacy/compare_with_2026.py</code> 用旧工具重新算 ${legacyRows.length} 个 (代数, 根)，按字典换到新约定后与新引擎比较：旧的 \\(\\mathrm{SpO}(m,n)=\\mathfrak{spo}(2m|2n)\\) 是这里的 \\(\\mathfrak{osp}(2n|2m)\\)，旧的 \\(\\delta_i\\) 是这里的 \\(\\delta_{m+1-i}\\)，旧的每个负根向量是新生成元的 \\(\\pm1\\) 倍（\\(\\pm2\\delta\\) 的是 \\(\\tfrac12\\) 倍）。结果：旧工具的候选单项式恰好是整个权空间，超平面上的核是一维的，奇异向量与新引擎的成比例，比值都是 \\(-1\\)（来自两边单根向量的归一）。“方式”为“随机点”的那一行，旧工具的符号求核太慢，改在超平面的 3 个随机有理点上比较。用时是旧工具的（建方程组 / 合计）。旧工具只做 \\(\\mathfrak{osp}(2n|2m)\\) 的 isotropic 奇根。`,
        `The repository's tools of 2022 are kept unchanged in <code>legacy/2022/</code>. <code>legacy/compare_with_2026.py</code> recomputes ${legacyRows.length} pairs (algebra, root) with the old tools and, after translating to the new conventions, compares with the new engine: the old \\(\\mathrm{SpO}(m,n)=\\mathfrak{spo}(2m|2n)\\) is \\(\\mathfrak{osp}(2n|2m)\\) here, the old \\(\\delta_i\\) is \\(\\delta_{m+1-i}\\) here, and each old negative root vector is \\(\\pm1\\) times a new generator (\\(\\tfrac12\\) times for \\(\\pm2\\delta\\)). The result: the old candidate monomials are exactly the weight space, the kernel on the hyperplane is one-dimensional, and the singular vector is proportional to the new engine's, always with ratio \\(-1\\) (from the normalization of the simple root vectors on the two sides). In the row with mode “random points” the old symbolic kernel was too slow, and the comparison is made at 3 random rational points of the hyperplane. The times are those of the old tools (building the system / total). The old tools cover only the isotropic odd roots of \\(\\mathfrak{osp}(2n|2m)\\).`)
        .replace(/\\\((.+?)\\\)/g, (_, source) => tex(source))}</p>
      ${table([tr("旧（2022）", "Old (2022)"), tr("这里", "Here"), tr("候选单项式 / 权空间维数", "Candidates / dimension"), tr("方程数", "Equations"), tr("超平面上的核", "Kernel on the hyperplane"), tr("与新引擎成比例（比值）", "Proportional to the new (ratio)"), tr("旧工具用时", "Time, old tools"), tr("方式", "Mode")], body)}
    </section>`;
}

// ---------------------------------------------------------------- #/cases

export const casesHeadings = () => [{ id: "all-cases", text: tr("全部案例", "All cases") }];

/** The families of the case index: δ+ε by N, then the comparison cases δ−ε. */
function caseFamilies() {
  const sorted = [...cases].sort((a, b) => (a.N - b.N) || (Number(/e(\d+)/.exec(a.beta)[1]) - Number(/e(\d+)/.exec(b.beta)[1])) || (a.M - b.M));
  const families = groupBy(sorted, entry => (entry.plus ? `N${entry.N}` : "minus"));
  return [...families].sort(([a], [b]) => (a === "minus") - (b === "minus") || a.localeCompare(b)).map(([key, list]) => ({
    key,
    title: key === "minus"
      ? tr("对照：\\(\\beta=\\delta_s-\\epsilon_t\\)", "For comparison: \\(\\beta=\\delta_s-\\epsilon_t\\)")
      : tr(`\\(\\beta=\\delta_s+\\epsilon_t\\)，\\(N=${list[0].N}\\)：\\(\\mathfrak{osp}(M|${2 * list[0].N})\\)`, `\\(\\beta=\\delta_s+\\epsilon_t\\), \\(N=${list[0].N}\\): \\(\\mathfrak{osp}(M|${2 * list[0].N})\\)`),
    list,
  }));
}

function caseRows(list) {
  return list.map(entry => `
    <tr>
      <td><a href="#/case/${entry.id}">${tex(caseTeX(entry.algebra, entry.beta))}</a></td>
      <td>${entry.weight_space_dim}</td>
      <td>${entry.top_degree}</td>
      <td>${entry.n_linear_factor_coefficients}/${entry.n_terms}</td>
      <td>${mark(entry.statements.symbol_criterion)} ${mark(entry.statements.exactly_one_on_H)} ${mark(entry.statements.every_lambda)}</td>
      <td>${entry.terms_omitted ? tr("只有摘要", "summary only") : tr(`${entry.n_terms} 项`, `${entry.n_terms} terms`)}</td>
    </tr>`).join("");
}
const caseHead = () => [tr("情形", "Case"), tr("权空间维数", "Dimension"), tr("顶次", "Top degree"), tr("一次因子之积的项", "Linear-factor terms"), `<span title="${tr("符号判据 · 超平面上恰好一维 · 对每个 λ", "Symbol criterion · exactly one on the hyperplane · every λ")}">${tr("三条结论", "Three statements")}</span>`, tr("逐项", "Terms")];

/** The case index (below the guide text of #/cases). */
export function casesSection(ctx) {
  return `
    <section class="comp-list" id="all-cases">
      <h2 class="group-title">${outcomeBadge("confirmed")} ${tr("全部案例", "All cases")} <small>${cases.length}</small></h2>
      <p class="section-note">${sourceLine()}</p>
      ${caseFamilies().map(family => `
        <h3 class="sage-family">${ctx.inline(family.title)} <small>${family.list.length}</small></h3>
        ${table(caseHead(), caseRows(family.list))}`).join("")}
    </section>`;
}

// ---------------------------------------------------------------- #/exp/<id>

/** The page of one experiment; its rows are loaded and rendered after the frame. */
export async function viewExperiment(app, ctx, id, isCurrent) {
  const entry = experimentById.get(id);
  if (!entry) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("未找到实验", "Experiment not found")}</h1><p>${tr(`没有 id 为 <code>${escapeHTML(id)}</code> 的实验。`, `There is no experiment with id <code>${escapeHTML(id)}</code>. `)}<a href="#/experiments">${tr("回到实验列表", "Back to the experiments")}</a></p></div>`;
    return;
  }
  const field = (label, html) => (html ? `<dt>${label}</dt><dd>${html}</dd>` : "");
  const software = Object.entries(entry.software).map(([name, version]) => escapeHTML(name === "sage_library" ? version : `${name === "python" ? "Python" : name} ${version}`)).join(tr("，", ", "));
  const generated = entry.generatedAt ? `${entry.generatedAt.slice(0, 16).replace("T", " ")} UTC` : "";
  const items = entry.items.map(item => ctx.itemLink(item)).filter(Boolean);
  const computed = entry.computations.map(other => ctx.computationLink(other)).filter(Boolean);
  const others = experiments.filter(other => other.id !== id);
  app.innerHTML = `
    <div class="page concept-layout">
      <article class="article">
        <div class="crumbs"><a href="#/">${tr("总览", "Home")}</a> › <a href="#/experiments">${tr("SageMath 实验", "SageMath experiments")}</a></div>
        <header class="concept-head sage-head">
          <h1>${ctx.inline(entry.title)}</h1>
          <div class="concept-en"><code>${escapeHTML(entry.id)}</code></div>
          <div class="badges">${outcomeBadge(entry.outcome)}<span class="badge kind">SageMath</span></div>
          <p class="lead">${ctx.inline(entry.question)}</p>
          <p class="muted-text">${escapeHTML(outcome(entry.outcome).hint)}${tr("。", ".")}</p>
        </header>
        ${entry.statement ? `<section class="sage-statement"><h2 id="exp-statement">${tr("猜测的公式", "The conjectured formula")}</h2><div class="prose">${ctx.block(entry.statement)}</div></section>` : ""}
        <section class="comp-card sage-card sage-${entry.outcome}">
          <dl>
            ${field(tr("方法", "Method"), ctx.inline(entry.method))}
            ${field(tr("规模", "Scale"), ctx.inline(entry.scale))}
            ${field(tr("结果", "Result"), ctx.inline(entry.result))}
            ${field(tr("说明", "Note"), entry.note ? ctx.inline(entry.note) : "")}
            ${field(tr("复现", "Reproduce"), `<code>${escapeHTML(entry.reproduce)}</code> <span class="muted-text">${tr("在数据仓库的根目录，用 passagemath 10.8.14 的 Python（见", "at the root of the data repository, with the Python of passagemath 10.8.14 (see ")}<a href="#/experiments">${tr("怎么复现", "Reproducing")}</a>${tr("）", ")")}</span>`)}
            ${field(tr("生成", "Generated"), `${escapeHTML(generated)}${software ? tr(`，${software}`, `, ${software}`) : ""}`)}
            ${field(tr("数据", "Data"), `<code>content/sage/experiments/${escapeHTML(entry.id)}.json</code> · ${sourceLine()}`)}
          </dl>
        </section>
        <section class="sage-rows-section">
          <h2 id="exp-rows">${tr("逐例结果", "Results case by case")} <small>${entry.rows}</small></h2>
          <div class="sage-rows"><p class="muted-text">${tr("加载中…", "Loading…")}</p></div>
        </section>
      </article>
      <aside class="aside">
        <section class="panel">
          <h4>${tr("相关概念", "Related concepts")}</h4>
          <div class="chips">${entry.concepts.map(concept => ctx.conceptLink(concept)).join("")}</div>
        </section>
        ${items.length ? `<section class="panel"><h4>${tr("Lean 条目", "Lean items")}</h4><ul class="exp-mini">${items.map(item => `<li>${item}</li>`).join("")}</ul></section>` : ""}
        ${computed.length ? `<section class="panel"><h4>${tr("接着的计算核对", "Earlier computed checks it continues")}</h4><ul class="exp-mini">${computed.map(link => `<li>${link}</li>`).join("")}</ul></section>` : ""}
        ${entry.errata.length ? `<section class="panel"><h4>${tr("勘误", "Errata")}</h4><ul class="exp-mini">${entry.errata.map(n => `<li><a href="#/errata">${tr(`勘误 ${n}`, `Erratum ${n}`)}</a></li>`).join("")}</ul></section>` : ""}
        <section class="panel">
          <h4>${tr("其他实验", "Other experiments")}</h4>
          <ul class="exp-mini">${others.map(other => `<li><a href="#/exp/${other.id}">${ctx.inline(other.title)}</a>${outcomeMini(other.outcome)}</li>`).join("")}</ul>
        </section>
      </aside>
    </div>`;
  const record = await loadRecord(id);
  if (!isCurrent()) return;
  const container = app.querySelector(".sage-rows");
  if (!container) return;
  container.innerHTML = record ? (ROWS[id] ?? genericRows)(record, ctx) : `<p class="muted-text">${tr("没有数据文件。", "No data file.")}</p>`;
  wireRows(container);
}

/** Toggles of the detail rows and the filter chips of a rows table. */
function wireRows(container) {
  container.addEventListener("click", event => {
    const toggle = event.target.closest("[data-toggle]");
    if (toggle) {
      const row = container.querySelector(`#${toggle.dataset.toggle}`);
      if (row) {
        row.hidden = !row.hidden;
        toggle.setAttribute("aria-expanded", String(!row.hidden));
      }
      return;
    }
    const chip = event.target.closest("[data-filter]");
    if (chip) {
      const value = chip.dataset.filter;
      for (const other of container.querySelectorAll("[data-filter]")) other.classList.toggle("active", other === chip);
      for (const row of container.querySelectorAll("tr[data-group]")) {
        const shown = !value || row.dataset.group === value;
        if (row.classList.contains("sage-detail")) { if (!shown) row.hidden = true; }
        else row.hidden = !shown;
      }
    }
  });
}

function genericRows(record) {
  const keys = [...new Set(record.rows.flatMap(row => Object.keys(row)))];
  const cell = value => (typeof value === "boolean" ? mark(value) : escapeHTML(typeof value === "object" ? JSON.stringify(value) : value));
  return table(keys.map(escapeHTML), record.rows.map(row => `<tr>${keys.map(key => `<td>${cell(row[key])}</td>`).join("")}</tr>`).join(""));
}

const ROWS = {
  "conjecture-8": record => {
    const algebras = groupBy(record.rows, row => row.algebra);
    const Ns = [...new Set(record.rows.map(row => ospShape(row.algebra).N))];
    const total = key => record.rows.filter(row => row[key] === true).length;
    const chips = `<div class="chip-row sage-filters"><button class="chip active" data-filter="">${tr(`全部 ${algebras.size} 个代数`, `All ${algebras.size} algebras`)}</button>${Ns.map(N => `<button class="chip" data-filter="N${N}">${tex(`\\mathfrak{osp}(M|${2 * N})`)}</button>`).join("")}</div>`;
    let index = 0;
    const body = [...algebras].map(([algebra, rows]) => {
      const group = `N${ospShape(algebra).N}`;
      const largest = rows.reduce((a, b) => (b.dim_weight_space > a.dim_weight_space ? b : a));
      const id = `c8-${index++}`;
      const inner = rows.map(row => `
        <tr>
          <td>${tex(row.beta_latex)}</td>
          <td>${tex(polyTeX(row.hyperplane))}</td>
          <td>${row.dim_weight_space}</td>
          <td>${row.equations}</td>
          <td>${row.top_degree}</td>
          <td>${escapeHTML(row.solution_degree)}</td>
          <td>${mark(row.symbol_criterion)}</td>
          <td>${mark(row.even_simple_roots_suffice)}</td>
          <td>${mark(row.exactly_one_on_H)}</td>
          <td>${mark(row.every_lambda)}</td>
          <td>${mark(row.checked_at_points)} ${escapeHTML(row.nullity_off_H.join(","))}</td>
          <td>${seconds(row.seconds)}</td>
        </tr>`).join("");
      return `
        <tr data-group="${group}">
          <td><button class="sage-toggle" data-toggle="${id}" aria-expanded="false">${tex(algebraTeX(algebra))}</button></td>
          <td>${rows.length}</td>
          <td>${largest.dim_weight_space} ${tr("（", "(")}${tex(largest.beta_latex)}${tr("）", ")")}</td>
          <td>${Math.max(...rows.map(row => row.equations))}</td>
          <td>${tally(rows, "symbol_criterion")}</td>
          <td>${tally(rows, "even_simple_roots_suffice")}</td>
          <td>${tally(rows, "exactly_one_on_H")}</td>
          <td>${tally(rows, "every_lambda")}</td>
          <td>${seconds(rows.reduce((sum, row) => sum + row.seconds, 0))}</td>
        </tr>
        <tr class="sage-detail" id="${id}" data-group="${group}" hidden><td colspan="9">
          ${table([tr("根 β", "Root β"), tr("超平面", "Hyperplane"), tr("权空间维数", "Dimension"), tr("方程数", "Equations"), tr("顶次", "Top degree"), tr("解的次数", "Degree of the solution"), tr("符号判据", "Symbol criterion"), tr("只用偶单根", "Even simple roots"), tr("超平面上恰好一维", "One on the hyperplane"), tr("每个 λ", "Every λ"), tr("点上核对（超平面外的零化度）", "Points (nullity off the hyperplane)"), tr("用时", "Time")], inner, "inner")}
        </td></tr>`;
    }).join("");
    return `
      <p class="section-note">${tr(
        `${algebras.size} 个代数、${record.rows.length} 个 (代数, 根)：符号判据 ${total("symbol_criterion")} 个成立，只用偶单根 ${total("even_simple_roots_suffice")} 个，超平面上恰好一维 ${total("exactly_one_on_H")} 个，对每个 \\(\\lambda\\) 的完整结论 ${total("every_lambda")} 个。点代数名展开它的每个根。用时是每个根做完全部检查所用的时间（不含建代数），代数一行是它各根之和。`,
        `${algebras.size} algebras, ${record.rows.length} pairs (algebra, root): the symbol criterion holds in ${total("symbol_criterion")}, with the even simple roots only in ${total("even_simple_roots_suffice")}, exactly one on the hyperplane in ${total("exactly_one_on_H")}, the full statement for every \\(\\lambda\\) in ${total("every_lambda")}. Click an algebra to see each of its roots. A time is that of all the checks of one root (building the algebra not included); the row of an algebra adds up its roots.`).replace(/\\\((.+?)\\\)/g, (_, s) => tex(s))}</p>
      ${chips}
      ${table([tr("代数", "Algebra"), tr("δ+ε 根数", "Roots δ+ε"), tr("最大的权空间（根）", "Largest weight space (root)"), tr("方程数（最多）", "Equations (max)"), tr("符号判据", "Symbol criterion"), tr("只用偶单根", "Even simple roots"), tr("超平面上恰好一维", "One on the hyperplane"), tr("每个 λ", "Every λ"), tr("用时", "Time")], body)}`;
  },

  "llw-formula": record => {
    const part = (rows, gl) => {
      const algebras = groupBy(rows, row => row.algebra);
      const body = [...algebras].map(([algebra, list]) => `
        <tr>
          <td>${tex(algebraTeX(algebra))}</td>
          <td class="sage-roots">${list.map(row => `<span>${tex(rootTeX(row.beta))} <small>(${row.dim_weight_space})</small></span>`).join("")}</td>
          <td>${tally(list, "formula_is_the_singular_vector")}</td>
          <td>${tally(list, "control_off_hyperplane_rejected")}</td>
          ${gl ? `<td>${tally(list, "dim_equals_2^(s+t-2)")}</td>` : ""}
        </tr>`).join("");
      return table([tr("代数", "Algebra"), tr("根（权空间维数）", "Roots (dimension)"), tr("\\(S_{-\\beta}v\\) 张成解空间", "\\(S_{-\\beta}v\\) spans the solutions").replace(/\\\((.+?)\\\)/g, (_, s) => tex(s)), tr("对照被拒", "Control rejected"), ...(gl ? [tex("\\dim=2^{s+t-2}")] : [])], body);
    };
    const gl = record.rows.filter(row => row.algebra.startsWith("gl"));
    const osp = record.rows.filter(row => row.algebra.startsWith("osp"));
    return `
      <h3 class="sage-family">${tr("Theorem 1：", "Theorem 1: ")}${tex("\\mathfrak{gl}(m|n)")} <small>${gl.length}</small></h3>
      ${part(gl, true)}
      <h3 class="sage-family">${tr("Proposition 9：", "Proposition 9: ")}${tex("\\mathfrak{osp}")}${tr("，", ", ")}${tex("\\beta=\\delta_s-\\epsilon_t")} <small>${osp.length}</small></h3>
      ${part(osp, false)}`;
  },

  "example-10": record => {
    const body = record.rows.map(row => `
      <tr${row.monomial_misprinted ? ' class="sage-misprint"' : ""}>
        <td>${row.term}</td>
        <td>${tex(paperWordTeX(row.printed_monomial))}</td>
        <td>${row.monomial_misprinted ? tex(row.monomial_latex) : '<span class="muted-text">—</span>'}</td>
        <td>${tex(row.printed_coefficient_latex)}</td>
        <td>${tex(row.computed_coefficient_latex)}</td>
        <td>${mark(row.equal)}</td>
      </tr>`).join("");
    const generator = value => String(value).replace(/^\('(\w+)', (\d+), (\d+)\)$/, "$1 $2 $3");
    const scalars = Object.entries(record.scalars_paper_vs_generators ?? {}).map(([root, [gen, scalar]]) => `
      <tr><td>${tex(`e_{${rootTeX(root)}}`)}</td><td>${scalar === "1" ? "" : scalar === "-1" ? "−" : escapeHTML(scalar)}<code>${escapeHTML(generator(gen))}</code></td></tr>`).join("");
    const repairs = (record.repairs_that_work ?? []).map(pair => `<li>${tr("第 3 项", "term 3")} → ${tex(paperWordTeX(pair[0]))}${tr("；", "; ")}${tr("第 6 项", "term 6")} → ${tex(paperWordTeX(pair[1]))}</li>`).join("");
    return `
      ${table([tr("项", "Term"), tr("印出的单项式", "Printed monomial"), tr("应为", "Should be"), tr("印出的系数", "Printed coefficient"), tr("算出的系数", "Computed coefficient"), tr("相等", "Equal")], body)}
      <h3 class="sage-family">${tr("能用的改法", "The repairs that work")} <small>${(record.repairs_that_work ?? []).length}</small></h3>
      <ul class="sage-list">${repairs}</ul>
      <p class="section-note">${tr("两种改法只差第 6 项两个因子的次序；\\(2\\epsilon_1\\) 不是根，这两个因子对易，所以改法唯一。", "The two repairs differ only in the order of the two factors of term 6; \\(2\\epsilon_1\\) is not a root, so the two factors commute and the repair is unique.").replace(/\\\((.+?)\\\)/g, (_, s) => tex(s))}</p>
      <h3 class="sage-family">${tr("论文的根向量与 Lean 的生成元", "The paper's root vectors and the Lean generators")}</h3>
      <p class="section-note">${tr("按 §2.4 的矩阵构造的根向量，与 <code>Defs/OSP.lean</code> 的生成元只差 \\(\\pm1\\)：", "The root vectors built from the matrices of §2.4 differ from the generators of <code>Defs/OSP.lean</code> by \\(\\pm1\\) only:").replace(/\\\((.+?)\\\)/g, (_, s) => tex(s))}</p>
      ${table([tr("论文", "Paper"), tr("Lean 生成元", "Lean generator")], scalars, "narrow")}`;
  },

  "singular-vectors": record => table(caseHead(), caseRows(record.rows.map(row => caseById.get(row.id) ?? row))),

  "gl-so-factorisation": record => {
    const body = record.rows.map(row => {
      const big = splitCase(row.case), small = splitCase(row.small);
      const parts = row.A.map(a => `<li>${a.delta_letters_latex ? tex(a.delta_letters_latex) : `<span class="muted-text">${tr("无 δ 因子", "no δ factor")}</span>`}${tr("，", ", ")}${tex(`j=${a.odd_index_j}`)}${tr("：", ": ")}${tex(a.A_latex)}</li>`).join("");
      return `
        <tr>
          <td>${caseCell(big.algebra, big.beta)}</td>
          <td>${caseCell(small.algebra, small.beta)}</td>
          <td>${row.dim} / ${row.dim_small}</td>
          <td>${row.gl_rows}</td>
          <td>${mark(row.factorises)}</td>
          <td><ul class="sage-a">${parts}</ul></td>
        </tr>`;
    }).join("");
    return table([tr("情形", "Case"), tr("对应的 osp(M|2) 情形", "The osp(M|2) case"), tr("维数 / 小的维数", "Dimension / small"), tr("gl 部分的行数", "Rows of the gl part"), tr("分解", "Splits"), tr("\\(A\\)：\\(\\delta\\) 因子、奇因子的 \\(j\\)、系数", "\\(A\\): δ factors, \\(j\\) of the odd factor, value").replace(/\\\((.+?)\\\)/g, (_, s) => tex(s))], body);
  },

  "fbeta-coefficient": record => {
    const GROUPS = [
      ["guessed-from", tr("猜之前看过的", "Looked at before the guess")],
      ["fresh", tr("猜出之后新算的", "Computed after the guess")],
      ["delta-minus-eps", tr("对照：\\(\\beta=\\delta_s-\\epsilon_t\\)", "For comparison: \\(\\beta=\\delta_s-\\epsilon_t\\)")],
    ];
    const groups = groupBy(record.rows, row => row.group);
    return GROUPS.filter(([key]) => groups.has(key)).map(([key, title]) => {
      const rows = groups.get(key);
      const body = rows.map(row => {
        const { algebra, beta } = splitCase(row.case);
        const roots = row.roots.map(root => `<span>${tex(root.gamma_latex)}${root.n > 1 ? ` <small>(${tex(`n=${root.n}`)})</small>` : ""}${tr("：", ": ")}${tex(root.factor_latex)}</span>`).join("");
        return `
          <tr>
            <td>${caseCell(algebra, beta)}</td>
            <td class="sage-roots">${roots}</td>
            <td>${tex(fraction(row.constant))}</td>
            <td>${mark(row.product_matches)}</td>
            <td>${mark(row.constant_rule_holds)}</td>
            <td>${tex(row.computed_latex)}</td>
          </tr>`;
      }).join("");
      return `
        <h3 class="sage-family">${title.replace(/\\\((.+?)\\\)/g, (_, s) => tex(s))} <small>${rows.length}</small></h3>
        ${table([tr("情形", "Case"), tr("参与的 γ：因子", "The γ: factor"), tr("常数 c", "Constant c"), tr("乘积相符", "Product agrees"), tr("常数规则", "Constant rule"), tr("算出的系数", "Computed coefficient")], body)}`;
    }).join("") + `<p class="section-note">${tr("“常数规则”只对 \\(\\delta_s+\\epsilon_t\\) 检查；\\(\\delta_s-\\epsilon_t\\) 的常数是 \\((-1)^{t-1}\\)。", "The “constant rule” is checked for \\(\\delta_s+\\epsilon_t\\) only; for \\(\\delta_s-\\epsilon_t\\) the constant is \\((-1)^{t-1}\\).").replace(/\\\((.+?)\\\)/g, (_, s) => tex(s))}</p>`;
  },
};

// ---------------------------------------------------------------- #/case/<id>

export async function viewCase(app, ctx, id, isCurrent) {
  const entry = caseById.get(id);
  if (!entry) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("未找到案例", "Case not found")}</h1><p>${tr(`没有 id 为 <code>${escapeHTML(id)}</code> 的案例。`, `There is no case with id <code>${escapeHTML(id)}</code>. `)}<a href="#/cases">${tr("回到案例列表", "Back to the cases")}</a></p></div>`;
    return;
  }
  app.innerHTML = `<div class="page narrow"><p class="muted-text">${tr("加载中…", "Loading…")}</p></div>`;
  const data = await loadCase(id);
  if (!isCurrent()) return;
  if (!data) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("没有数据文件", "No data file")}</h1></div>`;
    return;
  }
  const { N, M } = entry;
  const field = (label, html) => `<dt>${label}</dt><dd>${html}</dd>`;
  const statements = [
    ["symbol_criterion", tr("符号判据：对每个 \\(\\lambda\\) 至多一维", "Symbol criterion: at most one dimension for every \\(\\lambda\\)")],
    ["exactly_one_on_H", tr("超平面上每个 \\(\\lambda\\) 恰好一维", "Exactly one dimension at every \\(\\lambda\\) on the hyperplane")],
    ["every_lambda", tr("对每个 \\(\\lambda\\)：一维当且仅当在超平面上，否则为零", "For every \\(\\lambda\\): one dimension if and only if on the hyperplane, zero otherwise")],
  ].map(([key, label]) => `<li>${mark(data.statements[key])} ${ctx.inline(label)}</li>`).join("");
  const blocks = Object.entries(data.symbol_blocks ?? {}).sort(([a], [b]) => Number(a) - Number(b))
    .map(([degree, [columns, rows, rank]]) => `<tr><td>${degree}</td><td>${columns}</td><td>${rows}</td><td>${rank}</td></tr>`).join("");
  const fb = data.f_beta_coefficient;
  const linear = value => (value ? `<span class="mini-state status-p-computed">${tr("一次因子之积", "linear factors")}</span>` : "");
  const terms = data.terms ? table(
    ["#", tr("单项式", "Monomial"), tr("PBW 次数", "PBW degree"), tr("系数", "Coefficient"), ""],
    data.terms.map((term, i) => `<tr><td>${i + 1}</td><td>${tex(term.latex)}</td><td>${term.pbw_degree}</td><td>${tex(term.coefficient.latex)}</td><td>${linear(term.coefficient.linear_factors_only)}</td></tr>`).join(""),
  ) : `<p class="section-note">${tr(`这个案例有 ${data.n_terms} 项，超过 60 项，数据只给摘要：其中 ${data.n_linear_factor_coefficients} 项的系数是一次因子之积；\\(f_\\beta\\) 那一项的系数见上。`, `This case has ${data.n_terms} terms, more than 60, so the data give a summary only: ${data.n_linear_factor_coefficients} of the coefficients are products of linear factors; the coefficient of \\(f_\\beta\\) is above.`).replace(/\\\((.+?)\\\)/g, (_, s) => tex(s))}</p>`;
  const family = cases.filter(other => other.plus === entry.plus && other.N === entry.N && other.id !== id);
  const note = caseNote(id);
  const related = experiments.filter(other => ["singular-vectors", entry.plus ? "conjecture-8" : "llw-formula", ...(entry.plus ? ["fbeta-coefficient"] : [])].includes(other.id));
  app.innerHTML = `
    <div class="page concept-layout">
      <article class="article">
        <div class="crumbs"><a href="#/">${tr("总览", "Home")}</a> › <a href="#/cases">${tr("案例", "Cases")}</a></div>
        <header class="concept-head sage-head">
          <h1>${tex(data.algebra_latex)}${tr("，", ", ")}${tex(`\\beta=${data.beta_latex}`)}</h1>
          <div class="concept-en"><code>${escapeHTML(id)}</code></div>
          <div class="badges">${outcomeBadge("confirmed")}<span class="badge kind">${entry.plus ? tex("\\delta_s+\\epsilon_t") : tr(`${tex("\\delta_s-\\epsilon_t")}（对照）`, `${tex("\\delta_s-\\epsilon_t")} (comparison)`)}</span></div>
          <p class="lead">${tr(`权空间 ${data.weight_space_dim} 维，${data.n_terms} 项；奇异向量按单根向量单项式的系数为 1 归一。`, `Weight space of dimension ${data.weight_space_dim}, ${data.n_terms} terms; the singular vector is normalized so that the monomial in the simple root vectors has coefficient 1.`)} <a href="#/cases">${tr("记号", "Notation")}</a></p>
        </header>
        ${note ? `<div class="prose sage-note">${ctx.block(note)}</div>` : ""}
        <section class="comp-card sage-card">
          <dl>
            ${field(tr("代数", "Algebra"), `${tex(data.algebra_latex)}${tr("，", ", ")}${tex(`N=${N}`)}${tr("，", ", ")}${tex(`\\lfloor M/2\\rfloor=${Math.floor(M / 2)}`)}`)}
            ${field("\\(\\rho\\)".replace(/\\\((.+?)\\\)/g, (_, s) => tex(s)), tex(`\\rho=${weightTeX(data.rho_latex, N)}`))}
            ${field(tr("单根", "Simple roots"), data.simple_roots_latex.map(root => tex(root)).join(tr("，", ", ")))}
            ${field(tr("超平面", "Hyperplane"), `${tex(data.hyperplane.latex)} <span class="muted-text">${tr("自由变量", "free variables")} ${tex(data.free_variables.map(polyTeX).join(","))}</span>`)}
            ${field(tr("规模", "Size"), tr(`权空间 ${data.weight_space_dim} 维，方程 ${data.equations} 个，顶次 ${data.top_degree}`, `weight space of dimension ${data.weight_space_dim}, ${data.equations} equations, top degree ${data.top_degree}`))}
            ${field(tr("结论", "Statements"), `<ul class="sage-list">${statements}</ul>`)}
            ${field(tex("f_\\beta"), `${tex(fb.latex)} ${linear(fb.linear_factors_only)}${entry.plus ? ` <a href="#/exp/fbeta-coefficient">${tr("猜测 C1", "conjecture C1")}</a>` : ""}`)}
          </dl>
        </section>
        <h2 id="case-terms">${tr("逐项", "Term by term")} <small>${data.n_terms}</small></h2>
        ${terms}
        <h2 id="case-pbw">${tr("PBW 次序", "PBW order")} <small>${data.pbw_order.length}</small></h2>
        <p class="sage-pbw">${data.pbw_order.map(letter => `<span class="${letter.odd ? "sage-odd" : ""}" title="${escapeHTML(letter.name)}">${tex(letter.latex)}</span>`).join("")}</p>
        <p class="section-note">${tr("单项式里的负根向量按这个次序排：偶的在前，奇的（加框）在后；每个单项式恰有一个奇因子。", "The negative root vectors of a monomial come in this order: the even ones first, the odd ones (framed) last; each monomial has exactly one odd factor.")}</p>
        <h2 id="case-symbols">${tr("符号块", "Symbol blocks")}</h2>
        ${table([tr("次数", "Degree"), tr("列数", "Columns"), tr("行数", "Rows"), tr("秩", "Rank")], blocks, "narrow")}
        <p class="section-note">${tr("顶次以下每一块的秩等于列数（单射），顶次只有一列：这就是符号判据。", "Below the top degree each block has rank equal to its number of columns (injective), and the top degree has a single column: this is the symbol criterion.")}</p>
      </article>
      <aside class="aside">
        <section class="panel">
          <h4>${tr("相关概念", "Related concepts")}</h4>
          <div class="chips">${caseConcepts(entry).map(concept => ctx.conceptLink(concept)).join("")}</div>
        </section>
        <section class="panel">
          <h4>${tr("实验", "Experiments")}</h4>
          <ul class="exp-mini">${related.map(other => `<li><a href="#/exp/${other.id}">${ctx.inline(other.title)}</a>${outcomeMini(other.outcome)}</li>`).join("")}</ul>
        </section>
        ${family.length ? `<section class="panel"><h4>${tr("同一族的案例", "Cases of the same family")} <small>${family.length}</small></h4><ul class="exp-mini">${family.map(other => `<li><a href="#/case/${other.id}">${tex(caseTeX(other.algebra, other.beta))}</a> <small>${other.weight_space_dim}</small></li>`).join("")}</ul></section>` : ""}
      </aside>
    </div>`;
}

/** The document title of #/exp/<id> or #/case/<id> (TeX removed). */
export function sageTitle(name, id) {
  const GREEK = { delta: "δ", epsilon: "ε", beta: "β", gamma: "γ", lambda: "λ", rho: "ρ" };
  const plain = text => String(text ?? "").replace(/\\\(|\\\)/g, "").replace(/\\mathfrak\{(\w+)\}/g, "$1").replace(/\\([a-z]+)/g, (word, name) => GREEK[name] ?? word).replace(/[{}\\]/g, "");
  if (name === "exp") return experimentById.has(id) ? plain(experimentById.get(id).title) : null;
  if (name === "case") return caseById.has(id) ? `${caseById.get(id).algebra}, ${plain(rootTeX(caseById.get(id).beta))}` : null;
  return null;
}

// ---------------------------------------------------------------- panels elsewhere

/** The panel of a concept page: its SageMath experiments and cases. */
export function sagePanel(conceptId, ctx) {
  const list = experimentsByConcept.get(conceptId) ?? [];
  const related = casesByConcept.get(conceptId) ?? [];
  if (!list.length && !related.length) return "";
  const caseLinks = related.length <= 3
    ? related.map(entry => `<li><a href="#/case/${entry.id}">${tex(caseTeX(entry.algebra, entry.beta))}</a></li>`).join("")
    : `<li><a href="#/cases">${tr(`${related.length} 个案例的逐项数据`, `The data of ${related.length} cases`)}</a></li>`;
  return `
        <section class="panel">
          <h4>${tr("SageMath 实验", "SageMath experiments")} <small>${list.length}</small></h4>
          <ul class="exp-mini">${list.map(entry => `<li><a href="#/exp/${entry.id}">${ctx.inline(entry.title)}</a>${outcomeMini(entry.outcome)}</li>`).join("")}${caseLinks}</ul>
        </section>`;
}

/** The SageMath experiments that continue a computed check (a field of its card), or "". */
export function computationFollowUps(computationId, ctx) {
  const list = experimentsByComputation.get(computationId) ?? [];
  return list.map(entry => `<a href="#/exp/${entry.id}">${ctx.inline(entry.title)}</a>${outcomeMini(entry.outcome)}`).join("<br>");
}

/** For the paper reader and the search: the experiments by id. */
export { experimentById, experiments };
