// The worked examples of the chain-sum formula (#/worked, #/worked/<id>): six small cases written
// out as W(λ) = … = c₀·v and compared with the singular vector that SageMath finds directly. The
// data are in content/worked/ (made in the project directory by scripts/worked/{chain_side,
// sage_side,render}.py and copied unchanged; content/worked/README.md lists the fields); the site's
// texts are in content/worked.yaml and content/en/worked.yaml. Everything is COMPUTED, not proved.
// The full working of an example is loaded on demand.
//
// The exceptional types (D(2,1;α), G(3), F(4)) follow as examples 7–11, with a page of their own
// shape (a product of shifted Casimir elements, chains or pairs of chains, W = c·v), and the table of
// all 43 odd positive roots. Their data are read from computations/exceptional/site/ (made there by
// computations/exceptional/worked.py; its README.md lists the fields), not copied.
import katex from "katex";
import yaml from "js-yaml";

import experiment from "../content/worked/experiment.json";
import exampleIndex from "../content/worked/index.json";
import exceptionalExperiment from "../computations/exceptional/site/experiment.json";
import exceptionalIndex from "../computations/exceptional/site/index.json";
import textSource from "../content/worked.yaml?raw";
import englishSource from "../content/en/worked.yaml?raw";
import { lang, tr } from "./i18n.js";
import { escapeHTML } from "./markdown.js";

const detailModules = import.meta.glob(["../content/worked/*.json", "!../content/worked/index.json", "!../content/worked/experiment.json"]);
const exceptionalModules = import.meta.glob(["../computations/exceptional/site/*.json", "!../computations/exceptional/site/index.json", "!../computations/exceptional/site/experiment.json"]);
const texts = yaml.load(textSource) ?? {};
const english = yaml.load(englishSource) ?? {};
const meta = new Map(exampleIndex.map(entry => [entry.id, entry]));
const exceptionalMeta = new Map(exceptionalIndex.map(entry => [entry.id, entry]));
/** A text of content/worked.yaml, or its English version from content/en/worked.yaml. */
const localized = (group, id, key, fallback) => (lang === "en" ? english[group]?.[id]?.[key] ?? fallback : fallback);

const ospExamples = (texts.examples ?? []).filter(entry => meta.has(entry.id)).map((entry, index) => ({
  ...meta.get(entry.id),
  kind: "osp",
  number: index + 1,
  get note() { return localized("examples", entry.id, "note", entry.note); },
  get extras() { return localized("examples", entry.id, "extras", entry.extras ?? []); },
}));
const exceptionalExamples = (texts.exceptional ?? []).filter(entry => exceptionalMeta.has(entry.id)).map((entry, index) => ({
  ...exceptionalMeta.get(entry.id),
  kind: "exceptional",
  number: ospExamples.length + index + 1,
  case: entry.case,
  algebra: entry.algebra,
  borel_latex: entry.borel_latex ?? "",
  get note() { return localized("exceptional", entry.id, "note", entry.note); },
  get extras() { return localized("exceptional", entry.id, "extras", entry.extras ?? []); },
  get coordinates() { return localized("exceptional", entry.id, "coordinates", entry.coordinates); },
  get status() { return localized("exceptional", entry.id, "status", entry.status); },
}));
/** The cases of the table of all odd positive roots, in the order of content/worked.yaml. */
const exceptionalCases = (texts.cases ?? []).map(entry => ({ ...entry, get label() { return lang === "en" ? english.cases?.[entry.id]?.label ?? entry.label : entry.label; } }));

/** The examples in the order of content/worked.yaml, numbered from 1: osp first, then the exceptional types. */
export const workedExamples = [...ospExamples, ...exceptionalExamples];
const exampleById = new Map(workedExamples.map(entry => [entry.id, entry]));
export const workedExperiment = experiment;

const loaded = new Map();
function loadExample(entry) {
  if (!loaded.has(entry.id)) {
    const loader = entry.kind === "exceptional"
      ? exceptionalModules[`../computations/exceptional/site/${entry.id}.json`]
      : detailModules[`../content/worked/${entry.id}.json`];
    loaded.set(entry.id, loader ? loader().then(module => module.default) : Promise.resolve(null));
  }
  return loaded.get(entry.id);
}

const tex = (source, display = false) =>
  katex.renderToString(String(source ?? ""), { throwOnError: false, strict: "ignore", displayMode: display, output: "html" });
/** Plain text with formulas in \( \): the text escaped, the formulas typeset. */
const mt = text => String(text ?? "").split(/(\\\([\s\S]*?\\\))/).map(part => (part.startsWith("\\(") ? tex(part.slice(2, -2)) : escapeHTML(part))).join("");
const computedBadge = () => `<span class="badge status status-computed" title="${escapeHTML(tr("精确计算的演示，不是证明", "A demonstration by exact computation, not a proof"))}">${escapeHTML(tr("算出来的", "Computed"))}</span>`;
const mark = value => (value === true
  ? `<span class="sage-ok" title="${tr("成立", "holds")}">✓</span>`
  : value === false ? `<span class="sage-no" title="${tr("不成立", "fails")}">✗</span>` : '<span class="muted-text">—</span>');
const table = (head, body, cls = "") => `<div class="sage-scroll"><table class="sage-table worked-table ${cls}"><thead><tr>${head.map(cell => `<th>${cell}</th>`).join("")}</tr></thead><tbody>${body}</tbody></table></div>`;
const caseTeX = entry => `${entry.algebra_latex}${entry.borel_latex ?? ""},\\ \\beta=${entry.beta_latex}`;
const title = entry => tr(`例 ${entry.number}：`, `Example ${entry.number}: `) + tex(caseTeX(entry));

/** "c·w" with c a coefficient written in LaTeX ("1", "-1", "-(2 b_{1} + 1)", …) and w a word. */
function scaled(coefficient, word) {
  const c = String(coefficient).trim();
  if (c === "1") return word;
  if (c === "-1") return `-${word}`;
  return `${c}\\,${word}`;
}
/** A vector of numbers as text "(1, −5, 10)", which can wrap (a long one typeset as a formula cannot). */
const vec = values => `<span class="worked-vec">(${values.map(value => escapeHTML(String(value).replace(/^-/, "−"))).join(", ")})</span>`;
/** λ written (a_N, …, a_1 | b_1, …, b_M) from its list of coordinates, N read off the algebra. */
function lambdaTeX(algebra, values) {
  const n = Number(/\|(\d+)\)/.exec(algebra)?.[1] ?? 0) / 2;
  return `(${values.slice(0, n).join(", ")} \\mid ${values.slice(n).join(", ")})`;
}

/** A coefficient times a word, the coefficient bracketed when it is a sum. */
function times(coefficient, word) {
  const c = String(coefficient).trim();
  if (c === "1") return word;
  if (c === "-1") return `-${word}`;
  return /[+-]/.test(c.replace(/^-/, "")) ? `(${c})\\,${word}` : `${c}\\,${word}`;
}
/** A sum of terms as lines of an aligned display: the first after `lead`, the others indented. */
const sumLines = (terms, lead, label = "") => terms.map((term, index) => (index === 0
  ? `${lead} ${term}${label ? `\\qquad ${label}` : ""}`
  : `&\\quad ${/^-/.test(term.trim()) ? term : `+ ${term}`}`)).join("\\\\\n");

// The rows of computations/exceptional/site/experiment.json, by case, and the two roots of degree 3
// of F(4) (iii), which are decided by minors and Gröbner bases instead.
const exceptionalRows = new Map();
for (const row of exceptionalExperiment.rows ?? []) {
  if (!exceptionalRows.has(row.case)) exceptionalRows.set(row.case, []);
  exceptionalRows.get(row.case).push(row);
}
const degreeThree = new Map((exceptionalExperiment.f4_iii_degree3 ?? []).map(record => [record.beta_latex, record]));
const degreeThreeHolds = record => Boolean(record?.ideal_of_minors_is_unit && record?.full_minors_divisible_by_h && record?.off_H_full_rank_certified);
const exampleOfRow = row => exceptionalExamples.find(entry => entry.case === row.case && entry.beta_latex === row.beta_latex);

/** The table of the five exceptional examples, and the table of all odd positive roots. */
function exceptionalSection(inline) {
  const examples = exceptionalExamples.map(entry => `
      <tr>
        <td class="col-num">${entry.number}</td>
        <td><a href="#/worked/${entry.id}">${tex(caseTeX(entry))}</a></td>
        <td class="col-num">${entry.chains}</td>
        <td class="col-num">${entry.weight_space_dim}</td>
        <td>${tex(entry.c_latex)}</td>
        <td class="col-num">${mark(entry.agree)}</td>
        <td>${entry.extras.length ? entry.extras.map(line => inline(line)).join("<br>") : '<span class="muted-text">—</span>'}</td>
      </tr>`).join("");
  const total = (exceptionalExperiment.rows ?? []).length;
  const dash = '<span class="muted-text">—</span>';
  const body = exceptionalCases.map(item => {
    const rows = exceptionalRows.get(item.id) ?? [];
    const head = `<tr class="worked-group"><th colspan="9">${inline(item.label)}${tr("；单根 ", "; simple roots ")}${tex(item.simple_roots_latex)} <small>${rows.length}</small></th></tr>`;
    return head + rows.map(row => {
      const three = degreeThree.get(row.beta_latex);
      const every = row.every_lambda_statement ?? (row.case === "F4-iii" && three ? degreeThreeHolds(three) : null);
      const example = exampleOfRow(row);
      const beta = example ? `<a href="#/worked/${example.id}" title="${escapeHTML(tr(`例 ${example.number}`, `Example ${example.number}`))}">${tex(row.beta_latex)}</a>` : tex(row.beta_latex);
      const c = row.c_latex == null ? dash
        : `${tex(row.c_latex)}${row.K != null ? `<br><span class="muted-text">${tex(`K=${row.K}`)}${tr("；", "; ")}${tex("c=0")}${tr(" 上 ", ": ")}${tex("\\partial_\\beta W=K(\\bar\\beta,\\bar\\beta)\\,v")} ${mark(row.derivative_check)}</span>` : ""}`;
      return `<tr>
        <td>${beta}</td>
        <td class="col-num">${row.degree}</td>
        <td class="col-num">${row.weight_space_dim}</td>
        <td class="col-num">${row.chains ?? dash}</td>
        <td class="col-num">${mark(every)}${three && row.case === "F4-iii" ? "*" : ""}</td>
        <td class="col-num">${row.point_kernel_dim} / ${row.off_H_kernel_dim}</td>
        <td class="col-num">${mark(row.casimir_equals_chains)}</td>
        <td>${c}</td>
        <td class="col-num">${mark(row.W_equals_c_v)}</td>
      </tr>`;
    }).join("");
  }).join("");
  const threes = [...degreeThree.values()].map(record => `<li>${tex(`\\beta=${record.beta_latex}`)}${mt(tr(
    `：权空间 ${record.words} 维，${record.equations} 个方程，超平面上一般的秩 ${record.generic_rank}（零化度 ${record.generic_nullity_on_H}）。用了 ${record.minors_used} 个 \\((n-1)\\) 阶子式，它们生成单位理想（Gröbner 基是 \\(\\{1\\}\\)）`,
    `: a weight space of dimension ${record.words}, ${record.equations} equations, generic rank ${record.generic_rank} on the hyperplane (nullity ${record.generic_nullity_on_H}). ${record.minors_used} minors of order \\(n-1\\) are used; they generate the unit ideal (the Gröbner basis is \\(\\{1\\}\\))`))} ${mark(record.ideal_of_minors_is_unit)}${mt(tr(
    `，所以超平面上每一点秩都是 \\(n-1\\)；超平面之外，用到的 ${record.full_minors_used} 个 \\(n\\) 阶子式都是 \\(h\\cdot q\\)，这些 \\(q\\) 生成单位理想，所以秩是 \\(n\\)`,
    `, so the rank is \\(n-1\\) at every point of the hyperplane; off it, the ${record.full_minors_used} minors of order \\(n\\) used are all of the form \\(h\\cdot q\\), and these \\(q\\) generate the unit ideal, so the rank is \\(n\\)`))} ${mark(record.full_minors_divisible_by_h && record.off_H_full_rank_certified)}${tr("。", ".")}</li>`).join("");
  return `
    <section class="comp-list" id="worked-exceptional">
      <h2 class="group-title">${computedBadge()} ${tr("例外型的五个例子", "Five examples for the exceptional types")} <small>${exceptionalExamples.length}</small></h2>
      <p class="section-note">${mt(tr("“链”是链（两个单理想时是链对）的条数；\\(c=[W:m_0]\\)，按这里的归一化（见上文）；“一致”指 Casimir 乘积等于链和，并且等于 \\(c\\,v\\)。点代数进入逐步的演算。",
        "“Chains” is the number of chains (pairs of chains when there are two simple ideals); \\(c=[W:m_0]\\) in the normalisation used here (see above); “agree” means that the Casimir product equals the chain sum and equals \\(c\\,v\\). Click an algebra for the step-by-step working."))}</p>
      ${table([tr("例", "Example"), tr("代数与根", "Algebra and root"), tr("链", "Chains"), tr("权空间维数", "Weight space"), tex("c"), tr("一致", "Agree"), tr("另外", "Also")], examples, "worked-list")}
    </section>
    <section class="comp-list" id="worked-exceptional-roots">
      <h2 class="group-title">${computedBadge()} ${tr("例外型的全部奇正根", "Every odd positive root of the exceptional types")} <small>${total}</small></h2>
      <p class="section-note">${mt(tr("每行一个奇正根 \\(\\beta\\)，\\(\\lambda\\) 取符号参数。“次数”是 \\(\\beta\\) 里奇单根的系数；“每个 \\(\\lambda\\)”指对每个 \\(\\lambda\\)，超平面上奇异向量恰好一维、超平面之外为零；“具体的点”是超平面上一个整权与超平面外一个整权上核的维数；“Casimir = 链和”与 \\(W=c\\,v\\) 都是作为 \\(\\lambda\\) 的多项式相等。\\(F(4)\\) (iii) 没有公式，只有直接求解。链接的根有逐步的演算。",
        "One odd positive root \\(\\beta\\) per row, with \\(\\lambda\\) symbolic. “Degree” is the coefficient of the odd simple root in \\(\\beta\\); “every \\(\\lambda\\)” means that for every \\(\\lambda\\) the singular vectors form exactly a line on the hyperplane and are zero off it; “at a point” gives the kernel dimensions at one integral weight on the hyperplane and one off it; “Casimir = chains” and \\(W=c\\,v\\) are equalities of polynomials in \\(\\lambda\\). \\(F(4)\\) (iii) has no formula, only the direct solution. The linked roots have a step-by-step working."))}</p>
      ${table([tex("\\beta"), tr("次数", "Degree"), tr("权空间维数", "Weight space"), tr("链", "Chains"), mt(tr("每个 \\(\\lambda\\)", "Every \\(\\lambda\\)")), tr("具体的点：超平面上 / 外", "At a point: on / off the hyperplane"), tr("Casimir = 链和", "Casimir = chains"), tex("c"), tex("W=c\\,v")], body, "worked-roots")}
      <p class="section-note">${mt(tr("* \\(F(4)\\) (iii) 里次数为 3 的两个根没有 \\(m_0\\)（奇单根要出现三次），符号判据给不出“至多一维”，改为直接判定每个 \\(\\lambda\\) 上的秩（\\(h=2(\\lambda+\\rho,\\beta)-(\\beta,\\beta)\\)，\\(n\\) 是权空间的维数）：",
        "* The two roots of degree 3 in \\(F(4)\\) (iii) have no \\(m_0\\) (the odd simple root would occur three times), so the symbol criterion does not give “at most a line”; instead the rank is decided at every \\(\\lambda\\) (\\(h=2(\\lambda+\\rho,\\beta)-(\\beta,\\beta)\\), and \\(n\\) is the dimension of the weight space):"))}</p>
      <ul class="worked-list section-note">${threes}</ul>
      <p class="section-note">${tr("这些是算出来的，不是证明；", "These are computed, not proved; ")}${mt(tr("\\(F(4)\\) (iii) 也是如此，那里证明的方法不适用。数据：", "so is \\(F(4)\\) (iii), where the method of proof does not apply. Data: "))}<code>computations/exceptional/site/experiment.json</code>${tr(`，生成于 ${escapeHTML(String(exceptionalExperiment.generated_at ?? "").slice(0, 10))}。`, `, generated on ${escapeHTML(String(exceptionalExperiment.generated_at ?? "").slice(0, 10))}.`)}</p>
    </section>`;
}

/** The tables of the examples on #/worked. */
export function workedSection(inline) {
  const rows = ospExamples.map(entry => `
      <tr>
        <td class="col-num">${entry.number}</td>
        <td><a href="#/worked/${entry.id}">${tex(caseTeX(entry))}</a></td>
        <td class="col-num">${entry.chains}（${entry.nonzero_chains}）</td>
        <td class="col-num">${entry.weight_space_dim}</td>
        <td>${tex(entry.c0_latex)}</td>
        <td class="col-num">${mark(entry.agree)}</td>
        <td>${entry.extras.length ? entry.extras.map(line => inline(line)).join("<br>") : '<span class="muted-text">—</span>'}</td>
      </tr>`).join("");
  return `
    <section class="comp-list" id="worked-examples">
      <h2 class="group-title">${computedBadge()} ${tr("osp 的六个例子", "Six examples for osp")} <small>${ospExamples.length}</small></h2>
      <p class="section-note">${mt(tr("“链”是子集 \\((I,J)\\) 的个数，括号里是非零的条数；“一致”见上文。点代数进入逐步的演算。", "“Chains” is the number of subsets \\((I,J)\\), with the non-zero ones in brackets; for “agree” see above. Click an algebra for the step-by-step working."))}</p>
      ${table([tr("例", "Example"), tr("代数与根", "Algebra and root"), tr("链（非零）", "Chains (non-zero)"), tr("权空间维数", "Weight space"), tex("c_0"), tr("一致", "Agree"), tr("另外", "Also")], rows, "worked-list")}
      <p class="section-note">${tr("数据：", "Data: ")}<code>content/worked/</code>${tr(`，生成于 ${escapeHTML(String(experiment.generated_at ?? "").slice(0, 10))}，`, `, generated on ${escapeHTML(String(experiment.generated_at ?? "").slice(0, 10))}, `)}${escapeHTML(experiment.software?.sage_library ?? "")}${tr("。", ".")}</p>
    </section>
    ${exceptionalSection(inline)}`;
}

/** Headings of #/worked for its outline, after those of the guide. */
export const workedHeadings = () => [
  { id: "worked-examples", text: tr("osp 的六个例子", "Six examples for osp") },
  { id: "worked-exceptional", text: tr("例外型的五个例子", "Five examples for the exceptional types") },
  { id: "worked-exceptional-roots", text: tr("例外型的全部奇正根", "Every odd positive root of the exceptional types") },
];

/** The aside of an example page: its outline, the other examples, related concepts. */
const asideHTML = (sections, id, ctx, concepts) => `
      <aside class="aside">
        <section class="panel">
          <h4>${tr("本页目录", "On this page")}</h4>
          <ol class="toc">${sections.map(item => `<li><button data-scroll="${item.id}">${escapeHTML(item.text)}</button></li>`).join("")}</ol>
        </section>
        <section class="panel">
          <h4>${tr("其他例子", "Other examples")}</h4>
          <ul class="exp-mini">${workedExamples.filter(other => other.id !== id).map(other => `<li><a href="#/worked/${other.id}">${title(other)}</a></li>`).join("")}</ul>
        </section>
        <section class="panel">
          <h4>${tr("相关概念", "Related concepts")}</h4>
          <div class="chips">${concepts.map(concept => ctx.conceptLink(concept)).join("")}</div>
        </section>
      </aside>`;

/** The page of one example (#/worked/<id>). `ctx` gives `inline`, `leanBadge`, `conceptLink`. */
export async function viewWorkedExample(app, ctx, id, isCurrent) {
  const entry = exampleById.get(id);
  if (!entry) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("未找到这个例子", "Example not found")}</h1><p><a href="#/worked">${tr("回到公式演算", "Back to the worked examples")}</a></p></div>`;
    return;
  }
  app.innerHTML = `<div class="page narrow"><p class="muted-text">${tr("加载中…", "Loading…")}</p></div>`;
  const data = await loadExample(entry);
  if (!isCurrent()) return;
  if (!data) {
    const file = entry.kind === "exceptional" ? `computations/exceptional/site/${id}.json` : `content/worked/${id}.json`;
    app.innerHTML = `<div class="page narrow"><h1>${tr("数据缺失", "Data missing")}</h1><p><code>${escapeHTML(file)}</code></p></div>`;
    return;
  }
  if (entry.kind === "exceptional") { viewExceptionalExample(app, ctx, entry, data); return; }
  const sections = [];
  const section = (key, heading, html) => { sections.push({ id: `worked-${key}`, text: heading }); return `<section class="worked-section"><h2 id="worked-${key}">${escapeHTML(heading)}</h2>${html}</section>`; };
  const s = data.setup;

  // (i) The data of the formula.
  const setupHTML = `
    <p>${tr("起点", "Start")} ${tex(`i_0=${s.i0_latex}`)}，${tex(`j_0=${s.j0_latex}`)}${tr("，", ", ")}${tex("f_\\beta=F(i_0,j_0)")}${tr("。", ".")}</p>
    ${table([tex("x\\in R"), tex("A(x)")], s.R.length ? s.R.map(row => `<tr><td>${tex(row.vector_latex)}</td><td>${tex(row.A_latex)}</td></tr>`).join("") : `<tr><td colspan="2">${tex("R=\\emptyset")}</td></tr>`, "worked-narrow")}
    ${table([tex("k\\in C"), tex("B(k)")], s.C.length ? s.C.map(row => `<tr><td>${tex(row.vector_latex)}</td><td>${tex(row.B_latex)}</td></tr>`).join("") : `<tr><td colspan="2">${tex("C=\\emptyset")}</td></tr>`, "worked-narrow")}
    <p>${tr("超平面", "The hyperplane")} ${tex("2(\\lambda+\\rho,\\beta)=(\\beta,\\beta)")}${tr("：", ": ")}${tex(s.hyperplane_latex)}${tr("（", " (")}${tex(`\\rho=${s.rho_latex}`)}${tr("）。", ").")}</p>
    <p>${tr("负根向量的 PBW 次序：", "PBW order of the negative root vectors: ")}${s.pbw_order_latex.map(item => tex(item)).join(tr("，", ", "))}${tr("。", ".")}</p>
    <p>${mt(tr("用到的字母（\\(F(x,y)\\) 写成生成元，\\(f_\\gamma\\) 是权为 \\(-\\gamma\\) 的生成元）：", "The letters used (\\(F(x,y)\\) written as a generator, \\(f_\\gamma\\) the generator of weight \\(-\\gamma\\)):"))}</p>
    ${table([tex("F(x,y)"), tr("生成元", "Generator")], s.letters.map(row => `<tr><td>${tex(row.F_latex)}</td><td>${tex(row.equals_latex)}</td></tr>`).join(""), "worked-narrow")}`;

  // (ii) The chains, one per subset (I, J).
  const derivative = data.chains.some(chain => chain.dcoefficient_latex);
  const chainRows = data.chains.map(chain => {
    const value = chain.zero
      ? `${tex("0")}${chain.zero_letter_latex ? `${tr("：", ": ")}${tex(`${chain.zero_letter_latex}=0`)}` : ""}`
      : tex(scaled(chain.scalar, chain.monomial_latex));
    return `<tr${chain.zero ? ' class="worked-zero"' : ""}>
      <td>${tex(chain.I_latex)}</td><td>${tex(chain.J_latex)}</td>
      <td>${tex(chain.coefficient_symbolic_latex || "1")}${chain.coefficient_symbolic_latex ? `<br><span class="muted-text">${tex(`=${chain.coefficient_latex}`)}</span>` : ""}</td>
      <td>${tex(chain.product_latex)}</td><td>${value}</td>
      ${derivative ? `<td>${chain.dcoefficient_latex ? tex(chain.dcoefficient_latex) : '<span class="muted-text">—</span>'}</td>` : ""}
    </tr>`;
  }).join("");
  const nonzero = data.chains.filter(chain => !chain.zero);
  const chainsHTML = `
    <p>${tr(`共 ${data.chains.length} 条，非零 ${nonzero.length} 条。系数是没有走到的位置上的一次式之积；字母为零的链整条为零。`, `${data.chains.length} chains, ${nonzero.length} of them non-zero. The coefficient is the product of the linear forms at the positions not visited; a chain with a zero letter vanishes.`)}</p>
    ${table([tex("I"), tex("J"), tr("系数", "Coefficient"), tr("根向量之积", "Product of root vectors"), tr("写成生成元", "As generators"), ...(derivative ? [tr("导数公式里的系数", "Coefficient in the derivative")] : [])], chainRows, "worked-chains")}`;

  // (iii) Reordering into PBW normal form.
  const pbwHTML = `
    <ul class="worked-list">${nonzero.map(chain => {
      const same = chain.monomial_latex === chain.normal_form_latex;
      const brackets = (chain.brackets_latex ?? []).map(item => tex(item)).join(tr("；", "; "));
      return `<li>${tex(`${chain.monomial_latex}=${chain.normal_form_latex}`)}${same ? `<span class="muted-text">${tr("（已经是 PBW 序）", " (already in PBW order)")}</span>` : ""}${brackets ? `<br><span class="muted-text">${tr("用到的超括号：", "Superbrackets used: ")}</span>${brackets}` : ""}</li>`;
    }).join("")}</ul>`;

  // (iv) The chain of equalities.
  const eq = data.equation_chain;
  // `label` is TeX put after the first term of a block.
  const block = (terms, label) => terms.map((term, index) => (index === 0
    ? `&= ${term}${label ? `\\qquad ${label}` : ""}`
    : `&\\quad ${/^-/.test(term.trim()) ? term : `+ ${term}`}`)).join("\\\\\n");
  const lines = [
    // The definition already reads "W(\\lambda) = …"; its first "=" becomes the alignment point.
    String(eq.definition_latex).replace("=", "&="),
    block(eq.chains_latex, `\\text{${tr("（非零的链）", "(the non-zero chains)")}}`),
    block(eq.root_vectors_latex, `\\text{${tr("（代入一次式与字母）", "(linear forms and letters substituted)")}}`),
    block(eq.pbw_latex, `\\text{${tr("（PBW，任意 ", "(PBW, any ")}}\\lambda\\text{${tr("）", ")")}}`),
    block(eq.on_H_latex, `(${s.hyperplane_latex})`).replace(/^&= /, "&\\overset{H}{=} "),
    // c₀ times v_Sage, one term per line inside the bracket.
    eq.v_sage_latex.map((term, index) => `${index === 0 ? `&= (${eq.c0_latex})\\cdot\\big(` : `&\\qquad ${/^-/.test(term.trim()) ? "" : "+ "}`}${term}${index === eq.v_sage_latex.length - 1 ? `\\big) = (${eq.c0_latex})\\, v_{\\mathrm{Sage}}.` : ""}`).join("\\\\\n"),
  ];
  const equationHTML = `<div class="worked-eq">${tex(`\\begin{aligned}${lines.join("\\\\\n")}\\end{aligned}`, true)}</div>
    <p class="muted-text">${mt(tr("任意 \\(\\lambda\\) 时 ", "For any \\(\\lambda\\), "))}${tex(`[W:m_0]=${data.c0_full_latex}`)}${tr("；", "; ")}${tex(`m_0=${data.direct.m0_latex}`)}${tr("。", ".")}</p>`;

  // (v) The direct solution.
  const d = data.direct;
  const vTerms = d.v.map(term => scaled(term.coefficient_latex, `${term.word_latex}\\,v_\\lambda`));
  const vLines = vTerms.map((term, index) => `${index === 0 ? "v_{\\mathrm{Sage}} &= " : `&\\quad ${/^-/.test(term.trim()) ? "" : "+ "}`}${term}${index === vTerms.length - 1 ? "." : ""}`).join("\\\\\n");
  const vByWord = new Map(d.v.map(term => [term.word_latex, term.coefficient_latex]));
  const p = data.point;
  const directHTML = `
    <p>${mt(tr(`权空间 \\(M(\\lambda)_{\\lambda-\\beta}\\) 的维数是 ${d.weight_space_dim}，方程（单根向量作用后的坐标）${d.equations} 个；${d.symbol_criterion ? "符号判据成立（所以每个 \\(\\lambda\\) 上解至多一维）" : "符号判据不成立"}。在超平面上把 \\(\\lambda\\) 当符号参数，按 PBW 次数自上而下精确解出，归一化 \\([v:m_0]=1\\)：`,
      `The weight space \\(M(\\lambda)_{\\lambda-\\beta}\\) has dimension ${d.weight_space_dim}, with ${d.equations} equations (the coordinates after applying the simple root vectors); ${d.symbol_criterion ? "the symbol criterion holds (so for each \\(\\lambda\\) the solutions form at most a line)" : "the symbol criterion fails"}. With \\(\\lambda\\) a symbolic parameter on the hyperplane, solved exactly from the top PBW degree down and normalised to \\([v:m_0]=1\\):`))}</p>
    <div class="worked-eq">${tex(`\\begin{aligned}${vLines}\\end{aligned}`, true)}</div>
    <p>${tr("PBW 坐标逐个对比：", "PBW coordinates side by side:")}</p>
    ${table([tr("单项式", "Monomial"), mt(tr("\\(W\\)，任意 \\(\\lambda\\)", "\\(W\\), any \\(\\lambda\\)")), mt(tr("\\(W\\)，超平面上", "\\(W\\), on the hyperplane")), tex("v_{\\mathrm{Sage}}")],
      data.W.map(row => `<tr><td>${tex(row.word_latex)}</td><td>${tex(row.full_latex)}</td><td>${tex(row.on_H_latex)}</td><td>${tex(vByWord.get(row.word_latex) ?? "0")}</td></tr>`).join(""), "worked-coords")}
    ${p ? `<p>${tr("具体的权 ", "At the weight ")}${tex(`\\lambda=${p.lambda_latex}`)}${mt(tr(`（在超平面上）：${p.matrix_size.join("×")} 的有理矩阵的核是 ${p.kernel_dim} 维的，核向量（\\(m_0\\) 坐标归一化为 1）是 `, ` (on the hyperplane), the kernel of the ${p.matrix_size.join("×")} rational matrix has dimension ${p.kernel_dim}; the kernel vector (with \\(m_0\\)-coordinate 1) is `))}${vec(p.kernel_vector)}${mt(tr("；同一点上 \\(W(\\lambda)\\) 的坐标是 ", "; at the same point the coordinates of \\(W(\\lambda)\\) are "))}${vec(p.W)}${tr("，", ", ")}${tex(`c_0(\\lambda)=${p.c0}`)} ${mark(p.W_equals_c0_times_kernel)}${tr("。离开超平面（", ". Off the hyperplane (")}${tex(`\\lambda=${lambdaTeX(data.algebra, p.off_H_lambda)}`)}${tr(`）解空间的维数是 ${p.off_H_nullity}。`, `) the space of solutions has dimension ${p.off_H_nullity}.`)}</p>` : ""}`;

  // (vi) The conclusion.
  const c = data.comparison;
  const conclusionHTML = `
    <ul class="worked-list">
      <li>${mark(c.W_equals_c0_times_v_on_H)} ${tr("在超平面上 ", "On the hyperplane ")}${tex(`W=c_0\\,v_{\\mathrm{Sage}}`)}${tr("，", ", ")}${tex(`c_0=${data.c0_latex}`)}${tr("，逐个 PBW 坐标作为多项式相等。", ", coordinate by coordinate as polynomials.")}</li>
      <li>${mark(c.same_basis)} ${tr("两边的 PBW 基逐个根向量相同（矩阵相同、次序相同）。", "The PBW bases of the two sides are the same, root vector by root vector (same matrices, same order).")}</li>
      <li>${mark(c.hyperplane_agrees)} ${tr("超平面方程两边各自得出，一致。", "The equations of the hyperplane, obtained separately, agree.")}</li>
      ${p ? `<li>${mark(p.W_equals_c0_times_kernel)} ${mt(tr("具体的权上 \\(W(\\lambda)\\) 是核向量的 \\(c_0(\\lambda)\\) 倍。", "At the concrete weight \\(W(\\lambda)\\) is \\(c_0(\\lambda)\\) times the kernel vector."))}</li>` : ""}
    </ul>
    <p>${tr("这些是算出来的，不是证明。Lean 里认证过的一般结论（目标名见 ", "These are computed, not proved. The general statements certified in Lean (target names as in ")}<code>lean/STATUS.md</code>${tr("）：", "):")}</p>
    <p class="worked-targets">${(data.lean_targets ?? []).map(name => `<code>${escapeHTML(name)}</code> ${ctx.leanBadge(name)}`).join(tr("　", " · "))}</p>`;

  // Extras: the slice l_t = 0, Example 10, formula (7). Built when the body is assembled, so that the
  // outline lists them after (vi).
  const extras = () => {
  let extrasHTML = "";
  if (data.slice) {
    const sl = data.slice;
    const sp = sl.point;
    extrasHTML += section("slice", tr("在 l_t = 0 上：沿 β 的导数", "On l_t = 0: the derivative along β"), `
      <p>${tex(`l_t=${sl.l_t.latex}`)}${mt(tr("；超平面与 \\(l_t=0\\) 的交是 ", "; the hyperplane meets \\(l_t=0\\) in "))}${tex(sl.slice_latex)}${tr("。在那里 ", ". There ")}${tex("W=0")} ${mark(sl.W_on_slice_zero)}${mt(tr("，而沿 \\(\\beta\\) 的导数 \\(\\partial_\\beta W\\) 在 \\(m_0\\) 上的系数是 ", ", and the derivative \\(\\partial_\\beta W\\) along \\(\\beta\\) has coefficient "))}${tex(sl.dW_m0)}${mt(tr("，", " on \\(m_0\\); "))}${tex(`\\partial_\\beta W=${sl.dW_m0}\\,v`)} ${mark(sl.dW_equals_c_times_v)}${tr("（逐项）：", " (term by term):")}</p>
      ${table([tr("单项式", "Monomial"), mt(tr("\\(\\partial_\\beta W\\)，任意 \\(\\lambda\\)", "\\(\\partial_\\beta W\\), any \\(\\lambda\\)")), mt(tr("\\(\\partial_\\beta W\\)，在交上", "\\(\\partial_\\beta W\\), on the intersection")), mt(tr("\\(v\\)，在交上", "\\(v\\), on the intersection"))],
        sl.terms.map(term => `<tr><td>${tex(term.latex)}</td><td>${tex(term.dW_full.latex)}</td><td>${tex(term.dW_on_slice.latex)}</td><td>${tex(term.v_on_slice.latex)}</td></tr>`).join(""), "worked-coords")}
      ${sp ? `<p>${tr("具体的权 ", "At the weight ")}${tex(`\\lambda=${lambdaTeX(data.algebra, sp.lambda)}`)}${tr(`：核是 ${sp.kernel_dim} 维的，`, `: the kernel has dimension ${sp.kernel_dim}, `)}${tex("W(\\lambda)=")}${vec(sp.W)}${tr("，", ", ")}${tex("\\partial_\\beta W(\\lambda)=")}${vec(sp.dW)}${tr("，是核向量 ", ", a multiple of the kernel vector ")}${vec(sp.kernel_vector)}${tr(" 的倍数 ", " ")}${mark(sp.dW_equals_c_times_kernel)}${tr("。", ".")}</p>` : ""}
      <p class="muted-text">${mt(tr("一般的结论（\\(l_t=0\\) 上导数是奇异向量并且张成）已在 Lean 里认证，见 ", "The general statement (on \\(l_t=0\\) the derivative is a singular vector and spans) is certified in Lean; see "))}${ctx.conceptLink("chain-formula")}${tr("。", ".")}</p>`);
  }
  if (data.example10) {
    const e = data.example10;
    const rows = e.rows.map(row => `<tr${row.misprinted_in_paper ? ' class="worked-fixed"' : ""}>
      <td class="col-num">${row.term}${row.misprinted_in_paper ? tr("（改过）", " (corrected)") : ""}</td><td>${tex(row.monomial_latex)}</td>
      <td>${tex(row.printed.latex)}</td><td>${tex(row.sage.latex)}</td><td>${tex(row.formula.latex)}</td><td class="col-num">${mark(row.all_equal)}</td></tr>`).join("");
    extrasHTML += section("example10", tr("与 LLW 的 Example 10 对比", "Against Example 10 of LLW"), `
      <p>${mt(tr("论文的 15 个单项式（第 3、6 项按", "On the paper's 15 monomials (terms 3 and 6 corrected as in "))}<a href="#/errata">${tr("勘误", "the errata")}</a>${mt(tr("改正）上，把 SageMath 的解与公式的 \\(W\\) 都写出来，各自按第 1 项系数为 1 归一化；公式的 \\(W\\) 在这组单项式上第 1 项的系数是 ", "), the SageMath solution and the formula's \\(W\\) are both written out, each normalised so that term 1 has coefficient 1; on these monomials the first coefficient of the formula's \\(W\\) is "))}${tex(`\\kappa=${e.kappa_formula.latex}`)}${tr("。", ".")}</p>
      ${table([tr("项", "Term"), tr("单项式（论文记号）", "Monomial (paper's notation)"), tr("LLW 印出的", "Printed by LLW"), "SageMath", mt(tr("公式 \\(W/\\kappa\\)", "Formula \\(W/\\kappa\\)")), tr("相等", "Equal")], rows, "worked-ex10")}
      <p>${mark(e.all_equal)} ${tr("15 个系数三方全部相等。", "All 15 coefficients agree three ways.")}</p>`);
  }
  if (data.llw7) {
    const l = data.llw7, lf = data.llw7_full;
    extrasHTML += section("llw7", tr("与 LLW 的公式 (7) 对比", "Against formula (7) of LLW"), `
      <p>${mt(tr("在超平面上，公式 (7) 给出的向量 \\(S_{-\\beta}v_\\lambda\\) 在 \\(m_0\\) 上的系数是 ", "On the hyperplane the vector \\(S_{-\\beta}v_\\lambda\\) of formula (7) has coefficient "))}${tex(l.m0_coefficient.latex)}${mt(tr("，并且 ", " on \\(m_0\\), and "))}${tex(`S_{-\\beta}v_\\lambda=${l.m0_coefficient.latex === "1" ? "" : l.m0_coefficient.latex + "\\,"}v_{\\mathrm{Sage}}`)} ${mark(l.equals_sc_times_v)}${tr("。", ".")}</p>
      ${lf ? `<p>${mt(tr("对任意的 \\(\\lambda\\)（不只在超平面上），\\(W\\) 与 \\(S_{-\\beta}v_\\lambda\\) 的 PBW 坐标逐个相等 ", "For every \\(\\lambda\\) (not only on the hyperplane), the PBW coordinates of \\(W\\) and \\(S_{-\\beta}v_\\lambda\\) are equal one by one "))}${mark(lf.S_equals_W_for_all_lambda)}${tr("。这是算出来的观察，没有证明；两者作为链的和并不逐项相同。", ". This is a computed observation, not proved; the two are not the same sum of chains term by term.")}</p>
      ${table([tr("单项式", "Monomial"), tex("W"), tex("S_{-\\beta}v_\\lambda")], lf.terms.map(term => `<tr><td>${tex(term.latex)}</td><td>${tex(term.W_full.latex)}</td><td>${tex(term.S_full.latex)}</td></tr>`).join(""), "worked-coords")}` : ""}`);
  }

  return extrasHTML;
  };

  const reproduceHTML = `<p>${tr("在项目目录 ", "In the project directory ")}<code>projects/11-17-odd-singular-vector-formalization/</code>${tr("：", ":")}</p><pre class="worked-code"><code>${(data.reproduce ?? []).map(escapeHTML).join("\n")}</code></pre>
    <p class="muted-text">${tr("数据：", "Data: ")}<code>content/worked/${escapeHTML(id)}.json</code></p>`;

  const body = [
    section("setup", tr("(i) 公式的数据", "(i) The data of the formula"), setupHTML),
    section("chains", tr("(ii) 链", "(ii) The chains"), chainsHTML),
    section("pbw", tr("(iii) 重排成 PBW 正规形式", "(iii) Reordering into PBW normal form"), pbwHTML),
    section("equation", tr("(iv) 等式链", "(iv) The chain of equalities"), equationHTML),
    section("direct", tr("(v) 直接求解（SageMath，另一套程序）", "(v) The direct solution (SageMath, a separate program)"), directHTML),
    section("conclusion", tr("(vi) 结论", "(vi) Conclusion"), conclusionHTML),
    extras(),
    section("reproduce", tr("复现", "Reproducing"), reproduceHTML),
  ].join("");
  app.innerHTML = `
    <div class="page concept-layout">
      <article class="article">
        <div class="crumbs"><a href="#/">${tr("总览", "Home")}</a> › <a href="#/worked">${tr("公式演算", "Worked examples")}</a></div>
        <header class="concept-head sage-head">
          <h1>${title(entry)}</h1>
          <div class="concept-en"><code>${escapeHTML(id)}</code></div>
          <div class="badges">${computedBadge()}<span class="badge kind">SageMath</span></div>
          <p class="lead">${ctx.inline(entry.note)}</p>
          <p class="muted-text">${mt(tr("链和公式 \\(W\\) 代入这个例子，逐步算到 \\(c_0\\,v\\)，再与 SageMath 直接解出的 \\(v_{\\mathrm{Sage}}\\) 对比。全部是精确计算的演示，不是证明。", "The chain-sum formula \\(W\\) substituted into this example and computed step by step down to \\(c_0\\,v\\), then compared with the \\(v_{\\mathrm{Sage}}\\) that SageMath solves for directly. All of it is a demonstration by exact computation, not a proof."))}</p>
        </header>
        <div class="prose worked-body">${body}</div>
      </article>
      ${asideHTML(sections, id, ctx, ["chain-formula", "conjecture-8", "proposition-9", "example-10", "osp"])}
    </div>`;
}

/** The page of one exceptional example: W = ∏(Ω_i − c_i) f_β v = Σ chains = PBW form = c·v. */
function viewExceptionalExample(app, ctx, entry, data) {
  const id = entry.id;
  const sections = [];
  const section = (key, heading, html) => { sections.push({ id: `worked-${key}`, text: heading }); return `<section class="worked-section"><h2 id="worked-${key}">${escapeHTML(heading)}</h2>${html}</section>`; };
  const s = data.setup;
  const two = (s.g0_ideals_latex ?? []).length > 1;
  const ideal = i => `\\mathfrak s_{${i + 1}}`;

  // (i) The data of the formula.
  const idealRows = s.g0_ideals_latex.map((roots, i) => `<tr><td>${tex(ideal(i))}</td><td>${roots.map(root => tex(root)).join(tr("，", ", "))}</td><td>${tex(`c_{${i + 1}}(\\mu)=${s.casimir_values_latex[i]}`)}</td><td>${(s.U_i_latex[i] ?? []).map(weight => tex(weight)).join(tr("，", ", "))}</td></tr>`).join("");
  const setupHTML = `
    <p>${tr("Borel 的单根（第一个是奇单根 ", "Simple roots of the Borel subalgebra (the first is the odd simple root ")}${tex("\\alpha_*")}${tr("）：", "): ")}${tex(data.borel_simple_roots_latex.join(",\\ "))}${tr("。", ".")}</p>
    <p class="muted-text">${ctx.inline(entry.coordinates)}</p>
    <p>${mt(tr("\\([\\mathfrak g_0,\\mathfrak g_0]\\) 的单理想 \\(\\mathfrak s_i\\)，它们的正根，\\(\\Omega_i\\) 在最高权向量上的值 \\(c_i(\\mu)\\)（\\(\\mu\\) 的坐标也记作 \\(l_j\\)），以及 \\(U_i(-\\beta)\\)：\\(\\mathfrak g_{-1}\\) 里使 \\(\\mu+\\beta\\) 是 \\(\\mathfrak s_i\\) 的正根之和的权 \\(\\mu\\)：",
      "The simple ideals \\(\\mathfrak s_i\\) of \\([\\mathfrak g_0,\\mathfrak g_0]\\), their positive roots, the value \\(c_i(\\mu)\\) of \\(\\Omega_i\\) on a highest weight vector (the coordinates of \\(\\mu\\) are also written \\(l_j\\)), and \\(U_i(-\\beta)\\), the weights \\(\\mu\\) of \\(\\mathfrak g_{-1}\\) with \\(\\mu+\\beta\\) a sum of positive roots of \\(\\mathfrak s_i\\):"))}</p>
    ${table([tex("\\mathfrak s_i"), tr("正根", "Positive roots"), tex("c_i(\\mu)"), tex("U_i(-\\beta)")], idealRows, "worked-coords")}
    <p>${mt(tr("\\(\\mathfrak g_{-1}\\) 的权：", "The weights of \\(\\mathfrak g_{-1}\\): "))}${s.g_minus1_weights_latex.map(weight => tex(weight)).join(tr("，", ", "))}${tr("。", ".")}</p>
    <p>${tr("超平面 ", "The hyperplane ")}${tex("2(\\lambda+\\rho,\\beta)=(\\beta,\\beta)")}${tr("（差一个非零因子）：", " (up to a non-zero factor): ")}${tex(s.hyperplane_latex)}${tr("。", ".")}</p>
    <p>${mt(tr(`权空间 \\(M(\\lambda)_{\\lambda-\\beta}\\) 的维数是 ${s.weight_space_dim}，PBW 基（偶的根向量在前，同奇偶的按高度、再按权，所以 \\(\\mathfrak g_{-1}\\) 的字母在最后）：`,
      `The weight space \\(M(\\lambda)_{\\lambda-\\beta}\\) has dimension ${s.weight_space_dim}; its PBW basis (even root vectors first, then by height and by weight, so the letters of \\(\\mathfrak g_{-1}\\) come last):`))}</p>
    <p class="worked-targets">${s.pbw_words_latex.map(word => tex(word)).join(tr("　", " · "))}</p>
    <p>${tex(`m_0=${s.m0_latex}`)}${mt(tr(`是单根向量之积；Casimir 乘积有 ${s.casimir_factors} 个因子。`, ` is the product of the simple root vectors; the Casimir product has ${s.casimir_factors} factors.`))}</p>`;

  // (ii) The chains (pairs of chains when there are two simple ideals).
  const partTeX = (part, withIdeal) => {
    const path = part.weights_latex.map((weight, j) => (j === 0 ? weight : `\\xrightarrow{${part.steps_latex[j - 1]}} ${weight}`)).join(" ");
    return `${withIdeal ? `${ideal(part.ideal)}:\\ ` : ""}${path}`;
  };
  const skippedHTML = part => (part.skipped_latex.length
    ? part.skipped_latex.map((weight, j) => tex(`${weight}\\ \\mapsto\\ ${part.factors_latex[j]}`)).join("<br>")
    : '<span class="muted-text">—</span>');
  const chainRows = data.chains.map((chain, n) => `<tr>
      <td class="col-num">${n + 1}</td>
      <td>${chain.parts.map(part => tex(partTeX(part, two))).join("<br>")}</td>
      <td>${chain.parts.map(part => `${two ? `${tex(ideal(part.ideal))}${tr("：", ": ")}` : ""}${skippedHTML(part)}`).join("<br>")}</td>
      <td>${tex(chain.coefficient_latex)}<br><span class="muted-text">${chain.parts.map(part => tex(`N=${part.N}`)).join(tr("，", ", "))}</span></td>
      <td>${tex(chain.monomial_latex)}</td>
      <td>${tex(chain.normal_form.map((term, j) => { const t = times(term.coefficient_latex, term.word_latex); return j === 0 || /^-/.test(t) ? t : `+ ${t}`; }).join(" "))}</td>
    </tr>`).join("");
  const chainsHTML = `
    <p>${mt(tr(`共 ${data.chains.length} ${two ? "对链（每个单理想一条）" : "条链"}。链从 \\(-\\beta=\\mu_0\\) 出发，每一步加上 \\(\\mathfrak s_i\\) 的一个正根 \\(\\alpha_j\\)；系数是 \\(2^aN\\) 乘以没有走到的 \\(U_i(-\\beta)\\) 里每个权 \\(\\mu\\) 的一次式 \\(c_i(\\lambda-\\beta)-c_i(\\lambda+\\mu)\\)，其中 \\([e_\\alpha,f_\\mu]=N_{\\alpha,\\mu}f_{\\mu+\\alpha}\\)；单项式里的 \\(e_{-\\alpha}\\) 是对 \\(\\mathfrak g_{-1}\\) 上的迹型与基向量 \\(e_\\alpha\\) 对偶的元素。`,
      `${data.chains.length} ${two ? "pairs of chains (one chain for each simple ideal)" : "chains"}. A chain starts at \\(-\\beta=\\mu_0\\) and adds a positive root \\(\\alpha_j\\) of \\(\\mathfrak s_i\\) at each step; the coefficient is \\(2^aN\\) times the linear forms \\(c_i(\\lambda-\\beta)-c_i(\\lambda+\\mu)\\) for the weights \\(\\mu\\) of \\(U_i(-\\beta)\\) that are not visited, where \\([e_\\alpha,f_\\mu]=N_{\\alpha,\\mu}f_{\\mu+\\alpha}\\); in the monomial, \\(e_{-\\alpha}\\) is dual to the basis vector \\(e_\\alpha\\) for the trace form on \\(\\mathfrak g_{-1}\\).`))}</p>
    ${table(["#", tr("链", "Chain"), mt(tr("没有走到的权 \\(\\mapsto\\) 一次式", "Weights not visited \\(\\mapsto\\) linear form")), tr("系数", "Coefficient"), tr("单项式", "Monomial"), tr("PBW 正规形式", "PBW normal form")], chainRows, "worked-chains")}`;

  // (iii) The chain of equalities.
  const eq = data.equation_chain;
  const wTerms = data.W.map(term => `${times(term.coefficient_latex, term.word_latex)}\\,v_\\lambda`);
  const c = eq.c_latex;
  const lines = [
    String(eq.casimir_latex).replace("=", "&="),
    sumLines(eq.chains_latex, "&=", `\\text{${tr("（链）", "(chains)")}}`),
    sumLines(wTerms, "&=", `\\text{${tr("（PBW）", "(PBW)")}}`),
    `&= ${c === "1" ? "" : `\\big(${c}\\big)\\,`}v.`,
  ];
  const equationHTML = `<div class="worked-eq">${tex(`\\begin{aligned}${lines.join("\\\\\n")}\\end{aligned}`, true)}</div>
    <p class="muted-text">${mt(tr("这是对每个 \\(\\lambda\\) 的多项式恒等式；\\(v\\) 是下一节直接解出的向量，\\([v:m_0]=1\\)，所以 \\(c=[W:m_0]\\)。",
      "These are identities of polynomials in \\(\\lambda\\); \\(v\\) is the vector solved for directly in the next section, with \\([v:m_0]=1\\), so \\(c=[W:m_0]\\)."))}</p>`;

  // (iv) The direct solution.
  const d = data.direct;
  const vTerms = d.v.map(term => `${times(term.coefficient_latex, term.word_latex)}\\,v_\\lambda`);
  const vByWord = new Map(d.v.map(term => [term.word_latex, term.coefficient_latex]));
  const p = data.point;
  const lambdaVec = values => vec(values);
  const directHTML = `
    <p>${mt(tr(`在权空间上解“每个单根向量作用为零”的方程组，\\(\\lambda\\) 取符号参数。符号判据 ${d.inv_symbol_criterion ? "成立" : "不成立"}（所以 \\(\\mathfrak g_0\\) 的单根向量零化的向量在每个 \\(\\lambda\\) 上至多一维）`,
      `The system “every simple root vector acts by zero” on the weight space, with \\(\\lambda\\) symbolic. The symbol criterion ${d.inv_symbol_criterion ? "holds" : "fails"} (so the vectors annihilated by the simple root vectors of \\(\\mathfrak g_0\\) form at most a line for each \\(\\lambda\\))`))} ${mark(d.inv_symbol_criterion)}${mt(tr("；从 PBW 次数最高处往下用常数主元消去，得到系数是 \\(\\lambda\\) 的多项式的 \\(v\\)，\\([v:m_0]=1\\)：",
      "; elimination with constant pivots from the top PBW degree down gives \\(v\\) with coefficients polynomial in \\(\\lambda\\) and \\([v:m_0]=1\\):"))}</p>
    <div class="worked-eq">${tex(`\\begin{aligned}${sumLines(vTerms, "v &=")}.\\end{aligned}`, true)}</div>
    <p>${mt(tr("奇单根向量 \\(e_*\\) 作用在 \\(v\\) 上是 \\(h(\\lambda)\\,u(\\lambda)\\)，\\(h=2(\\lambda+\\rho,\\beta)-(\\beta,\\beta)\\)，\\(u\\) 有非零的常数坐标。所以对每个 \\(\\lambda\\)：超平面上奇异向量恰好是 \\(\\mathbb C\\,v\\)，超平面之外为零",
      "The odd simple root vector \\(e_*\\) acts on \\(v\\) as \\(h(\\lambda)\\,u(\\lambda)\\), with \\(h=2(\\lambda+\\rho,\\beta)-(\\beta,\\beta)\\) and \\(u\\) having a non-zero constant coordinate. So for every \\(\\lambda\\): on the hyperplane the singular vectors are exactly \\(\\mathbb C\\,v\\), and off it they are zero"))} ${mark(d.every_lambda_statement)}${tr("。", ".")}</p>
    <p>${tr("PBW 坐标逐个对比：", "PBW coordinates side by side:")}</p>
    ${table([tr("单项式", "Monomial"), tex("W"), tex("v")], data.W.map(row => `<tr><td>${tex(row.word_latex)}</td><td>${tex(row.coefficient_latex)}</td><td>${tex(vByWord.get(row.word_latex) ?? "0")}</td></tr>`).join(""), "worked-coords")}
    ${p ? `<p>${tr("具体的整权 ", "At the integral weight ")}${tex("\\lambda=")}${lambdaVec(p.lambda)}${p.alpha ? `${tr("，", ", ")}${tex(`\\alpha=${p.alpha}`)}` : ""}${mt(tr(`（在超平面上）：${p.matrix_size.join("×")} 的有理矩阵的核是 ${p.kernel_dim} 维的；离开超平面（`, ` (on the hyperplane), the kernel of the ${p.matrix_size.join("×")} rational matrix has dimension ${p.kernel_dim}; off the hyperplane (`))}${tex("\\lambda=")}${lambdaVec(p.off_H_lambda)}${tr(`）核是 ${p.off_H_kernel_dim} 维的。`, `) it has dimension ${p.off_H_kernel_dim}.`)}</p>` : ""}`;

  // (v) The conclusion.
  const cmp = data.comparison;
  const sp = data.special;
  const conclusionHTML = `
    <ul class="worked-list">
      <li>${mark(cmp.casimir_equals_chains)} ${tr("Casimir 乘积等于链和，作为 ", "The Casimir product equals the chain sum, as polynomials in ")}${tex("\\lambda")}${tr(" 的多项式。", ".")}</li>
      <li>${mark(cmp.W_equals_c_v)} ${tex(`W=c\\,v`)}${tr("，", ", ")}${tex(`c=${cmp.c_latex}`)}${mt(cmp.c_constant ? tr("，是非零常数，所以 \\(W\\) 处处不为零。", ", a non-zero constant, so \\(W\\) vanishes nowhere.") : tr("，不是常数。", ", not a constant."))}</li>
      ${sp ? `
      <li>${mark(sp.c_is_K_times_form)} ${tex(`c=K\\,(\\lambda+\\rho_{\\mathfrak{so}(7)},\\bar\\beta)`)}${tr("，", ", ")}${tex(`K=${sp.K}`)}${mt(tr("（形式取 \\((\\epsilon_i,\\epsilon_j)=\\delta_{ij}\\)）；", " (for the form \\((\\epsilon_i,\\epsilon_j)=\\delta_{ij}\\)); "))}${tex(`(\\bar\\beta,\\bar\\beta)=${String(sp.beta_bar_norm).replace(/^(\d+)\/(\d+)$/, "\\tfrac{$1}{$2}")}`)}${tr("。", ".")}</li>
      <li>${mark(sp.W_zero_where_c_zero)} ${mt(tr("在 \\(c=0\\) 上 \\(W=0\\)。", "On \\(c=0\\), \\(W=0\\)."))}</li>
      <li>${mark(sp.derivative_equals_K_norm_v)} ${mt(tr("在那里沿 \\(\\beta\\) 的导数 \\(\\partial_\\beta W=K(\\bar\\beta,\\bar\\beta)\\,v\\ne0\\)，所以它张成奇异向量的空间。", "There the derivative along \\(\\beta\\) is \\(\\partial_\\beta W=K(\\bar\\beta,\\bar\\beta)\\,v\\ne0\\), so it spans the space of singular vectors."))}</li>` : ""}
      ${p ? `<li>${mark(p.kernel_dim === 1 && p.off_H_kernel_dim === 0)} ${tr(`具体的点上：超平面上核 ${p.kernel_dim} 维，超平面外 ${p.off_H_kernel_dim} 维。`, `At the concrete points: kernel of dimension ${p.kernel_dim} on the hyperplane, ${p.off_H_kernel_dim} off it.`)}</li>` : ""}
    </ul>
    <p class="muted-text">${mt(tr("归一化：\\(\\Omega_i\\) 是对 \\(\\mathfrak g_{-1}\\) 上的迹型的 Casimir 元，根向量是 Lean 定义里的基向量，所以这里的 \\(c\\)、\\(K\\) 与纸面证明里的值差一个非零常数倍；检验的命题（\\(c\\) 是非零常数；\\(c\\) 是 \\((\\lambda+\\rho_{\\mathfrak{so}(7)},\\bar\\beta)\\) 的倍数；导数的公式）与归一化无关。",
      "Normalisation: \\(\\Omega_i\\) is the Casimir element for the trace form on \\(\\mathfrak g_{-1}\\), and the root vectors are the basis vectors of the Lean definitions, so \\(c\\) and \\(K\\) here differ from the values on paper by non-zero constant factors; the statements tested (\\(c\\) a non-zero constant; \\(c\\) a multiple of \\((\\lambda+\\rho_{\\mathfrak{so}(7)},\\bar\\beta)\\); the formula for the derivative) do not depend on the normalisation."))}</p>
    <p>${tr("这些是算出来的，不是证明。", "These are computed, not proved. ")}${ctx.inline(entry.status)}</p>`;

  const reproduceHTML = `<p>${tr("在仓库根目录（SageMath 作为库，passagemath；环境见 ", "From the root of the repository (SageMath as a library, passagemath; for the environment see ")}<code>computations/exceptional/README.md</code>${tr("）：", "):")}</p><pre class="worked-code"><code>${(data.reproduce ?? []).map(escapeHTML).join("\n")}</code></pre>
    <p class="muted-text">${tr("数据：", "Data: ")}<code>computations/exceptional/site/${escapeHTML(id)}.json</code></p>`;

  const body = [
    section("setup", tr("(i) 公式的数据", "(i) The data of the formula"), setupHTML),
    section("chains", tr(two ? "(ii) 链对" : "(ii) 链", two ? "(ii) The pairs of chains" : "(ii) The chains"), chainsHTML),
    section("equation", tr("(iii) 等式链", "(iii) The chain of equalities"), equationHTML),
    section("direct", tr("(iv) 直接求解", "(iv) The direct solution"), directHTML),
    section("conclusion", tr("(v) 结论", "(v) Conclusion"), conclusionHTML),
    section("reproduce", tr("复现", "Reproducing"), reproduceHTML),
  ].join("");
  app.innerHTML = `
    <div class="page concept-layout">
      <article class="article">
        <div class="crumbs"><a href="#/">${tr("总览", "Home")}</a> › <a href="#/worked">${tr("公式演算", "Worked examples")}</a></div>
        <header class="concept-head sage-head">
          <h1>${title(entry)}</h1>
          <div class="concept-en"><code>${escapeHTML(id)}</code></div>
          <div class="badges">${computedBadge()}<span class="badge kind">SageMath</span></div>
          <p class="lead">${ctx.inline(entry.note)}</p>
          <p class="muted-text">${mt(tr("把移位 Casimir 元之积 \\(W=\\prod_i\\prod_\\mu(\\Omega_i-c_i(\\lambda+\\mu))\\,f_\\beta v_\\lambda\\) 代入这个例子，写成链的和、再写成 PBW 形式，算到 \\(c\\,v\\)，与直接解方程组得到的 \\(v\\) 对比。链和在 \\(\\mathfrak g_0\\) 上就是经典的降算子公式，这里用于 \\(\\mathfrak g_{-1}\\)。全部是精确计算的演示（SageMath，\\(\\lambda\\) 取符号参数），不是证明。",
            "The product of shifted Casimir elements \\(W=\\prod_i\\prod_\\mu(\\Omega_i-c_i(\\lambda+\\mu))\\,f_\\beta v_\\lambda\\) substituted into this example, written as a sum over chains and then in PBW form, computed down to \\(c\\,v\\), and compared with the \\(v\\) found by solving the linear system directly. The chain sum is the classical lowering-operator formula of \\(\\mathfrak g_0\\), applied to \\(\\mathfrak g_{-1}\\). All of it is a demonstration by exact computation (SageMath, \\(\\lambda\\) symbolic), not a proof."))}</p>
        </header>
        <div class="prose worked-body">${body}</div>
      </article>
      ${asideHTML(sections, id, ctx, ["conjecture-8", "borel-subalgebras", "superalgebra-classification", "chain-formula", "singular-vector"])}
    </div>`;
}
