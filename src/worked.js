// The worked examples of the chain-sum formula (#/worked, #/worked/<id>): six small cases written
// out as W(λ) = … = c₀·v and compared with the singular vector that SageMath finds directly. The
// data are in content/worked/ (made in the project directory by scripts/worked/{chain_side,
// sage_side,render}.py and copied unchanged; content/worked/README.md lists the fields); the site's
// texts are in content/worked.yaml and content/en/worked.yaml. Everything is COMPUTED, not proved.
// The full working of an example is loaded on demand.
import katex from "katex";
import yaml from "js-yaml";

import experiment from "../content/worked/experiment.json";
import exampleIndex from "../content/worked/index.json";
import textSource from "../content/worked.yaml?raw";
import englishSource from "../content/en/worked.yaml?raw";
import { lang, tr } from "./i18n.js";
import { escapeHTML } from "./markdown.js";

const detailModules = import.meta.glob(["../content/worked/*.json", "!../content/worked/index.json", "!../content/worked/experiment.json"]);
const texts = yaml.load(textSource) ?? {};
const english = yaml.load(englishSource) ?? {};
const meta = new Map(exampleIndex.map(entry => [entry.id, entry]));

/** The examples in the order of content/worked.yaml, numbered from 1. */
export const workedExamples = (texts.examples ?? []).filter(entry => meta.has(entry.id)).map((entry, index) => ({
  ...meta.get(entry.id),
  number: index + 1,
  get note() { return lang === "en" ? english.examples?.[entry.id]?.note ?? entry.note : entry.note; },
  get extras() { return lang === "en" ? english.examples?.[entry.id]?.extras ?? entry.extras ?? [] : entry.extras ?? []; },
}));
const exampleById = new Map(workedExamples.map(entry => [entry.id, entry]));
export const workedExperiment = experiment;

const loaded = new Map();
function loadExample(id) {
  if (!loaded.has(id)) {
    const loader = detailModules[`../content/worked/${id}.json`];
    loaded.set(id, loader ? loader().then(module => module.default) : Promise.resolve(null));
  }
  return loaded.get(id);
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
const caseTeX = entry => `${entry.algebra_latex},\\ \\beta=${entry.beta_latex}`;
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

/** The table of the examples on #/worked. */
export function workedSection(inline) {
  const rows = workedExamples.map(entry => `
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
      <h2 class="group-title">${computedBadge()} ${tr("六个例子", "The six examples")} <small>${workedExamples.length}</small></h2>
      <p class="section-note">${mt(tr("“链”是子集 \\((I,J)\\) 的个数，括号里是非零的条数；“一致”见上文。点代数进入逐步的演算。", "“Chains” is the number of subsets \\((I,J)\\), with the non-zero ones in brackets; for “agree” see above. Click an algebra for the step-by-step working."))}</p>
      ${table([tr("例", "Example"), tr("代数与根", "Algebra and root"), tr("链（非零）", "Chains (non-zero)"), tr("权空间维数", "Weight space"), tex("c_0"), tr("一致", "Agree"), tr("另外", "Also")], rows, "worked-list")}
      <p class="section-note">${tr("数据：", "Data: ")}<code>content/worked/</code>${tr(`，生成于 ${escapeHTML(String(experiment.generated_at ?? "").slice(0, 10))}，`, `, generated on ${escapeHTML(String(experiment.generated_at ?? "").slice(0, 10))}, `)}${escapeHTML(experiment.software?.sage_library ?? "")}${tr("。", ".")}</p>
    </section>`;
}

/** Headings of #/worked for its outline, after those of the guide. */
export const workedHeadings = () => [{ id: "worked-examples", text: tr("六个例子", "The six examples") }];

/** The page of one example (#/worked/<id>). `ctx` gives `inline`, `leanBadge`, `conceptLink`. */
export async function viewWorkedExample(app, ctx, id, isCurrent) {
  const entry = exampleById.get(id);
  if (!entry) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("未找到这个例子", "Example not found")}</h1><p><a href="#/worked">${tr("回到公式演算", "Back to the worked examples")}</a></p></div>`;
    return;
  }
  app.innerHTML = `<div class="page narrow"><p class="muted-text">${tr("加载中…", "Loading…")}</p></div>`;
  const data = await loadExample(id);
  if (!isCurrent()) return;
  if (!data) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("数据缺失", "Data missing")}</h1><p><code>content/worked/${escapeHTML(id)}.json</code></p></div>`;
    return;
  }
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
  const others = workedExamples.filter(other => other.id !== id);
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
      <aside class="aside">
        <section class="panel">
          <h4>${tr("本页目录", "On this page")}</h4>
          <ol class="toc">${sections.map(item => `<li><button data-scroll="${item.id}">${escapeHTML(item.text)}</button></li>`).join("")}</ol>
        </section>
        <section class="panel">
          <h4>${tr("其他例子", "Other examples")}</h4>
          <ul class="exp-mini">${others.map(other => `<li><a href="#/worked/${other.id}">${title(other)}</a></li>`).join("")}</ul>
        </section>
        <section class="panel">
          <h4>${tr("相关概念", "Related concepts")}</h4>
          <div class="chips">${["chain-formula", "conjecture-8", "proposition-9", "example-10", "osp"].map(concept => ctx.conceptLink(concept)).join("")}</div>
        </section>
      </aside>
    </div>`;
}
