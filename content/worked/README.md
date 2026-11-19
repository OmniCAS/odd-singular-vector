# 网站数据：链和公式的代入演算（2026-11-19）

由 `scripts/worked/render.py` 生成（先跑 `chain_side.py`、`sage_side.py`，见报告 `reports/11-19-chain-formula-worked-examples.md` §1）。
全部是**算出来的**演示，不是证明。字符串里键名含 `latex` 的都是 KaTeX 可直接渲染的 LaTeX（`node scripts/worked/katex_check.cjs <katex.js>` 逐个解析过）；
LaTeX 里的 `|`（如 `\mathfrak{osp}(3|2)`）是原样的，放进 Markdown 表格时要自己转义。

## 文件

| 文件 | 内容 |
| --- | --- |
| `experiment.json` | 一条实验记录，字段与 `content/sage/experiments/*.json` 相同：`id`（`chain-formula-worked`）、`title`、`question`、`method`、`scale`、`result`、`outcome`（`confirmed`）、`reproduce`、`generated_at`、`software`、`rows`（每例一行） |
| `index.json` | 例子列表（同 `rows`）：`id`、`algebra_latex`、`beta_latex`、`chains`、`nonzero_chains`、`weight_space_dim`、`c0_latex`、`agree`、`extras`（中文短句，含 LaTeX，用 `$…$` 包着） |
| `<id>.json` | 一个例子的全部演算（见下） |

## `<id>.json`

| 字段 | 含义 |
| --- | --- |
| `id`、`algebra`、`algebra_latex`、`beta_latex`、`kind` | `kind`：`+` = δ_s+ε_t，`-` = δ_s−ε_t，`0` = δ_s |
| `status` | 总是 `computed` |
| `note`、`note_zh` | 这个例子演示什么（英文 / 中文，中文里公式用 `$…$`） |
| `lean_targets` | Lean 里认证过的相关一般结论（`lean/STATUS.md` 的目标名） |
| `setup` | (i) `i0_latex`、`j0_latex`；`R`（`vector_latex`、`A_latex`）、`C`（`vector_latex`、`B_latex`）；`hyperplane_latex`（解出 a_s）；`rho_latex`；`pbw_order_latex`（负根向量的 PBW 次序）；`letters`（`F_latex` = `equals_latex`：每个用到的 F(x,y) 写成 ±生成元，或 0） |
| `chains` | (ii)(iii) 每个子集 (I, J) 一条：`I_latex`、`J_latex`、`coefficient_symbolic_latex`（如 `A(\epsilon_1) A(0)`）、`coefficient_latex`（代入一次式）、`coefficient_expanded_latex`、`product_latex`（F 的乘积）、`zero`、`zero_letter_latex`（为零时是哪个字母为零）、非零时 `scalar`、`monomial_latex`（写成生成元 f_γ）、`normal_form_latex`（PBW 正规形式）、`brackets_latex`（次序颠倒的每一对字母的超括号）；D 型 δ+ε 另有 `dcoefficient_latex`（导数公式里这条链的系数） |
| `equation_chain` | (iv) 等式链的各段：`definition_latex`；`chains_latex`、`root_vectors_latex`、`pbw_latex`、`on_H_latex`、`v_sage_latex`（各是一项一个字符串的列表，项之间用 `+` 连接，负项以 `-` 开头）；`c0_latex`。报告里的排法：`W(λ) = 定义 = Σ chains = Σ root_vectors = Σ pbw（任意 λ）=_H Σ on_H = c0 · (Σ v_sage) = c0 · v_Sage` |
| `W` | PBW 坐标：`word_latex`、`full_latex`（任意 λ）、`on_H_latex`（超平面上） |
| `c0_latex`、`c0_full_latex` | c₀ = [W : m₀]，在超平面上 / 任意 λ |
| `direct` | (v) SageMath 直接求解：`weight_space_dim`、`equations`、`symbol_criterion`、`m0_latex`、`v`（`word_latex`、`coefficient_latex`，归一化 [v : m₀] = 1） |
| `comparison` | (vi) `W_equals_c0_times_v_on_H`、`same_basis`（两边 PBW 基逐个根向量相同）、`hyperplane_agrees` |
| `point` | 一个具体整权：`lambda_latex`、`lambda`、`matrix_size`、`kernel_dim`、`kernel_vector`、`W`、`c0`、`W_equals_c0_times_kernel`、`off_H_lambda`、`off_H_nullity` |
| `slice`（D 型 δ+ε） | l_t = 0 上：`l_t`、`slice_latex`、`W_on_slice_zero`、`dW_m0`、`dW_equals_c_times_v`、`terms`（`latex`、`dW_full`、`dW_on_slice`、`v_on_slice`，各为 `{text, factored, latex}`）、`point` |
| `example10`（osp(6\|2)） | 三方对比：`rows`（`term`、`monomial_latex`、`misprinted_in_paper`、`printed`、`sage`、`formula`、`all_equal`）、`kappa_formula`、`all_equal` |
| `llw7`、`llw7_full`（δ−ε） | 与 LLW 公式 (7) 对比：在超平面上 `m0_coefficient`、`equals_sc_times_v`；任意 λ 上 `S_equals_W_for_all_lambda`、`terms`（`latex`、`W_full`、`S_full`） |
| `reproduce` | 两条命令（在项目目录） |
