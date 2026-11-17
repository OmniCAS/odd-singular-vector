# odd-singular-vector

A Lean 4 formalization of

> Jie Liu, Li Luo, Weiqiang Wang, *Odd singular vector formula for general linear Lie
> superalgebras*, [arXiv:1903.04683](https://arxiv.org/abs/1903.04683)
> (Bull. Inst. Math. Acad. Sinica 14 (2019), 389–402),

and a bilingual website about the paper, its proofreading and its formalization.

The Lean project is in [`lean/`](lean/); see `lean/README.md` for what is stated and
`lean/STATUS.md` for what is proved. The website is the rest of the repository (below).

Research line: LeanProver.

## 网站：gl(m|n) 的奇奇异向量公式 · 概念、校对与形式化

中英双语的研究网站，围绕 Liu–Luo–Wang 的论文：\(\mathfrak{gl}(m|n)\) 的 Verma 模里，权 \(\lambda\) 对奇正根
\(\beta=\delta_s-\epsilon_t\) 是 atypical 时，奇异向量 \(S_{-\beta}v_\lambda^+\) 的闭公式与唯一性。它把三样东西放在一起：
概念（23 个，含依赖图）、论文本身（页内阅读、逐条对照）、以及 `lean/` 里的 Lean 4 形式化。

站上的每个结论都标明三种状态之一，处处分开：

- **已证并经 comparator 认证**：Lean 证明，comparator 接受（同一陈述、只用三条标准公理、内核重放）。
- **只有陈述**：写成了 Lean 命题，没有证明。
- **算出来的**：用程序做的精确计算（有理数或多项式），不是 Lean 证明。

前两种的清单直接取自 `lean/docs/formalization.json`（形式化会话导出），所以随形式化的进展自动更新；正文里用
`{{lean:<声明名>}}` 标出某条声明现在的状态，不在文字里写死。第三种列在 `content/computations.yaml`。

纯静态站点：Vite 5 + 原生 JavaScript，KaTeX 排版公式，Cytoscape 画依赖图，pdf.js 读原文。构建结果可以放在任何静态文件服务上。

### 内容的来历

- 概念、导读、勘误与计算整理自 LeanProver 对这篇论文的研究：通读与梳理、逐条校对、小情形的精确计算、
  \(\mathfrak{osp}\) 型的实验。标为“算出来的”的结论是 LeanProver 的计算，不是文献结论，也不是 Lean 证明。
- 计算脚本除 `lean/scripts/check_statements.py`（及其引擎 `lean/scripts/superpbw.py`）外都在 LeanProver 的研究目录里，不在本仓库。
- `lean/` 由形式化会话维护；网站不改其中的文件。

### 运行

需要 Node 22 以上（推荐 24）。

```bash
npm ci
npm run papers -- <放论文 PDF 的目录>   # 复制原文 PDF（见下）
npm run dev                             # http://localhost:10367
npm run check                           # 内容、英文版、导读、发布内容、禁用词检查，加测试
npm run check:formalization             # 形式化清单、行号、概念与 Lean 的对应、计算清单，加测试
npm run build                           # 先跑上面两项检查，再构建到 dist/
npm run dev:plain / build:plain         # 不带“形式化”一栏
```

### 页面

顶栏五个入口；所有路由都是 hash 路由。

| 入口 | 路由 | 内容 |
|---|---|---|
| 总览 | `#/` | 定理、三种状态的计数、阅读入口、模块脉络与各层概念 |
| 导读 › 论文导读 | `#/paper-guide` | 记号、主公式、证明的结构、用到的外部结果、编号条目一览 |
| 导读 › 怎么读 Lean 陈述 | `#/lean-reading` | 位置记号与论文记号的对照、主命题逐项读、需要人来读的文件 |
| 导读 › 勘误 | `#/errata` | arXiv 版的校对结果，逐条写原文、应为与依据 |
| 导读 › 计算 | `#/computations` | 计算引擎、公式的验证、猜公式、\(\mathfrak{osp}\) 的实验；全部计算核对的清单（`?at=<id>` 定位一项） |
| 概念 | `#/list`、`#/results`、`#/graph`、`#/c/<id>` | 概念检索、按状态分组的结论总表、依赖图、概念页 |
| 形式化 | `#/lean/...` | 三种状态、Theorem 1 的各部分、论文覆盖、条目依赖图、全部条目、Lean 源码 |
| 文献 | `#/papers`、`#/paper/<id>` | 文献表；原文阅读器，右栏“Lean 形式化”页签逐条对照（`?side=lean`） |

### 中英文

界面文字写成成对的 `tr("中文", "English")`（`src/i18n.js`），地址加 `?lang=en` 或 `?lang=zh` 可以指定语言。
内容的中文是原文，英文版放在 `content/en/`，缺的部分显示中文并标明“尚未翻译”：`registry.yaml`（概念摘要等）、
`concepts/<id>.md`、`overview/<name>.md`、`formalization.yaml`（形式化清单的英文，清单本身属于 `lean/`，是中文）、
`lean-concepts.yaml`、`computations.yaml`、`papers.yaml`。`node scripts/check_english.mjs` 核对它们并统计覆盖率。
形式化会话改了清单的文字时，要在 `content/en/formalization.yaml` 里补英文。

### 形式化的数据

`lean/docs/formalization.yaml` 是形式化会话手写的清单，`cd lean && python3 scripts/export_formalization.py`
把它导出为 `lean/docs/formalization.json`，网站直接读取。JSON 记着导出时的提交（`source.commit`）：GitHub 链接指向那个提交，
`npm run check:formalization` 也按那个提交核对行号（共用一个工作区时，`lean/` 里可能已有未提交的改动）。
概念与形式化条目的对应、概念页的“Lean 里怎么表达”一节在 `content/lean-concepts.yaml`。

### 论文 PDF

原文 PDF 不进 Git（`.gitignore` 忽略 `public/papers/*.pdf`）。`content/papers.yaml` 记录文件名与 SHA-256，
`npm run papers -- <目录>` 从本地目录复制并核对；字节不符的 PDF 会让检查失败，缺少 PDF 只是一条警告，阅读器显示说明和 arXiv 链接。

### 目录

```text
index.html            页面骨架与顶栏
src/                  前端（路由、视图、依赖图、PDF 阅读器、Markdown/公式渲染、i18n.js、computations.js）
content/              概念、导读、计算清单、文献登记（写作规范见 content/AUTHORING.md）；content/en/ 是英文版
formalization/        “形式化”一栏的页面、样式与数据模型
scripts/              检查与测试
public/papers/        论文 PDF（不进 Git）
lean/                 Lean 4 工程（形式化本身，见 lean/README.md）
```

本仓库任何文件里都不能出现某个被禁用的英文单词（`node scripts/check-words.mjs` 检查，`npm run check` 包含它）。
