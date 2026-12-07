# odd-singular-vector

Optional ChatComment setup: [Comments](docs/comments.md).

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
概念（26 个，含依赖图）、论文本身（页内阅读、逐条对照）、以及 `lean/` 里的 Lean 4 形式化。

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
- 计算脚本在本仓库里的有四处：`lean/scripts/check_statements.py`（及其引擎 `lean/scripts/superpbw.py`）、`computations/exceptional/`（例外型，论文第 8 节）、`computations/borels/`（各个 Borel 子代数，论文第 9 节，带运行结果）与 `computations/open/`（2026-12-07 重开时的计算：失败集合、两条支路、\(G(3)\)、\(F(4)\) 的全部 Borel、\(\mathfrak{gl}(4|4)\)、Kac 模），各带一份说明。其余的脚本在 LeanProver 的研究目录里，不在本仓库。
- `lean/` 由形式化会话维护；网站不改其中的文件。

### 运行

需要 Node 22 以上（推荐 24）。

```bash
npm ci
npm run papers -- <放论文 PDF 的目录>   # 复制原文 PDF（见下）
npm run dev                             # http://localhost:10367
npm run check                           # 内容、英文版、导读、发布内容检查，加测试
npm run check:formalization             # 形式化清单、行号、概念与 Lean 的对应、计算清单，加测试
npm run build                           # 先跑上面两项检查，再构建到 dist/
npm run dev:plain / build:plain         # 不带“形式化”一栏
```

### 页面

顶栏六个入口；所有路由都是 hash 路由。

| 入口 | 路由 | 内容 |
|---|---|---|
| 总览 | `#/` | 定理、三种状态的计数、阅读入口、模块脉络与各层概念 |
| 正文 | `#/book`、`#/book/<章>`，以及书里的概念页与导读 | 全书：四部分十章、两个附录，左栏目录、中间正文、右栏提纲与 Lean 状态；导言、各章首页、上一节 / 下一节。目录在 `content/book.yaml`，见下 |
| 计算 | `#/computations`、`#/experiments`、`#/exp/<id>`、`#/cases`、`#/case/<id>` | 计算核对（也是正文第 12 章，`?at=<id>` 定位一项）、SageMath 实验、28 个案例 |
| 概念 | `#/list`、`#/results`、`#/graph`、`#/c/<id>` | 概念检索、按状态分组的结论总表、依赖图、概念页 |
| 形式化 | `#/lean/...` | 三种状态、Theorem 1 的各部分、论文覆盖、条目依赖图、全部条目、Lean 源码 |
| 文献 | `#/papers`、`#/paper/<id>` | 文献表；原文阅读器，右栏“Lean 形式化”页签逐条对照（`?side=lean`） |

### 正文（书）

`content/book.yaml` 把每个概念页编进一章（恰好一次），导读 `paper-guide`、`computations`、`classification`、`lean-reading`、`errata`
各开一章；没有导读的章在这里写两到四句小引（中英文）。导言是 `content/book/intro.md` 与英文版，`{{certified}}` 渲染时换成
comparator 目标数。编号、目录树、面包屑、上一节 / 下一节都由 `src/book.js` 从它生成；`scripts/check-content.mjs` 核对
每个概念恰好一节、标题与小引中英文齐全、公式能渲染。原有路由（`#/c/<id>`、`#/paper-guide` 等）不变，打开的就是书里的那一页。
版式与 Lusztig 站（OmniCAS/lusztig-a-function）的“正文”相同。

李超代数的分类在第 1 章（概念页 `superalgebra-classification`、`borel-subalgebras`，分类表直接写在 Markdown 里，按
Frappat–Sciarrino–Sorba 核对过）。第 9 章“各型的现状：定理与猜想”（`#/classification`）把全书的结论按分类收拢成一条定理、
一条推论与一条猜想；逐格的表来自 `content/classification.yaml`，由 `src/classification.js` 画出，导读
`content/overview/classification.md` 用单独一行的 `{{classification:legend}}`、`{{classification:status}}` 放置图例与表。格子的状态是认证、纸面、计算、未覆盖四种（另有“文献已有”的标记），
不合并；认证的格子要列出登记表条目，`scripts/check-content.mjs` 核对这些条目都已认证。登记表的状态变了，这张表要手改。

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
文献页第一组“本站的论文”（`own: true`，id `site-paper`）是 `paper/main.pdf`：`npm run build` 与 `npm run dev` 开头由
`scripts/copy-book-papers.mjs` 复制为 `public/papers/site-paper.pdf`（同样不进 Git）。它随论文更新，不记哈希，
`check-public` 只核对源文件存在、署名、许可（CC BY 4.0）、许可链接与 url 齐全。

### 目录

```text
index.html            页面骨架与顶栏
src/                  前端（路由、视图、依赖图、PDF 阅读器、Markdown/公式渲染、i18n.js、computations.js）
content/              概念、导读、计算清单、文献登记（写作规范见 content/AUTHORING.md）；content/en/ 是英文版
formalization/        “形式化”一栏的页面、样式与数据模型
scripts/              检查与测试
public/papers/        论文 PDF（不进 Git）
lean/                 Lean 4 工程（形式化本身，见 lean/README.md）
paper/                论文（main.tex、main.pdf）
computations/         论文第 8、9 节与 2026-12-07 重开时的计算脚本（算出来的，不是证明）
```

