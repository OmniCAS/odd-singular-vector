# 写作规范

本站解释 Liu–Luo–Wang《Odd singular vector formula for general linear Lie superalgebras》（arXiv:1903.04683）所需的概念、校对结果与形式化。读者是研究生入门水平：会李代数与表示论的基础，不熟悉李超代数。

## 三种状态

站上的每个结论只能处在下面一种状态，文字里不要混：

- **已证并经 comparator 认证**：Lean 证明，comparator 接受。
- **只有陈述**：写成了 Lean 命题，没有证明。
- **算出来的**：程序的精确计算，不是证明。写明规模（算到哪里为止）。

前两种随形式化的进展变化。正文里不要写死某条 Lean 声明的状态，用标记 `{{lean:<声明名>}}`（不带命名空间 `OddSingularVector.`），网站按形式化清单显示它现在的状态；`npm run check:formalization` 核对名字。第三种写进 `content/computations.yaml`，正文用 `[计算](#/computations?at=<id>)` 链接。

## 文件

- 每个概念一个文件：`content/concepts/<id>.md`，`<id>` 与 `content/registry.yaml` 一致。不写 front matter，不写 H1。
- 概念页末尾的“Lean 里怎么表达”一节不写在正文里：写在 `content/lean-concepts.yaml`（要展示的 Lean 声明与 Mathlib 定义，加一段说明；`items` 是概念页右栏“Lean 形式化”列出的条目），英文说明在 `content/en/lean-concepts.yaml`。
- 导读在 `content/overview/`；英文版都在 `content/en/` 下的同名位置。
- 新概念页要编进正文：在 `content/book.yaml` 里放进某一章的 `sections`（每个概念恰好一次，`npm run check` 会核对）。

## 结构

1. 第一节是 `## 定义`、`## 陈述` 或 `## 内容` 之一，给出精确的定义或陈述，量词和假设写全。
2. 可选 `## 直观理解`、`## 例子`（能手算的就算出来，常用 \(\mathfrak{gl}(1|1)\)、\(\mathfrak{gl}(2|1)\)）、`## 证据与范围`（结果类）。
3. `## 在论文中的作用`（必需）。
4. 可选 `## 常见误区`、`## 在形式化里`。
5. `## 出处`（必需）：写出具体位置，例如 `LLW 2019 Theorem 1`、`LLW 2019 式 (3)–(7)`、`LLW 2019 §2.3`。

## 公式与链接

- 行内公式 `\( … \)`，独立公式 `\[ … \]`，不用 `$`。只用 KaTeX 支持的命令，不用自定义宏。
- `[[id]]` 链接概念，`[[id|显示文字]]` 自定义文字；只能链接 `registry.yaml` 里存在的 id。
- 论文的记号以 arXiv v1 的 TeX 源码为准；指标集 \(\bar m<\dots<\bar1<1<\dots<n\)，带上划线的为偶。

## 准确性

- 不要编造数字、编号或文献位置；计算的数字只能取自计算的输出。拿不准的写明“未核实”或不写。
- 研究线署名 LeanProver。
- 仓库里不能出现某个被禁用的英文单词（`node scripts/check-words.mjs` 检查）。

## 自检

```bash
node scripts/check-content.mjs --only=<id1>,<id2>
node scripts/check_overview.mjs
npm run check && npm run check:formalization
```
