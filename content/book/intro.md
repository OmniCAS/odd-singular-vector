本站讲解 Liu–Luo–Wang 的论文 *Odd singular vector formula for general linear Lie superalgebras*（arXiv:1903.04683）：\(\mathfrak{gl}(m|n)\) 的 Verma 模里一个奇奇异向量的闭公式，以及它在 \(\mathfrak{osp}\) 上的推广与猜想。论文的主要结论在 Lean 4 里形式化了。这一页先给出本项目的最终结论，再说论文本身、核验到什么程度和全书的结构。

## 结论

**问题.** 设 \(\mathfrak g\) 是 basic 李超代数，取定 Borel 子代数 \(\mathfrak b\)，\(\beta\) 是奇正根，\(\lambda\) 是权。Verma 模 \(M(\lambda)\) 里权为 \(\lambda-\beta\) 的奇异向量（等价地，\(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))\)）有几维，能不能写出张成它的向量？论文对 \(\mathfrak{gl}(m|n)\) 给出公式与唯一性（Theorem 1），并提出 Conjecture 8：\(\beta\) 迷向、\((\lambda+\rho,\beta)=0\) 时维数是 1。

**主定理.** 设 \(\mathfrak g\) 是 \(\mathfrak{gl}(m|n)\)、\(\mathfrak{osp}(\ell|2n)\)、\(D(2,1;\alpha)\)、\(G(3)\)、\(F(4)\) 之一，\(\mathfrak b\) 恰有一个奇单根，并且由它给出的分次深度不超过 2（另加 \(\mathfrak{osp}(2|2n)\) 的“\(\delta\) 在前”）。则对每个奇正根 \(\beta\)（迷向与否）和每个 \(\lambda\)：\(2(\lambda+\rho,\beta)\ne(\beta,\beta)\) 时 \(\mathrm{Hom}=0\)；\(2(\lambda+\rho,\beta)=(\beta,\beta)\) 时 \(\mathrm{Hom}=\mathbb C\)，奇异向量由一个显式向量张成（\(\mathfrak{gl}\) 是论文的公式 (7)，\(\mathfrak{osp}\) 是链和，例外型是移位 Casimir 元之积）。特别地，每个 basic 型在标准 Borel 下 Conjecture 8 成立，并且已在 Lean 里认证。此外，\(\mathfrak{gl}(m|n)\) 的**每个** Borel 都有同样的二分与显式向量（纸面证明）；而对有几个奇单根的 Borel，二分一般不成立：\(D(2,1;\alpha)\) 单根全是奇根的那个 Borel 在 \(\lambda=0\) 处奇异向量是二维的（至少二维已在 Lean 里认证，恰好二维是纸面证明）。

**覆盖范围.** 只有一个奇单根的 Borel 全部有证明（\(F(4)\) 的第三个 Borel 有两个根只有计算）；\(\mathfrak{gl}(m|n)\) 的每个 Borel 也有证明；\(D(2,1;\alpha)\) 的每个 Borel 都有对每个 \(\lambda\) 的完整答案（认证）。认证 = Lean 证明经 comparator 接受；纸面 = 完整的文字证明，没有写成 Lean，没有经人审查；计算 = 精确计算，不是证明。

| 型 | Borel | 二分 | 显式向量 |
| --- | --- | --- | --- |
| \(\mathfrak{gl}(m|n)\)，包括 \(\mathfrak{gl}(n|n)\) | 标准 | 认证 | 认证 |
| | 另一个（两块对调） | 认证（换奇偶） | 认证 |
| | 其余每个（有几个奇单根） | 纸面 | 纸面 |
| \(\mathfrak{sl}(m|n)\)，\(m\ne n\) | 标准 | 认证 | 认证 |
| | 另一个（两块对调） | 认证 | 认证 |
| | 其余每个 | 纸面（由 \(\mathfrak{gl}\) 限制） | 纸面 |
| \(\mathfrak{sl}(n|n)\)、\(\mathfrak{psl}(n|n)\) | 每个 | 按根格分次：纸面；按权，标准 Borel：\(n=2,3,4\) 计算，例外只可能在三类显式的集合上（纸面），\(n\ge5\) 没有解决；按权，\(n=2\) 的另外四个 Borel：**不成立**（纸面，平凡） | 纸面（按根格分次） |
| \(B(m|n)\)、\(C(n+1)\)、\(D(m|n)\) | 只有一个奇单根的全部，另加 \(\mathfrak{osp}(2|2n)\) 的“\(\delta\) 在前” | 认证 | 认证 |
| | 其余的 Borel | 支撑是 A 型的根：纸面；其余的根：在超平面上不为零（纸面），一般的 \(\lambda\) 上一维（纸面），每个 \(\lambda\)：**一般不成立**：\(\mathfrak{osp}(2m|2n)\) 里的一族（纸面）；算过的 583 对里 41 对不成立，没有未判定的（计算） | 支撑是 A 型的根：纸面 |
| \(D(2,1;\alpha)\) | 标准 | 认证 | 认证 |
| | 另两个 | 认证 | 认证 |
| | 第四个（三个奇单根） | 单根：纸面；\(\epsilon_1+\epsilon_2+\epsilon_3\)：**不成立**，对每个 \(\lambda\) 的完整答案（认证）：超平面上 \(\lambda=0\)、\(\lambda=\beta\) 处恰好二维，其余处一维 | 单根：纸面 |
| \(G(3)\) | 标准（唯一的一个） | 认证 | 认证 |
| \(F(4)\) | (i) 标准 | 认证 | 认证（三个根上为零处由 \(v(\lambda)\) 张成，也认证；它是导数的倍数：纸面） |
| | (ii) | 认证 | 认证 |
| | (iii)，分次深度 4 | 六个根纸面；两个根计算（一般的 \(\lambda\)：纸面） | 没有公式 |
| \(G(3)\)、\(F(4)\) | 其余的 Borel | 超平面之外为零；超平面上对每个 \(\lambda\) 都已判定（计算）：\(G(3)\) 的 28 对里 1 对、\(F(4)\) 的 48 对里 6 对不成立，都在有不止一个奇单根的 Borel 上 | — |

**还没有解决的.** 对 A 型之外、有几个奇单根的 Borel，超平面上哪些 \(\lambda\) 处奇异向量多于一维：\(D(2,1;\alpha)\) 已完全解决，\(\mathfrak{osp}(2m|2n)\) 有一族纸面证明，其余只有算过的情形（\(\mathfrak{osp}\) 到 \(\mathfrak{osp}(6|4)\)，\(G(3)\)、\(F(4)\) 的全部 Borel），失败集合的一般刻画没有；\(\mathfrak{sl}(n|n)\)、\(\mathfrak{psl}(n|n)\) 按权的陈述（\(n\ge5\)）；纸面证明没有经人审查。论文的 Conjecture 8 按任意 Borel 来读，它的结论在上面的例子里不成立；它对标准 Borel 与 \(\mathfrak{gl}(m|n)\) 的每个 Borel 成立，所以不能说它已经完全证明；链和公式在 \(\mathfrak g_0\) 上是经典的降算子公式，不是新公式。逐型、逐 Borel 的现状与理由见[第 9 章](#/classification)，其余的 Borel 见[第 10 章](#/borels)，每条陈述的 Lean 状态见[形式化](#/lean)，例外型的逐步演算见[公式演算](#/worked)。

**收束.** 这项工作于 2026-12-06 收束；2026-12-07 为上面这些问题重开了一轮（\(D(2,1;\alpha)\) 的完整答案、两条支路、各个 Borel 的计算、Kac 模的维数命题），写入本站后再次收束，不再推进。没有做的事项见[第 9 章](#/classification)的“剩下的问题”、[第 10 章](#/borels)的覆盖表与“现在的问题”，以及[形式化](#/lean)里没有写成 Lean 的条目。

## 论文说了什么

设 \(\mathfrak g=\mathfrak{gl}(m|n)\)，\(\beta=\delta_s-\epsilon_t\) 是奇正根，权 \(\lambda\) 是 \(\beta\)-atypical 的：\((\lambda+\rho,\beta)=0\)。

- **Theorem 1**：闭公式 \(S_{-\beta}=\sum_Jd_JE_J\) 给出 \(M(\lambda)\) 里权为 \(\lambda-\beta\) 的奇异向量 \(S_{-\beta}v_\lambda^+\)，相差标量唯一，因而 \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\)（[第 6 章](#/book/theorem-1)）。
- **Theorem 5**：\(\lambda\) 与 \(\lambda-\beta\) 都是支配整权时，这个向量下降为 Kac 模 \(K(\lambda)\) 里相差标量唯一的奇异向量（[第 7 章](#/book/kac-modules)）。
- **\(\mathfrak{osp}\)**：对 \(\beta=\delta_s-\epsilon_t\)，同一个公式成立（Proposition 9）；对 \(\beta=\delta_s+\epsilon_t\)，论文给出一个例子（Example 10），并对一般的 basic 李超代数提出 Conjecture 8（[第 8 章](#/book/osp)）。

## 核验到什么程度

本站把三种状态分开写。

- **Lean 证明并经 comparator 认证**（共 {{certified}} 条陈述）：Theorem 1 的全部（连同超平面之外为零的另一半）、Corollary 3 的存在部分（Šapovalov 元）、Example 2、Proposition 9 的全部、改正两个单项式后的 Example 10，以及 \(\mathfrak{osp}(2M+1|2N)\) 与 \(\mathfrak{osp}(2M|2N)\)（标准 Borel）上 \(\beta=\delta_s+\epsilon_t\) 的 Conjecture 8：\(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\)。同态的存在本来已知（Šapovalov 元）。这个奇异向量还有显式公式，也已认证：论文之外的[链和公式](#/c/chain-formula)（三类根 \(\delta_s\pm\epsilon_t\) 与 \(\delta_s\) 是同一个式子）。它在超平面上就是那个唯一的奇异向量，只有 \(\mathfrak{osp}(2M|2N)\) 的 \(\delta_s+\epsilon_t\) 例外：那里它恰在 \(l_t=0\) 上为零，奇异向量由它沿 \(\beta\) 的导数给出，也已认证。
- **论文证明、没有写成 Lean 的**：Kac 模与 Theorem 5。Corollary 3 的“唯一”照原文不成立（只在模去一个左理想时成立），更正后的说法也没有写成 Lean。
- **算出来的**：公式在小情形上的核对、勘误的依据、Kac 模的支配条件（现在也有纸面证明）、各个 Borel 下二分是否成立、\(\mathfrak{osp}\) 小秩情形的消元与 SageMath 实验。都是精确计算，不是证明。

例外型与各 Borel 的现状见上面的“结论”、[第 9 章](#/classification)与[第 10 章](#/borels)。逐条的状态见[形式化](#/lean)；怎样读 Lean 陈述见[附录 A](#/lean-reading)；论文原文可以与 Lean 条目逐条并排阅读（[原文阅读器](#/paper/llw-2019?side=lean)）。

## 本书的结构

- 第一部分是预备知识：李超代数及其分类（basic、strange 与 Cartan 型，basic 型的根系、Borel 子代数与奇反射），超泛包络代数与超 PBW 定理，\(\mathfrak{gl}(m|n)\) 的记号，Verma 模、奇异向量与 atypical 权。
- 第二部分是论文的主体：先是全文概览，然后是公式与 Theorem 1、Kac 模与 Theorem 5。
- 第三部分是 \(\mathfrak{osp}\)：Proposition 9、Example 10 与 Conjecture 8，Lean 里证明了什么，以及论文之外的链和公式；然后一章按分类与 Borel 收拢全书的结论，写成一条定理（各部分标明核验程度）与一条猜想，并逐格列出现状；下一章讲其余的 Borel：\(\mathfrak{gl}(m|n)\) 的每个 Borel 都有二分与显式向量，奇反射能传过去什么，以及二分不成立的例子；最后一章是 \(\mathfrak{osp}(2|2m)\) 唯一性的一个组合证明：发卡图上的切割游戏，可以[在页面上玩](#/thesis-game)。
- 第四部分是计算核对：公式的验证与“猜”法、Kac 模的支配条件、\(\mathfrak{osp}\) 小秩情形的消元、唯一性的符号判据，以及 2026-12-07 各个 Borel 的计算。
- 附录 A 讲怎么读 Lean 陈述，附录 B 是 arXiv 版的勘误。

每一章有一个首页，说明本章讲什么；每一节的右侧列出本页的提纲、Lean 状态，以及它用到的和用到它的各节。熟悉李超代数与 Verma 模的读者可以从[第 5 章](#/paper-guide)读起。SageMath 实验与 28 个案例的逐项数据不在书里，在顶栏的“计算”下（[实验](#/experiments)、[案例](#/cases)）。
