本站讲解 Liu–Luo–Wang 的论文 *Odd singular vector formula for general linear Lie superalgebras*（arXiv:1903.04683）：\(\mathfrak{gl}(m|n)\) 的 Verma 模里一个奇奇异向量的闭公式，以及它在 \(\mathfrak{osp}\) 上的推广与猜想。论文的主要结论在 Lean 4 里形式化了。这一页先说明结论是什么、核验到什么程度，再介绍全书的结构。

## 结论

设 \(\mathfrak g=\mathfrak{gl}(m|n)\)，\(\beta=\delta_s-\epsilon_t\) 是奇正根，权 \(\lambda\) 是 \(\beta\)-atypical 的：\((\lambda+\rho,\beta)=0\)。

- **Theorem 1**：闭公式 \(S_{-\beta}=\sum_Jd_JE_J\) 给出 \(M(\lambda)\) 里权为 \(\lambda-\beta\) 的奇异向量 \(S_{-\beta}v_\lambda^+\)，相差标量唯一，因而 \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\)（[第 6 章](#/book/theorem-1)）。
- **Theorem 5**：\(\lambda\) 与 \(\lambda-\beta\) 都是支配整权时，这个向量下降为 Kac 模 \(K(\lambda)\) 里相差标量唯一的奇异向量（[第 7 章](#/book/kac-modules)）。
- **\(\mathfrak{osp}\)**：对 \(\beta=\delta_s-\epsilon_t\)，同一个公式成立（Proposition 9）；对 \(\beta=\delta_s+\epsilon_t\)，论文给出一个例子（Example 10），并对一般的 basic 李超代数提出 Conjecture 8（[第 8 章](#/book/osp)）。
- **各型**：把全书的结论按李超代数的分类收拢，得到一条定理：对每个 basic 型（A 型取 \(\mathfrak{gl}(m|n)\)）的标准 Borel 和每个奇正根 \(\beta\)，\(M(\lambda)\) 里权为 \(\lambda-\beta\) 的奇异向量在超平面 \(2(\lambda+\rho,\beta)=(\beta,\beta)\) 上恰好构成一维、有显式的张成向量，超平面之外没有。其中 \(B\)、\(C\)、\(D\) 型与例外型 \(D(2,1;\alpha)\) 已在 Lean 里认证，\(G(3)\)、\(F(4)\) 除显式的张成向量（纸面证明）外已认证，A 型超平面上的一半已认证、超平面之外是经典论证；对任意 Borel 的同一结论是一条猜想（[第 9 章](#/classification)）。

## 核验到什么程度

本站把三种状态分开写。

- **Lean 证明并经 comparator 认证**（共 {{certified}} 条陈述）：Theorem 1 的全部、Example 2、Proposition 9 的全部，以及 \(\mathfrak{osp}(2M+1|2N)\) 与 \(\mathfrak{osp}(2M|2N)\)（标准 Borel）上 \(\beta=\delta_s+\epsilon_t\) 的 Conjecture 8：\(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\)。同态的存在本来已知（Musson 的 Šapovalov 元）。这个奇异向量还有显式公式，也已认证：论文之外的[链和公式](#/c/chain-formula)（三类根 \(\delta_s\pm\epsilon_t\) 与 \(\delta_s\) 是同一个式子）。它在超平面上就是那个唯一的奇异向量，只有 \(\mathfrak{osp}(2M|2N)\) 的 \(\delta_s+\epsilon_t\) 例外：那里它恰在 \(l_t=0\) 上为零，奇异向量由它沿 \(\beta\) 的导数给出，也已认证。
- **论文证明、没有写成 Lean 的**：Corollary 3（其中的“唯一”只在模去一个左理想时成立）、Kac 模与 Theorem 5、Example 10。
- **算出来的**：公式在小情形上的核对、勘误的依据、Kac 模的支配条件、\(\mathfrak{osp}\) 小秩情形的消元与 SageMath 实验。都是精确计算，不是证明。

例外型李超代数 \(D(2,1;\alpha)\)、\(G(3)\)、\(F(4)\) 的标准 Borel 都已在 Lean 里认证（\(G(3)\)、\(F(4)\) 认证的是 \(\mathrm{Hom}=\mathbb C\)，显式公式只有纸面证明），所以在标准 Borel 下，论文的 Conjecture 8 对每个 basic 型都已认证。论文没有限定 Borel，而有几个奇单根的 Borel 大多没有结果，所以不能说论文的 Conjecture 8 已经完全证明，它也没有全部形式化。按型、Borel 与根的种类列出的现状见[李超代数的分类与各型的现状](#/classification)（第 9 章）。逐条的状态见[形式化](#/lean)；怎样读 Lean 陈述见[附录 A](#/lean-reading)；论文原文可以与 Lean 条目逐条并排阅读（[原文阅读器](#/paper/llw-2019?side=lean)）。

## 本书的结构

- 第一部分是预备知识：李超代数及其分类（basic、strange 与 Cartan 型，basic 型的根系、Borel 子代数与奇反射），超泛包络代数与超 PBW 定理，\(\mathfrak{gl}(m|n)\) 的记号，Verma 模、奇异向量与 atypical 权。
- 第二部分是论文的主体：先是全文概览，然后是公式与 Theorem 1、Kac 模与 Theorem 5。
- 第三部分是 \(\mathfrak{osp}\)：Proposition 9、Example 10 与 Conjecture 8，Lean 里证明了什么，以及论文之外的链和公式；然后一章按分类与 Borel 收拢全书的结论，写成一条定理（各部分标明核验程度）与一条猜想，并逐格列出现状；最后一章是 \(\mathfrak{osp}(2|2m)\) 唯一性的一个组合证明：发卡图上的切割游戏，可以[在页面上玩](#/thesis-game)。
- 第四部分是计算核对：公式的验证与“猜”法、Kac 模的支配条件、\(\mathfrak{osp}\) 小秩情形的消元、唯一性的符号判据。
- 附录 A 讲怎么读 Lean 陈述，附录 B 是 arXiv 版的勘误。

每一章有一个首页，说明本章讲什么；每一节的右侧列出本页的提纲、Lean 状态，以及它用到的和用到它的各节。熟悉李超代数与 Verma 模的读者可以从[第 5 章](#/paper-guide)读起。SageMath 实验与 28 个案例的逐项数据不在书里，在顶栏的“计算”下（[实验](#/experiments)、[案例](#/cases)）。
