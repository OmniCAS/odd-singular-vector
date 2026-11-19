这一页把有限维单李超代数的分类，与各型的奇奇异向量现状放在一起看。问题是：\(\mathfrak g\) 是 basic 李超代数，取定 Borel \(\mathfrak b\)，\(\beta\) 是奇正根，\(\lambda\) 是权；Verma 模 \(M(\lambda)\) 里权为 \(\lambda-\beta\) 的奇异向量有多少（等价地，\(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))\) 有多大）？预期的答案是：在超平面 \(2(\lambda+\rho,\beta)=(\beta,\beta)\) 上恰好一维，在超平面之外为零。\(\beta\) 迷向时条件就是 \((\lambda+\rho,\beta)=0\)，这正是 LLW 的 Conjecture 8（[[conjecture-8]]）。

## 四种状态

表里的每个格子由一个或几个标签组成，每个标签是下面四种状态之一，外加“文献已有”的标记：

{{classification:legend}}

四种状态分开写，不合并。一个格子里可以有几个标签，各管一部分：例如“纸面”的证明加“计算”的核对，或者 \(m\ge1\) 的“认证”与 \(m=0\) 的“纸面”。

超平面之外为零，这一半不在表里：若 \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))\ne0\)，二次 Casimir 元在 \(M(\lambda-\beta)\) 与 \(M(\lambda)\) 上的标量相同，即 \((\lambda-\beta+\rho,\lambda-\beta+\rho)=(\lambda+\rho,\lambda+\rho)\)，也就是 \(2(\lambda+\rho,\beta)=(\beta,\beta)\)。这对每个 basic 型、每个 Borel 都成立，是经典的论证，没有写成 Lean。所以表只问超平面上的事。

## 分类

复数域上奇部不为零的有限维单李超代数由 Kac 分类（Kac 1977）。偶部在奇部上完全可约的叫 classical（等价地，偶部是约化李代数）；classical 的里面，有非退化不变双线性型的叫 basic，其余两族 \(P(n)\)、\(Q(n)\) 叫 strange；不是 classical 的是 Cartan 型。型 I 指奇部是两个不可约 \(\mathfrak g_{\bar0}\)-模之和，型 II 指奇部不可约。

{{classification:kac}}

- 表里的事实与 Frappat–Sciarrino–Sorba 的 *Dictionary on Lie superalgebras*（arXiv:hep-th/9607161）的表 II、表 III，以及其中 \(F(4)\)、\(G(3)\)、\(D(2,1;\alpha)\)、\(P(n)\)、\(Q(n)\)、Cartan 型各节核对过。\(A(m|n)\cong A(n|m)\)，那里写成 \(m>n\ge0\)。
- 实际计算中 A 型用 \(\mathfrak{gl}(m|n)\)。\(\mathfrak{sl}(n|n)\) 上的型退化，\(\mathfrak{psl}(n|n)\) 的单根线性相关，这两种这里都没有处理。
- 同一个 \(\mathfrak g\) 有几个不共轭的 Borel，由奇反射相连；结论要对每个 Borel 分别说。只有一个奇单根的 Borel 里有一个叫标准（distinguished）Borel：\(B(m|n)\)、\(D(m|n)\) 的标准 Borel 是“\(\delta\) 在前”，\(C(n+1)\) 的是“\(\epsilon\) 在前”。
- \(\mathfrak{osp}(2m|2n)\) 在 \(m=1\) 时就是 \(C(n+1)\)；它的“\(\delta\) 在前”的 Borel 有两个奇单根 \(\delta_1\pm\epsilon_1\)，Lean 里的 \(\mathfrak{osp}(2M|2N)\) 包括 \(M=1\)，所以这个 Borel 也在认证的范围里。

## 各型的现状

行按型分组，每一行是一个 Borel 与一类奇正根。三列分别问：在超平面上，奇异向量是否恰好一维；有没有显式公式；公式在哪里为零，为零处用什么代替。认证的标签链接到本书相应的一节，“◆ Lean”链接到形式化登记表的条目。

{{classification:status}}

## 怎么读这张表

- **认证的范围**：\(\mathfrak{gl}(m|n)\) 与 \(\mathfrak{osp}\) 的“\(\delta\) 在前”的 Borel。\(\mathfrak{osp}\) 的 Lean 陈述对一般的 \(M\)、\(N\) 成立（\(\mathfrak{osp}(2M|2N)\) 与 \(\mathfrak{osp}(2M+1|2N)\)），不是小秩；它们与论文的对应依赖 [[osp]] 的可信定义。
- **纸面的范围**：\(\mathfrak{osp}(2m|2n)\) 的“\(\epsilon\) 在前”的 Borel（包括 \(C(n+1)\) 的标准 Borel）；\(\mathfrak{osp}(1|2n)\) 的根 \(\delta_s\) 的唯一性；例外型 \(D(2,1;\alpha)\)、\(G(3)\)、\(F(4)\) 上由一个奇单根给出、分次深度不超过 2 的 Borel（\(F(4)\) 有两个这样的 Borel）。这些是 LeanProver 的证明稿，经另一个模型实例审稿，没有经过人审查，没有写成 Lean。
- **计算的规模**：例外型的精确计算，\(D(2,1;\alpha)\) 取 7 个 \(\alpha\) 值，共 53201 个 (根, 权)；\(G(3)\) 13170 个；\(F(4)\) 的标准 Borel 60271 个，另两个 Borel 各 2923 个；没有发现反例。\(F(4)\) 的第三个 Borel 分次深度为 4，证明的方法不适用，那里只有这些计算。
- **同态的存在**（\(\beta\) 迷向时）本来已知：Musson 的 Šapovalov 元（Musson 2017，见 [[conjecture-8]]）。非迷向的根，即 \(\mathfrak{osp}(2m+1|2n)\) 的 \(\delta_s\) 与 \(G(3)\) 的 \(\delta\)，Sale 2017（arXiv:1710.09966）已经给出奇异向量的存在与显式公式，那里没有确定 Hom 的维数是否为 1；那个公式与链和公式没有逐项比较。表里各型的内容是唯一性（对每个 \(\lambda\)，维数不超过 1）、显式公式和它的零点。
- **链和公式不是新公式**：它在 \(\mathfrak g_0\) 上的部分是经典的 Mickelsson–Zhelobenko 降算子公式（见 [[chain-formula]] 的“文献”一节）。
- **不能说论文的 Conjecture 8 已经完全证明**：例外型只有纸面证明与计算，没有写成 Lean，也没有经人审查；有几个奇单根的 Borel 没有覆盖（\(\mathfrak{osp}(2|2n)\) 的“\(\delta\) 在前”除外）。
- **例外型的结果不当作新结果**：\(D(2,1;\alpha)\) 的唯一性，LLW 写明已由 Cheng–Wang 2017 的 Lemma 2.3 得到；Cheng–Wang 2018（arXiv:1804.06951）在引言第 1.5 小节说，\(G(3)\) 与奇反射相应的奇异向量公式当时未知；之后关于 \(G(3)\) 的文献，以及 \(F(4)\) 的文献，没有做系统的检索。

## 出处

- V. G. Kac, *Lie superalgebras*, Adv. Math. 26 (1977), 8–96：分类。
- L. Frappat, A. Sciarrino, P. Sorba, *Dictionary on Lie superalgebras*, arXiv:hep-th/9607161：核对分类表用。
- LLW 2019：Theorem 1、Proposition 9、Conjecture 8、Example 10。
- 认证的条目：[形式化](#/lean)；纸面证明与计算核对：LeanProver 的证明稿与计算脚本（不在本站上）。
