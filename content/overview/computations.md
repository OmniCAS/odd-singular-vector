这一页的结论都是**算出来的**：用程序做的精确计算（有理数，或有理数域上的多项式），不是 Lean 证明。它们有三个用处：核对论文的公式与细节（[勘误](#/errata)的依据大多在这里），在写 Lean 陈述之前检验陈述，探索论文没有解决的 \(\mathfrak{osp}\) 型，以及判定每个 Borel 下的二分是否成立。仓库里有 `lean/scripts/` 的 `check_statements.py`、`check_osp.py`，`computations/borels/`（第 10 章的计算）与 `computations/open/`（2026-12-07 重开时的计算）；其余脚本在 LeanProver 的研究目录里，不在本仓库。页末的表逐项列出每个计算的规模与结果。

## 计算引擎

引擎是一个纯 Python 的程序（`superpbw.py`，约 570 行；仓库的 `lean/scripts/` 里有一份）。李超代数由一组齐次矩阵给出：\(\mathfrak{gl}(m|n)\) 用矩阵单位；\(\mathfrak{osp}(M|2n)\) 用保持一个偶的超对称型 \(B\) 的算子 \(T_{u,v}(w)=u\,B(v,w)-(-1)^{|u||v|}v\,B(u,w)\)。括号是矩阵的超交换子，再在基里分解，**没有手填的结构常数**。

- \(U(\mathfrak n^-)\) 里的乘法用正规排序：\(x_ax_b=(-1)^{|a||b|}x_bx_a+[x_a,x_b]\)，奇元素 \(x^2=\tfrac12[x,x]\)。
- Verma 模：\(\mathfrak h\) 按权作用；\(\mathfrak n^+\) 的元素按 \(x\,fR\,v=\pm f\,(xR\,v)+[x,f]R\,v\) 递归作用。
- 自检：超 Jacobi 恒等式；在随机单词上验证 \(x.(y.w)-(-1)^{|x||y|}y.(x.w)=[x,y].w\)（9 个代数各 300 个样本，无一违反）。

## 验证公式

对 \(m+n\le7\) 的全部 126 个 \((m,n,s,t)\)，在随机的有理 atypical 权上：\(S_{-\beta}v\ne0\)；它被全部正根向量零化；权是 \(\lambda-\beta\)；权空间的维数等于 \(|\mathcal A|=2^{s+t-2}\)；方程组“单根向量零化”的解空间是一维的，由 \(S_{-\beta}v\) 张成；在随机的非 atypical 权上解空间为零。对 \(m+n\le5\)，从 \(\bar s\) 到 \(t\) 的坐标取遍 \([-2,2]\) 的整数的**全部** atypical 权（退化的权都在里面），解空间都是一维的。见 [[formula-checks]]。

## 从小情形“猜”公式

不使用论文的任何公式：在 atypical 超平面上以其余坐标为未定元，在有理函数域里解方程组，把解按“最长链的系数为 1”归一，结果全是多项式，再因式分解。例如 \(\mathfrak{gl}(3|2)\)，\(\beta=\delta_3-\epsilon_2\)：只缺 \(\bar2\)、\(\bar1\)、\(1\) 一个位置的系数分别是 \(a_3-a_2\)、\(a_3-a_1+1\)、\(-a_3-b_1-2\)，缺几个位置就是这些因子之积。从这样的表能直接读出公式的形状：

1. 归一之后系数是多项式，并且全部分解成一次因子；
2. 系数对“缺的位置”可乘；
3. 只缺一个位置 \(k\) 的系数是 \(a_s-a_k\) 或 \(b_t-b_k\) 加一个常数，常数随位置等差变化，那是 \(\rho\) 的贡献。

\((s,t)\) 直到 \((4,3)\)、\((3,4)\)（32 个未知数、64 个方程）都验证了这三点，只缺一个位置的系数与 (3)(4) 逐个相等。形状上，这与 \(\mathfrak{gl}_N\) 的 Mickelsson–Zhelobenko 降算子的经典公式（对“没被选中的位置”取乘积）相同；这一点只是提示，没有逐项核对。

## Lean 陈述的数值检验

仓库里的 `lean/scripts/check_statements.py` 把 `OddSingularVector/Defs/GL.lean` 的定义逐条照搬（位置、奇偶、\(c_r\)、\(E_J\)、\(S\)、atypical、权的平移），在小情形的 Verma 模里检验 Challenge 文件里的陈述：关系的右端与矩阵单位的超交换子对照 9926 个；\(m+n\le6\) 的 140 个情形里陈述都成立；Example 2 的三个式子在 88 个情形里与 \(S\) 一致；720 个故意改错的变体（\(c\) 差 1、乘积顺序反过来、atypical 的符号取反、权的平移取反、非 atypical 的权）全部被拒。同一目录里的 `lean/scripts/check_osp.py` 对 \(\mathfrak{osp}\) 做同样的事：转写 `Defs/OSP.lean` 的定义，核对矩阵的张成、括号封闭、保持同一个双线性型、与论文印出的根向量相等，并检验 Proposition 9 与 Conjecture 8 的陈述（[规模与结果](#/computations?at=osp-definitions)）。它们检验的是“陈述说的就是论文的意思”，不是证明；哪些陈述已有证明并经 comparator 认证，见[形式化](#/lean)。

## Kac 模与论文细节

逐条核对论文的细节，结果是[勘误](#/errata)的依据：\(\rho\) 与 (2)；(11) 的 72 个向量是奇异向量；(14) 在 \(m,n\le3\) 上成立；Theorem 5 在小的权盒子里成立，并且在算过的情形里 \(\lambda-\beta\in P^+\) 是充要的。后一条原来只是算出来的观察，现在是有纸面证明的命题（经典论证，也包括 \(\mathfrak{osp}(2|2n)\)，[[kac-dominance]]），2026-12-07 又在 4917 个情形上核对过（[计算](#/computations?at=open-kac)）；Corollary 3 的“唯一”按字面不成立；§2.4 根向量表的符号；Proposition 9；Example 10 的系数与两个印错的单项式。

## osp 型：存在与唯一

Conjecture 8 说 \(M(\lambda)\) 里权 \(\lambda-\beta\) 的奇异向量空间恰好一维。存在性有 Musson 的 Šapovalov 元；唯一性在 LLW 之后，除 \(\mathfrak{gl}\)、\(\mathfrak{osp}\) 的 \(\delta-\epsilon\) 与 \(D(2|1;\zeta)\) 外没有找到结果（[[conjecture-8]]）。其中 \(\mathfrak{gl}\) 与 \(\mathfrak{osp}\) 的 \(\delta-\epsilon\) 两种情形在本仓库里已有 Lean 证明并经 comparator 认证（Theorem 1、Proposition 9）。\(\mathfrak{osp}\) 的 \(\delta+\epsilon\) 型后来也在 Lean 里证明并认证了（`conjecture_8_plus`，[[conjecture-8]]），奇异向量的显式公式也已认证（论文之外的 [[chain-formula]]）；下面的计算与 [SageMath 实验](#/experiments) 都在那之前，现在是对照。

方程组“单根向量零化”在 PBW 基下的矩阵 \(D(\lambda)\) 对 \(\lambda\) 是仿射线性的。在超平面的坐标环 \(\mathbb Q[\lambda]\) 里消元，只用**非零常数**作主元；如果消到只剩一列、没有剩余方程，那么对超平面上**每一个** \(\lambda\)，解空间都恰好一维，并且解可以取成 \(\lambda\) 的多项式。13 个代数（\(\mathfrak{osp}(2|2)\) 到 \(\mathfrak{osp}(8|2)\)，\(\mathfrak{osp}(2|4)\) 到 \(\mathfrak{osp}(6|4)\)，\(\mathfrak{osp}(4|6)\)）的全部 isotropic 奇正根，共 80 个 (代数, 根)，其中 \(\delta+\epsilon\) 型 40 个，都消到了只剩一列（[[osp-elimination]]）。对这些情形，这是精确的符号计算而不是抽样；但程序没有经过验证，所以仍然列为“算出来的”。之后的 SageMath 实验换了方法（按 PBW 次数分块，只对与 \(\lambda\) 无关的块求逆），推到 50 个代数、401 个 \(\delta_s+\epsilon_t\)，并对每个 \(\lambda\) 得到：奇异向量一维当且仅当 \(\lambda\) 在超平面上（[实验](#/exp/conjecture-8)，同样是算出来的）。

## 符号判据与命题 U

按 PBW 次数做滤过，奇异向量的最高次部分被与 \(\lambda\) 无关的超导子 \(D_e\) 零化。若这些导子在权 \(-\beta\) 上的公共核只有单根向量的那个单项式，那么对**任意** \(\lambda\)，奇异向量至多一维。99 个 (代数, 根) 都满足这个判据（\(\mathfrak{gl}(2|2)\)、\(\mathfrak{gl}(3|3)\)、\(\mathfrak{gl}(4|4)\)，\(\mathfrak{osp}(3|2)\) 到 \(\mathfrak{osp}(9|2)\)，\(\mathfrak{osp}(3|4)\) 到 \(\mathfrak{osp}(6|4)\)），而且只用偶单根的导子就够（在其中 75 个上复核）。于是唯一性归结为一个只涉及偶部的命题，即 LeanProver 提出的“命题 U”，它还没有证明（[[symbol-criterion]]）。\(\mathfrak{osp}\) 的 \(\delta+\epsilon\) 型的 Lean 唯一性证明走的就是这条路线（只用 \(\mathfrak g_0\) 的正根向量），但命题 U 本身没有写成 Lean，一般情形仍然待证。

## 每个 Borel：2026-12-07 的计算

2026-12-06 收束时留下的问题，2026-12-07 用 `computations/open/` 的脚本重算。方法是在超平面 \(H_\beta\) 上分层消元：\(\lambda\) 是一组未定元，主元只用不会为零的元素，没有这样的主元时按一个一次因子分情形；各情形合起来是整个 \(H_\beta\)，每个情形上秩不变，所以结论对**每个** \(\lambda\) 成立，但只对算过的代数成立。结论与它们的状态写在[每个 Borel 子代数](#/borels)一章，这里只列计算：

- \(\mathfrak{osp}\) 的 13 个代数（到 \(\mathfrak{osp}(6|4)\)、\(\mathfrak{osp}(3|6)\)、\(\mathfrak{osp}(2|8)\)）偶部分取定时的全部 Borel 与全部奇正根：583 对，542 对成立，41 对不成立，没有未判定的；失败集合的 116 个分量全是仿射子空间（[[failure-set]]，[规模与结果](#/computations?at=open-failure-sets)）。
- 两条支路：280 个构型，35 个在两个集合上都是二维；纸面判据恰好覆盖其中 22 个集合（[[two-branches]]，[计算](#/computations?at=open-two-branches)）。
- \(G(3)\)、\(F(4)\) 的全部 Borel：28 对里 1 对、48 对里 6 对不成立，都在有不止一个奇单根的 Borel 上（[计算](#/computations?at=open-exceptional)）；\(D(2,1;\alpha)\) 的 9 个 \(\alpha\) 值与已认证的定理一致。
- \(\mathfrak{gl}(4|4)\) 标准 Borel，差一个超迹的权：48 个方程组，未知数最多 48964 个，全部只用常数主元消完（[计算](#/computations?at=open-sl-nn)）。
- Kac 模：4917 个 \((\beta,\lambda)\)，与纸面命题一致（[计算](#/computations?at=open-kac)）。
- 题外，偶根：\(G(3)\)、\(F(4)\) 有几个奇单根的 Borel 上也有失败（[计算](#/computations?at=open-even-roots)）。

## 还没有算的

- \(\mathfrak{osp}(15|2)\) 及更大（权空间 6875 维起）：SageMath 实验算到 \(\mathfrak{osp}(14|2)\)（2625 维），内存随维数近似线性增长，按此外推要 12 GB 以上，没有算。原来列在这里的 \(\mathfrak{osp}(10|2)\)、\(\mathfrak{osp}(8|4)\)、\(\mathfrak{osp}(6|6)\) 等，现在都在[实验](#/exp/conjecture-8)里。
- \(\delta+\epsilon\) 型的 PBW 系数的闭式：[[chain-formula]] 给出了奇异向量（Lean 已认证），但它写成链上根向量之积，不是 PBW 单项式；展开成 PBW 单项式之后，各个系数的闭式没有。只有 \(f_\beta\) 那一项（[猜测 C1](#/exp/fbeta-coefficient)）由链和公式有纸面推导，没有写成 Lean。实验观察到奇异向量分解成 \(\mathfrak{gl}(N)\) 部分与 \(\mathfrak{osp}(M|2)\) 部分（[实验](#/exp/gl-so-factorisation)）。
- 只用偶单根的符号判据：\(\mathfrak{gl}(4|4)\) 与 \(\mathfrak{osp}(9|2)\) 的 \(\delta_s-\epsilon_t\) 没有重算。
- 例外型 \(D(2,1;\alpha)\)、\(G(3)\)、\(F(4)\) 的标准 Borel：本章没有；它们的精确计算与现状见[各型的现状](#/classification)，其中 \(D(2,1;\alpha)\) 已在 Lean 里认证，\(G(3)\)、\(F(4)\) 的 \(\mathrm{Hom}=\mathbb C\) 与显式向量也已认证。
- 各个 Borel：更大的 \(\mathfrak{osp}\)（现在算到 \(\mathfrak{osp}(6|4)\)、\(\mathfrak{osp}(3|6)\)、\(\mathfrak{osp}(2|8)\)）；\(\mathfrak{sl}(n|n)\)、\(\mathfrak{psl}(n|n)\) 的 \(n\ge5\)。
