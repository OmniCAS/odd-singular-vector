## 陈述

**Theorem 1**（LLW 2019）. 设 \(\beta=\delta_s-\epsilon_t\)，\(\lambda\) 是 \(\beta\)-atypical 的权。则 \(S_{-\beta}v_\lambda^+\) 是 \(M(\lambda)\) 中权为 \(\lambda-\beta\) 的奇异向量，并且在相差非零标量的意义下唯一。特别地

\[
\mathrm{Hom}_{\mathfrak g}\big(M(\lambda-\beta),M(\lambda)\big)=\mathbb C .\tag{1}
\]

## 证明的结构

**奇异性。** 只要验证单根向量零化 \(S_{-\beta}v\)。对偶单根向量 \(E_{j-1,j}\)，把 \(\mathcal A\) 按“\(j-1\)、\(j\) 是否在 \(J\) 里”四个一组，每组的贡献是同一个向量乘一个标量，标量是 \(c\) 之间的线性恒等式，例如 \(b_{j-1}-b_j+1-c_j+c_{j-1}=0\)。对奇单根向量 \(E_{\bar11}\)，标量恰好是 \(a_s+b_t+s-t\)，这是唯一用到 atypical 的地方。

**唯一性。** 设 \(S'=\sum_Jz_JE_J\) 使 \(S'v\) 被 \(\mathfrak n^+\) 零化。减去 \(S_{-\beta}\) 的倍数，使领头系数为零（(8)），再对 \(|J|\) 从大到小归纳：从 \(t-1\) 往下第一个不在 \(J\) 里的位置给出一个单根向量，它给出的方程里 \(z_J\) 的系数是 \(\pm1\)，其余的 \(z\) 已经是零。这一步要从向量等式读出系数，默认了 \(M(\lambda)\) 在权 \(\lambda-\beta+\alpha\)（\(\alpha\) 是单根）的权空间上有 PBW 基，即这些权空间里的有序单项式线性无关。

## 例子

\(\mathfrak{gl}(1|1)\)：\(S_{-\beta}=E_{1\bar1}\)，权 \(\lambda-\beta\) 的子空间一维，结论就是 [[verma-module]] 一页上的计算。

## 在论文中的作用

论文的主定理。直接推论是 Corollary 3（[[shapovalov-element]]）；Theorem 5 把它下降到 Kac 模；Proposition 9 是 \(\mathfrak{osp}\) 里的同一个公式。

## Lean 里的状态

拆成六个命题，另加超平面之外的两个。每个命题旁边标出它现在的状态，取自形式化清单：

- `primitive_S_smul_hwv` {{lean:primitive_S_smul_hwv}}：atypical 时 \(S_{-\beta}v_\lambda^+\) 被 \(\mathfrak n^+\) 零化。
- `hasWeight_S_smul_hwv` {{lean:hasWeight_S_smul_hwv}}：它的权是 \(\lambda-\beta\)（对任意 \(\lambda\)）。
- `hwv_ne_zero` {{lean:hwv_ne_zero}}：\(v_\lambda^+\ne0\)。
- `theorem_1_singular` {{lean:theorem_1_singular}}：\(S_{-\beta}v_\lambda^+\ne0\)，所以它是奇异向量。
- `theorem_1_unique` {{lean:theorem_1_unique}}：唯一。
- `theorem_1_hom` {{lean:theorem_1_hom}}：式 (1)。
- `theorem_1_off` {{lean:theorem_1_off}}、`theorem_1_hom_off` {{lean:theorem_1_hom_off}}：论文之外的另一半。\(\lambda\) 不是 \(\beta\)-atypical 时，\(M(\lambda)\) 里没有权为 \(\lambda-\beta\) 的非零奇异向量，\(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=0\)。证明是经典的 Casimir 论证：\(\Omega=\sum_{i,j}(-1)^{|j|}E_{ij}E_{ji}\) 在中心里，在 \(M(\lambda)\) 与权 \(\lambda-\beta\) 的奇异向量上的标量之差是 \(2(a_s+b_t+s-t)\)。所以对 \(\mathfrak{gl}(m|n)\)，二分是完整的：超平面上恰好一维，超平面之外为零（[登记表](#/lean/item/thm-1-off)）。

前两个是 \(U(\mathfrak{gl}(m|n))\) 里的恒等式，不需要 PBW，证明走另一条路（[[lean-recursion]]）；单凭它们不能排除 \(S_{-\beta}v_\lambda^+=0\)（在零模里它们平凡地成立）。“非零”要一个能把向量分辨出来的模，即 Verma 模的一个具体模型；“唯一”与 Hom 还要用到 [[super-pbw|PBW]] 的“张成”一半：\(M(\lambda)\) 的权空间由有序单项式张成，权 \(\lambda-\beta\) 的向量是“链”的组合。形式化里这两样分别是[模型](#/lean/item/model)与[张成与权](#/lean/item/span)两个条目；唯一性在模型里按行取系数，与论文对 \(|J|\) 的归纳是同一个三角结构。另外，公式与唯一性在 \(m+n\le7\) 的全部 126 种情形、以及 \(m+n\le5\) 的整权盒子里的全部 atypical 权上核对过（[[formula-checks]]，算出来的）。

## 出处

- LLW 2019 Theorem 1、LLW 2019 式 (1)、LLW 2019 式 (8)。
- Serganova 1996 Lemma 5.4（Hom 空间非零的较早的间接证明，论文提到）。
