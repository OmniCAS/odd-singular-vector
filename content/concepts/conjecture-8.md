## 陈述

**Conjecture 8**（LLW 2019）. 设 \(\mathfrak g\) 是 basic 李超代数，\(\beta\) 是 isotropic 奇正根，权 \(\lambda\) 满足 \((\lambda+\rho,\beta)=0\)。则

\[
\mathrm{Hom}_{\mathfrak g}\big(M(\lambda-\beta),M(\lambda)\big)=\mathbb C .
\]

等价地：\(M(\lambda)\) 里权为 \(\lambda-\beta\) 的、被 \(\mathfrak n^+\) 零化的向量构成一维空间。

## 已知的部分

- **Hom 非零**：论文指出 Musson 已经用 Šapovalov 元证明了这一点（Musson 2017）。Musson 2013 的主定理给出 Šapovalov 元 \(\theta_\gamma=\sum_\pi e_{-\pi}H_\pi\) 的存在，它的定义要求 \(H_{\pi^0}=1\)（\(\pi^0\) 是把 \(\gamma\) 写成单根之和的那个划分），所以 \(\theta_\gamma v_\lambda^+\) 在超平面的每个权上都不为零。定理的条件是 Borel 为 distinguished 或 anti-distinguished，且 \(\gamma\) 由偶 Weyl 群的元素从一个单根变来；同一定理也说 \(\theta_\gamma\) 模去一个左理想唯一。
- **唯一**（对超平面上的每个 \(\lambda\)，包括退化的）：\(\mathfrak{gl}(m|n)\)（Theorem 1；Lean 里是 `theorem_1_unique` {{lean:theorem_1_unique}}）、\(\mathfrak{osp}\) 的 \(\delta_s-\epsilon_t\)（Proposition 9；Lean 里是 `prop_9_hom` {{lean:prop_9_hom}}）、\(D(2|1;\zeta)\)（Cheng–Wang 2017 Lemma 2.3；本仓库的 Lean 里也已证，`d21_hom` {{lean:d21_hom}}）。其余情形由 LLW 在 2019 年作为猜想提出。LeanProver 做过两次检索，没有找到之后解决它的文章；检索不完全，不能据此断言它仍然未解决。
- **本仓库的 Lean 证明**：\(\mathfrak{osp}(2M+1|2N)\) 与 \(\mathfrak{osp}(2M|2N)\)（标准 Borel）的 \(\delta_s+\epsilon_t\)，存在与唯一都已证并经 comparator 认证（`conjecture_8_plus` {{lean:conjecture_8_plus}}，见下面“Lean 里的状态”）。奇异向量还有显式公式，也已认证：[[chain-formula]]。例外型 \(D(2,1;\alpha)\)（标准 Borel，四个奇正根 \(\epsilon_1\pm\epsilon_2\pm\epsilon_3\)）也已证并认证：奇异向量由 \(\mathfrak{sl}(2)\) 的移位 Casimir 元作用在 \(f_\beta v_\lambda^+\) 上给出，处处非零，在超平面上张成（`d21_hom` {{lean:d21_hom}}，[登记表](#/lean/item/d21)）。例外型 \(G(3)\)（标准 Borel，七个奇正根 \(\delta+\mu\)，包括非迷向的 \(\delta\)）也已证并认证：超平面上奇异向量恰好一维、\(\mathrm{Hom}=\mathbb C\)，超平面之外为零（`g3_hom` {{lean:g3_hom}}，[登记表](#/lean/item/g3)）；它的显式向量（\(G_2\) 的移位 Casimir 之积作用在 \(f_\beta v_\lambda\) 上）也已认证：处处非零，超平面上张成（`g3W_spans` {{lean:g3W_spans}}，[登记表](#/lean/item/g3-formula)）。例外型 \(F(4)\)（标准 Borel，八个奇正根 \(\tfrac12(\delta\pm\epsilon_1\pm\epsilon_2\pm\epsilon_3)\)，都迷向）同样已证并认证（`f4_hom` {{lean:f4_hom}}，[登记表](#/lean/item/f4)），显式向量（\(\mathfrak{so}(7)\) 的移位 Casimir 之积）也已认证：五个根上处处非零，另三个根上恰在 \((\lambda+\rho_{\mathfrak{so}(7)},\bar\beta)=0\) 上为零，非零处张成（`f4W_spans` {{lean:f4W_spans}}，[登记表](#/lean/item/f4-formula)）；那三个根上 \(W\) 是一个线性型乘处处非零的 \(v(\lambda)\)，线性型为零处由 \(v(\lambda)\) 张成，也已认证（`f4W_div` {{lean:f4W_div}}）；“\(v(\lambda)\) 是沿 \(\beta\) 的导数的倍数”只有纸面证明。所以在标准 Borel 下，Conjecture 8 对每个 basic 型都已在 Lean 里证明并认证。

## 常见误区

半单李代数的情形，\(\dim\mathrm{Hom}(M(\mu),M(\lambda))\le1\) 对所有 \(\mu,\lambda\) 成立（Dixmier 的书 7.6.6），证明用到 \(U(\mathfrak n^-)\) 没有零因子。超的情形 \(U(\mathfrak n^-)\) 有零因子（例如 \(E_{1\bar1}^2=0\)），这个证明不能照搬，所以 Conjecture 8 不是经典结果的直接推论。

在标准 Borel 下，Conjecture 8 对每个 basic 型都在 Lean 里证明了，但这不是论文 Conjecture 8 的全部：论文没有限定 Borel。对 \(\mathfrak{gl}(m|n)\) 的每个 Borel，它也成立（纸面证明）；按任意 Borel 来读，它的结论在 \(D(2,1;\alpha)\) 单根全是奇根的那个 Borel 上不成立（那里奇异向量至少二维，已在 Lean 里认证，[登记表](#/lean/item/d21-mixed)；恰好二维是纸面证明），在 \(\mathfrak{osp}\) 的一些有几个奇单根的 Borel 上也不成立（算出来的），见[第 10 章](#/borels)。

## 计算的证据

下面的计算都早于 Lean 的证明。对 \(\mathfrak{osp}\) 的 \(\delta_s+\epsilon_t\)，它们现在是另一套实现给出的对照，不再是唯一的证据。

- SageMath 实验：50 个代数（最大到 \(\mathfrak{osp}(14|2)\)、\(\mathfrak{osp}(10|8)\)、\(\mathfrak{osp}(6|12)\)）的全部 \(\delta_s+\epsilon_t\)，共 401 个 (代数, 根)，最大的权空间 2625 维：对**每个** \(\lambda\)，权 \(\lambda-\beta\) 的奇异向量在 \((\lambda+\rho,\beta)=0\) 时恰好一维，否则为零（[实验](#/exp/conjecture-8)，算出来的）。28 个情形的奇异向量逐项写在[案例](#/cases)里。
- \(\mathfrak{osp}(M|2n)\) 的 13 个代数、80 个 (代数, 根)：超平面上每个权恰有一维奇异向量（[[osp-elimination]]，算出来的）。
- 唯一性可以归结为一个与 \(\lambda\) 无关、只涉及偶部的判据，在 99 个情形上成立（[[symbol-criterion]]，算出来的）。
- 用 Lean 的定义转写的 `lean/scripts/check_osp.py` 在 \(\beta=\delta_s+\epsilon_t\) 的 10 个随机 atypical 点上重算，每个点恰有一维（[计算](#/computations?at=osp-definitions)，算出来的）。

## Lean 里的状态

对 \(\mathfrak{osp}\)（标准 Borel），两类 isotropic 奇正根都已证并认证：

- \(\beta=\delta_s-\epsilon_t\)：`prop_9_hom` {{lean:prop_9_hom}} 说 \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\)，由 [[proposition-9]] 的唯一性得到。
- \(\beta=\delta_s+\epsilon_t\)：`conjecture_8_plus` {{lean:conjecture_8_plus}} 是同样的陈述，\(\mathfrak{osp}(2M+1|2N)\) 与 \(\mathfrak{osp}(2M|2N)\) 写在一条里。它由[存在性](#/lean/item/conj-8-plus-exists)与两个系列的唯一性（[\(\mathfrak{osp}(2M+1|2N)\)](#/lean/item/conj-8-plus-unique-b)、[\(\mathfrak{osp}(2M|2N)\)](#/lean/item/conj-8-plus-unique-d)）合起来得到；唯一性对任意权成立，不要求 atypical。

两半的证明思路：

- **唯一**：按 \(\delta\)-次数分次，权 \(\lambda-\beta\) 的向量落在次数 \(-1\)；取首项符号，只用 \(\mathfrak g_0=\mathfrak{gl}(N)\oplus\mathfrak{so}\) 的正根向量列出符号方程，借 \(\mathfrak n_0^+\) 的一般元消元，得到首项是由权决定的单项式，于是两个奇异向量成比例。这与 [[symbol-criterion]] 的思路相同，在这一类根上对所有的 \(M,N\) 做完了。\(\mathfrak{osp}(2M|2N)\) 在 Dynkin 图的分叉处要多一条方程。
- **存在**：先用 \(\mathfrak{osp}\) 的 Casimir 算子说明只需被 \(\mathfrak g_0\) 的正部分零化；再用 \(\mathfrak{gl}(N)\) 与 \(\mathfrak{so}\) 的 Casimir 算子的乘积构造这样的向量；构造可能退化为零，就沿直线 \(\lambda+\tau\beta\) 取极限。这个乘积展开就是 [[chain-formula]]。

范围与限制：

- 认证的是 Lean 里的陈述；它与论文的对应依赖于 [[osp]] 的定义（根向量矩阵、Verma 模、atypical 条件），与 Proposition 9 用的是同一套。
- 同态的存在本来是已知的（Musson 的 Šapovalov 元，见“已知的部分”）；Lean 的存在性证明不走那条路。
- **奇异向量有显式公式，而且已认证**：[[chain-formula]]（`chain_plus_weight` {{lean:chain_plus_weight}}、`chain_plus_primitive` {{lean:chain_plus_primitive}} 等）。\(\mathfrak{osp}(2M+1|2N)\) 时它处处非零，就是那个唯一的奇异向量（`chain_plus_ne_zero_odd` {{lean:chain_plus_ne_zero_odd}}）。\(\mathfrak{osp}(2M|2N)\) 时它在 \(l_t\ne0\) 处是那个唯一的奇异向量，恰在 \(l_t=0\) 上为零（`chain_plus_eq_zero_iff_even` {{lean:chain_plus_eq_zero_iff_even}}）；非零处它张成全部奇异向量（`chain_plus_unique` {{lean:chain_plus_unique}}）；在 \(l_t=0\) 上，链和沿 \(\beta\) 的导数给出奇异向量并且张成（`dchain_plus_singular` {{lean:dchain_plus_singular}}、`dchain_plus_unique` {{lean:dchain_plus_unique}}）。所以每个 atypical 权上都有认证过的显式张成向量。`conjecture_8_plus` 这条定理本身证明于公式之前，存在性靠取极限，所以单看它的证明读不出公式。
- 链和公式写成链上根向量之积，不是 PBW 单项式；按 PBW 单项式逐项写出的系数，仍然只有论文的 [[example-10]] 与 SageMath 写出的[案例](#/cases)。[猜测 C1](#/exp/fbeta-coefficient) 说的 \(f_\beta\) 那一项，由链和公式有纸面推导，没有写成 Lean。
- \(\mathfrak{gl}(m|n)\) 的情形是 Theorem 1。例外型里，\(D(2|1;\zeta)\)（即 \(D(2,1;\alpha)\)）的标准 Borel 已在 Lean 里证明并认证（`d21_hom` {{lean:d21_hom}}），它的唯一性是 Cheng–Wang 的已知结果；\(G(3)\) 与 \(F(4)\) 的标准 Borel 也已证并认证（`g3_hom` {{lean:g3_hom}}、`f4_hom` {{lean:f4_hom}}），它们的显式向量也已认证（`g3W_spans` {{lean:g3W_spans}}、`f4W_spans` {{lean:f4W_spans}}），连同 \(F(4)\) 三个根上为零处用的 \(v(\lambda)\)（`f4W_div` {{lean:f4W_div}}）；只有“\(v(\lambda)\) 是导数的倍数”这一句是纸面证明（LeanProver 的证明稿，经另一个模型实例审稿，没有经过人审查）。标准 Borel 之外：\(D(2,1;\alpha)\) 另两个只有一个奇单根的 Borel 与 \(F(4)\) 的第二个也已认证（`d21k_hom` {{lean:d21k_hom}}、`f4ii_hom` {{lean:f4ii_hom}}）；\(F(4)\) 的第三个有六个根是纸面证明，另两个根是计算；\(\mathfrak{gl}(m|n)\) 的每个 Borel 都成立（纸面证明）；有几个奇单根的 Borel 一般不成立（\(D(2,1;\alpha)\) 的例子是纸面证明，\(\mathfrak{osp}\) 的是算出来的，见[第 10 章](#/borels)）。各型逐个列在[分类与现状](#/classification)。所以不能说论文的 Conjecture 8 已经完全证明，它也没有全部形式化。

## 在论文中的作用

论文最后提出的问题，把 Theorem 1 放进一般 basic 李超代数的框架里。相关的近期工作有 Musson 2026（KM 李超代数的 Šapovalov 元的系数，本站没有细读）。

## 出处

- LLW 2019 Conjecture 8。
- Musson 2017、Musson 2013、Musson 2026。
- Cheng–Wang 2017 Lemma 2.3。
