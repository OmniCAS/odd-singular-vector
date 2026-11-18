## 陈述

**Conjecture 8**（LLW 2019）. 设 \(\mathfrak g\) 是 basic 李超代数，\(\beta\) 是 isotropic 奇正根，权 \(\lambda\) 满足 \((\lambda+\rho,\beta)=0\)。则

\[
\mathrm{Hom}_{\mathfrak g}\big(M(\lambda-\beta),M(\lambda)\big)=\mathbb C .
\]

等价地：\(M(\lambda)\) 里权为 \(\lambda-\beta\) 的、被 \(\mathfrak n^+\) 零化的向量构成一维空间。

## 已知的部分

- **Hom 非零**：论文指出 Musson 已经用 Šapovalov 元证明了这一点（Musson 2017）。Musson 2013 的主定理给出 Šapovalov 元 \(\theta_\gamma=\sum_\pi e_{-\pi}H_\pi\) 的存在，它的定义要求 \(H_{\pi^0}=1\)（\(\pi^0\) 是把 \(\gamma\) 写成单根之和的那个划分），所以 \(\theta_\gamma v_\lambda^+\) 在超平面的每个权上都不为零。定理的条件是 Borel 为 distinguished 或 anti-distinguished，且 \(\gamma\) 由偶 Weyl 群的元素从一个单根变来；同一定理也说 \(\theta_\gamma\) 模去一个左理想唯一。
- **唯一**（对超平面上的每个 \(\lambda\)，包括退化的）：\(\mathfrak{gl}(m|n)\)（Theorem 1；Lean 里是 `theorem_1_unique` {{lean:theorem_1_unique}}）、\(\mathfrak{osp}\) 的 \(\delta_s-\epsilon_t\)（Proposition 9）、\(D(2|1;\zeta)\)（Cheng–Wang 2017 Lemma 2.3）。其余情形由 LLW 在 2019 年作为猜想提出。LeanProver 做过两次检索，没有找到之后解决它的文章；检索不完全，不能据此断言它仍然未解决。

## 常见误区

半单李代数的情形，\(\dim\mathrm{Hom}(M(\mu),M(\lambda))\le1\) 对所有 \(\mu,\lambda\) 成立（Dixmier 的书 7.6.6），证明用到 \(U(\mathfrak n^-)\) 没有零因子。超的情形 \(U(\mathfrak n^-)\) 有零因子（例如 \(E_{1\bar1}^2=0\)），这个证明不能照搬，所以 Conjecture 8 不是经典结果的直接推论。

## 计算的证据

- \(\mathfrak{osp}(M|2n)\) 的 13 个代数、80 个 (代数, 根)：超平面上每个权恰有一维奇异向量（[[osp-elimination]]，算出来的）。
- 唯一性可以归结为一个与 \(\lambda\) 无关、只涉及偶部的判据，在 99 个情形上成立（[[symbol-criterion]]，算出来的）。
- 用 Lean 的定义转写的 `lean/scripts/check_osp.py` 在 \(\beta=\delta_s+\epsilon_t\) 的 10 个随机 atypical 点上重算，每个点恰有一维（[计算](#/computations?at=osp-definitions)，算出来的）。

## Lean 里的状态

写成 Lean 的是 \(\mathfrak{osp}\) 与 \(\beta=\delta_s+\epsilon_t\) 的情形：`conjecture_8_plus` {{lean:conjecture_8_plus}} 说 \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))\) 是一维的。它是猜想，只有陈述。\(\beta=\delta_s-\epsilon_t\) 的情形是 [[proposition-9]]；例外型（\(D(2|1;\zeta)\)、\(G(3)\)、\(F(4)\)）没有写成 Lean。

## 在论文中的作用

论文最后提出的问题，把 Theorem 1 放进一般 basic 李超代数的框架里。相关的近期工作有 Musson 2026（KM 李超代数的 Šapovalov 元的系数，本站没有细读）。

## 出处

- LLW 2019 Conjecture 8。
- Musson 2017、Musson 2013、Musson 2026。
- Cheng–Wang 2017 Lemma 2.3。
