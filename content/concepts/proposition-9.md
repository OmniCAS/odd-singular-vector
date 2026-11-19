## 陈述

**Proposition 9**（LLW 2019）. 设 \(\mathfrak g=\mathfrak{osp}(2m|2n)\) 或 \(\mathfrak{osp}(2m+1|2n)\)，\(\beta=\delta_s-\epsilon_t\)。约定 \(\epsilon_{\bar i}:=\delta_i\)，令

\[
e_J=e_{\epsilon_t-\epsilon_{j_p}}e_{\epsilon_{j_p}-\epsilon_{j_{p-1}}}\cdots e_{\epsilon_{j_1}-\epsilon_{\bar s}},\qquad S_{-\beta}=\sum_{J\in\mathcal A}d_Je_J,
\]

\(d_J\) 同 (6)。若 \(\lambda\) 是 \(\beta\)-atypical 的，则 \(S_{-\beta}v_\lambda^+\) 是 \(M(\lambda)\) 中权为 \(\lambda-\beta\) 的奇异向量，在相差标量的意义下唯一。

## 直观理解

\(\delta_s-\epsilon_t\) 和它下面的单根都是 \(T_{a,b}\) 张成的那份 \(\mathfrak{gl}(N|M)\) 的根。所以 \(E_{a,b}\mapsto T_{a,b}\) 把 Theorem 1 的公式搬过来，Theorem 1 “被 \(\mathfrak n^+\) 零化”的一半（它对任意模成立）直接可用。其余的正根向量（\(P_{a,b}\)、\(R^+_a\)）张成的空间与这份 \(\mathfrak{gl}\) 的括号封闭；它们零化 \(v\)，所以也零化 \(S_{-\beta}v\)。这是论文“同 Theorem 1 的证明”的直接落实。

非零与唯一，Lean 里的证明没有为 \(\mathfrak{osp}\) 重做 PBW，而是化到 \(\mathfrak{gl}(N|M)\)。**非零**：把 \(\mathfrak{osp}\) 看成 \(\mathfrak{gl}(V)\) 的子代数，\(V\) 的基排好次序后正根向量都是上三角的，于是 Theorem 1 用过的 Verma 模模型（推广到任意奇偶序列）也是 \(\mathfrak{osp}\) 的模；把 \(\mathfrak{gl}(N|M)\) 那一块之外的变量设为零，\(S_{-\beta}v\) 变成 \(\mathfrak{gl}(N|M)\) 模型里的 \(S\,\mathrm{vac}\ne0\)。**唯一**：\(C=\sum_aT_{a,a}\) 在 \(U(\mathfrak{gl}(N|M))v\) 上是标量，\(\mathfrak{gl}\) 之外的负根向量（\(Q_{a,b}\)、\(R^-_a\)）都把它的特征值降低；\(\beta\) 的坐标和为 0，所以权 \(\lambda-\beta\) 的向量落在 \(U(\mathfrak{gl}(N|M))v\) 里（特征零），Theorem 1 唯一性的论证照搬。

## 证据与范围

论文的证明只有一句“同 Theorem 1 的证明”；现在整个命题在 Lean 里已证并经 comparator 认证（见下一节）。写 Lean 之前做过的计算核对：\(\mathfrak{osp}(2|2)\) 到 \(\mathfrak{osp}(7|2)\)、\(\mathfrak{osp}(2|4)\) 到 \(\mathfrak{osp}(6|4)\) 的全部 \(\delta_s-\epsilon_t\)，在随机的 atypical 权上，公式给出奇异向量且唯一（[计算](#/computations?at=proposition-9)）。在这些代数的全部 isotropic 根上，[[osp-elimination]] 还给出了对超平面上每个权的唯一性。仓库里的 `lean/scripts/check_osp.py` 用 Lean 的定义在 \(N+M\le4\) 的 30 个情形上核对了全部四条，包括非零与唯一（[计算](#/computations?at=osp-definitions)）。

## Lean 里的状态

- `prop_9_primitive` {{lean:prop_9_primitive}}、`prop_9_weight` {{lean:prop_9_weight}}：\(\beta\)-atypical 时 \(S_{-\beta}v_\lambda^+\) 被 \(\mathfrak n^+\) 零化，权为 \(\lambda-\beta\)。
- `hwvO_ne_zero` {{lean:hwvO_ne_zero}}、`prop_9_singular` {{lean:prop_9_singular}}：\(v_\lambda^+\ne0\)；\(S_{-\beta}v_\lambda^+\) 是奇异向量（非零、被 \(\mathfrak n^+\) 零化、权为 \(\lambda-\beta\)）。证明见[存在性](#/lean/item/prop-9-singular)，借用的是 \(\mathfrak{gl}\) 的[模型](#/lean/item/model)。
- `prop_9_unique` {{lean:prop_9_unique}}、`prop_9_hom` {{lean:prop_9_hom}}：权为 \(\lambda-\beta\)、被 \(\mathfrak n^+\) 零化的向量都是 \(S_{-\beta}v_\lambda^+\) 的倍数；\(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\)，即 [[conjecture-8]] 对 \(\mathfrak{osp}\) 的根 \(\delta_s-\epsilon_t\) 成立。证明见[唯一性](#/lean/item/prop-9-unique)。

陈述都在 \(\mathbb C\) 上。内部定理里，非零对任意域成立，唯一与 Hom 用到特征零。

## 在论文中的作用

说明 Conjecture 8 对 \(\mathfrak{osp}\) 的一半 isotropic 奇正根（\(\delta_s-\epsilon_t\)）成立，并且有与 \(\mathfrak{gl}\) 相同的公式。另一半（\(\delta_s+\epsilon_t\)）论文只给了 [[example-10]] 一个例子；它的一维性后来在 Lean 里证明并认证了（[[conjecture-8]]），奇异向量的显式公式也有了：论文之外的 [[chain-formula]] 对两类根是同一个式子，已认证。对 \(\delta_s-\epsilon_t\)，它与这里的公式不是逐项相同的表达式，但链和向量处处非零并张成奇异向量（Lean 已认证），所以两者给出同一条线。

## 出处

- LLW 2019 Proposition 9。
