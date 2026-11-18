## 陈述

**Proposition 9**（LLW 2019）. 设 \(\mathfrak g=\mathfrak{osp}(2m|2n)\) 或 \(\mathfrak{osp}(2m+1|2n)\)，\(\beta=\delta_s-\epsilon_t\)。约定 \(\epsilon_{\bar i}:=\delta_i\)，令

\[
e_J=e_{\epsilon_t-\epsilon_{j_p}}e_{\epsilon_{j_p}-\epsilon_{j_{p-1}}}\cdots e_{\epsilon_{j_1}-\epsilon_{\bar s}},\qquad S_{-\beta}=\sum_{J\in\mathcal A}d_Je_J,
\]

\(d_J\) 同 (6)。若 \(\lambda\) 是 \(\beta\)-atypical 的，则 \(S_{-\beta}v_\lambda^+\) 是 \(M(\lambda)\) 中权为 \(\lambda-\beta\) 的奇异向量，在相差标量的意义下唯一。

## 直观理解

\(\delta_s-\epsilon_t\) 和它下面的单根都是 \(T_{a,b}\) 张成的那份 \(\mathfrak{gl}(N|M)\) 的根。所以 \(E_{a,b}\mapsto T_{a,b}\) 把 Theorem 1 的公式搬过来，Theorem 1 “被 \(\mathfrak n^+\) 零化”的一半（它对任意模成立）直接可用。其余的正根向量（\(P_{a,b}\)、\(R^+_a\)）张成的空间与这份 \(\mathfrak{gl}\) 的括号封闭；它们零化 \(v\)，所以也零化 \(S_{-\beta}v\)。这就是论文“同 Theorem 1 的证明”的内容，Lean 里的证明正是这样走的。

## 证据与范围

论文的证明只有一句“同 Theorem 1 的证明”。计算核对：\(\mathfrak{osp}(2|2)\) 到 \(\mathfrak{osp}(7|2)\)、\(\mathfrak{osp}(2|4)\) 到 \(\mathfrak{osp}(6|4)\) 的全部 \(\delta_s-\epsilon_t\)，在随机的 atypical 权上，公式给出奇异向量且唯一（[计算](#/computations?at=proposition-9)）。在这些代数的全部 isotropic 根上，[[osp-elimination]] 还给出了对超平面上每个权的唯一性。仓库里的 `lean/scripts/check_osp.py` 用 Lean 的定义在 \(N+M\le4\) 的 30 个情形上核对了全部四条，包括非零与唯一（[计算](#/computations?at=osp-definitions)）。

## Lean 里的状态

- `prop_9_primitive` {{lean:prop_9_primitive}}、`prop_9_weight` {{lean:prop_9_weight}}：\(\beta\)-atypical 时 \(S_{-\beta}v_\lambda^+\) 被 \(\mathfrak n^+\) 零化，权为 \(\lambda-\beta\)。
- `hwvO_ne_zero` {{lean:hwvO_ne_zero}}、`prop_9_singular` {{lean:prop_9_singular}}、`prop_9_unique` {{lean:prop_9_unique}}：\(v_\lambda^+\ne0\)，\(S_{-\beta}v_\lambda^+\ne0\)，唯一。它们需要 \(\mathfrak{osp}\) 的 Verma 模的一个模型（\(\mathfrak{gl}\) 的情形见[模型](#/lean/item/model)）。

## 在论文中的作用

说明 Conjecture 8 对 \(\mathfrak{osp}\) 的一半奇根成立。

## 出处

- LLW 2019 Proposition 9。
