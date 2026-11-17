## 陈述

**Proposition 9**（LLW 2019）. 设 \(\mathfrak g=\mathfrak{osp}(2m|2n)\) 或 \(\mathfrak{osp}(2m+1|2n)\)，\(\beta=\delta_s-\epsilon_t\)。约定 \(\epsilon_{\bar i}:=\delta_i\)，令

\[
e_J=e_{\epsilon_t-\epsilon_{j_p}}e_{\epsilon_{j_p}-\epsilon_{j_{p-1}}}\cdots e_{\epsilon_{j_1}-\epsilon_{\bar s}},\qquad S_{-\beta}=\sum_{J\in\mathcal A}d_Je_J,
\]

\(d_J\) 同 (6)。若 \(\lambda\) 是 \(\beta\)-atypical 的，则 \(S_{-\beta}v_\lambda^+\) 是 \(M(\lambda)\) 中权为 \(\lambda-\beta\) 的奇异向量，在相差标量的意义下唯一。

## 直观理解

\(\delta_s-\epsilon_t\) 和它下面的单根 \(\delta_{i+1}-\delta_i\)、\(\delta_1-\epsilon_1\)、\(\epsilon_j-\epsilon_{j+1}\) 都是一个 \(\mathfrak{gl}\) 型 Levi 子代数的根；另一个单根向量（如 \(e_{\epsilon_{m-1}+\epsilon_m}\)）因为权的原因自动零化 \(S_{-\beta}v\)：\(\lambda-\beta+\epsilon_{m-1}+\epsilon_m\) 不是 \(M(\lambda)\) 的权。这大概就是论文“同 Theorem 1 的证明”的意思。这是本站的解释，没有形式化。

## 证据与范围

论文的证明只有一句“同 Theorem 1 的证明”。计算核对：\(\mathfrak{osp}(2|2)\) 到 \(\mathfrak{osp}(7|2)\)、\(\mathfrak{osp}(2|4)\) 到 \(\mathfrak{osp}(6|4)\) 的全部 \(\delta_s-\epsilon_t\)，在随机的 atypical 权上，公式给出奇异向量且唯一（[计算](#/computations?at=proposition-9)）。在这些代数的全部 isotropic 根上，[[osp-elimination]] 还给出了对超平面上每个权的唯一性。

## 在论文中的作用

说明 Conjecture 8 对 \(\mathfrak{osp}\) 的一半奇根成立。

## 出处

- LLW 2019 Proposition 9。
