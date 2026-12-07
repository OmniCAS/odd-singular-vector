## 定义

设 \(\lambda\in P^+\)，\(L^0(\lambda)\) 是最高权为 \(\lambda\) 的有限维不可约 \(\mathfrak g_0\)-模。让 \(\mathfrak g_1\) 平凡地作用，得到 \(\mathfrak g_0\oplus\mathfrak g_1\)-模，再诱导：

\[
K(\lambda)=\mathrm{Ind}_{\mathfrak g_0\oplus\mathfrak g_1}^{\mathfrak g}L^0(\lambda).\tag{9}
\]

它是有限维的，作为 \(\mathfrak g_0\)-模同构于 \(\Lambda(\mathfrak g_{-1})\otimes L^0(\lambda)\)。论文使用“众所周知”的描述

\[
K(\lambda)=M(\lambda)/I_\lambda,\tag{10}
\]

其中 \(I_\lambda\) 是由奇异向量 \(E_{\overline{i-1},\bar i}^{\,a_i-a_{i-1}+1}v_\lambda^+\)（\(1<i\le m\)）与 \(E_{j+1,j}^{\,b_j-b_{j+1}+1}v_\lambda^+\)（\(1\le j<n\)）生成的子模（(11)）。另记 \(J_\lambda\) 为由 \(E_{\overline{i-1},\bar i}v_\lambda^+\) 与 \(E_{j+1,j}v_\lambda^+\) 生成的 \(\mathfrak n^-\)-子模（(12)）。

## Lemma 4

(1) 偶的负根向量作用在 \(v_\lambda^+\) 上落在 \(J_\lambda\) 里：同在偶块或同在奇块的 \(i>j\)，\(E_{ij}v_\lambda^+\in J_\lambda\)。(2) \(E_{t,\bar s}v_\lambda^+\notin J_\lambda\)。(2) 的证明用 PBW：\(U(\mathfrak n^-)=U(\mathfrak n^-_{\bar1})\oplus U(\mathfrak n^-)\mathfrak n^-_{\bar0}\)，而 \(E_{t,\bar s}\in U(\mathfrak n^-_{\bar1})\)。原文这里把 \(\mathfrak n^-_{\bar1}\) 印成了 \(\mathfrak n^+_{\bar1}\)（[勘误 3](#/errata)）。

## 直观理解

\(I_\lambda\) 杀掉的是偶部方向上“超出有限维”的部分，剩下的 \(K(\lambda)\) 只在奇方向 \(\mathfrak g_{-1}\) 上自由；\(\mathfrak g_{-1}\) 是交换的奇空间，所以长成外代数。

## 例子

- \(\mathfrak{gl}(1|1)\)：\(\mathfrak g_0=\mathfrak h\)，\(L^0(\lambda)\) 一维，\(K(\lambda)=M(\lambda)\) 是二维的。
- \(\mathfrak{gl}(2|1)\)，\(\lambda=(a_2,a_1\mid b_1)\in P^+\)：\(\Lambda(\mathfrak g_{-1})\) 四维，\(L^0(\lambda)\) 是 \(a_2-a_1+1\) 维，所以 \(\dim K(\lambda)=4(a_2-a_1+1)\)。

## 在论文中的作用

Theorem 5 在 \(K(\lambda)\) 里找奇异向量：先证 \(S_{-\beta}v\notin J_\lambda\supseteq I_\lambda\)，所以它在商里不为零。(11) 的向量是奇异向量，在 72 个情形上经计算核对（[计算](#/computations?at=kac-modules)）。

\(K(\lambda)\) 里权 \(\lambda-\beta\) 的奇异向量的维数（\((\lambda+\rho,\beta)=0\) 且 \(\lambda-\beta\in P^+\) 时为 1，否则为 0）有一个用 (9) 的短证明，对 \(\mathfrak{osp}(2|2n)\) 同样成立（[[kac-dominance]]，纸面证明，经典论证）；它不给出 \(S_{-\beta}v\) 在 \(K(\lambda)\) 里不为零。

## Lean 里的状态

没有写成 Lean，也不计划：(10) 与 (9) 一致、上面的维数命题，都依赖 \(\mathfrak g_0\) 的有限维表示论，形式化里没有。

## 出处

- LLW 2019 §2.3、LLW 2019 式 (9)–(12)、LLW 2019 Lemma 4。
