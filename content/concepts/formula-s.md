## 定义

取 \(\beta=\delta_s-\epsilon_t\)，\(\lambda=(a_m,\dots,a_1\mid b_1,\dots,b_n)\) 是 \(\beta\)-atypical 的。

- **(3)(4)**：对 \(\bar s\) 与 \(t\) 之间的指标，

\[
c_{\overline{s-k}}=a_s-a_{s-k}+k-1\quad(1\le k\le s-1),\qquad c_{t-k}=b_t-b_{t-k}-k\quad(1\le k\le t-1).
\]

- **(5)**：\(\mathcal A\) 是开区间 \((\bar s,t)\) 的全部子集 \(J=\{j_1<\dots<j_p\}\)，共 \(2^{s+t-2}\) 个。令 \(E_J=E_{t,j_p}E_{j_p,j_{p-1}}\cdots E_{j_1,\bar s}\)（\(J=\varnothing\) 时 \(E_J=E_{t,\bar s}\)）。\(\{E_J\}_{J\in\mathcal A}\) 是 \(U(\mathfrak n^-)_{-\beta}\) 的基。
- **(6)**：\(d_J=\prod_{\bar s<k<t,\ k\notin J}c_k\)。
- **(7)**：\(S_{-\beta}=\sum_{J\in\mathcal A}d_JE_J\)。

\(J\) 取满时 \(E_J=E_{t,t-1}\cdots E_{2,1}E_{1,\bar1}E_{\bar1,\bar2}\cdots E_{\overline{s-1},\bar s}\) 是领头项，系数为 \(1\)。

## 直观理解

\(E_J\) 是从 \(\bar s\) 沿全序一步步走到 \(t\) 的链，\(J\) 是途经的中间指标。系数对“跳过的位置”可乘：每跳过一个位置 \(k\)，乘一个 \(c_k\)。\(c_k\) 是 \(a_s-a_k\) 或 \(b_t-b_k\) 加上一个随位置等差变化的常数，那是 \(\rho\) 的贡献。不看论文的公式、直接解方程，也能从小情形读出这个形状（[[formula-checks]]）。

## 例子

论文的 Example 2：

- \(\beta=\delta_2-\epsilon_1\)，\(a_2+b_1+1=0\)：\(S_{-\beta}=E_{1\bar1}E_{\bar1\bar2}+(a_2-a_1)E_{1\bar2}\)。
- \(\beta=\delta_3-\epsilon_1\)，\(a_3+b_1+2=0\)：

\[
S_{-\beta}=E_{1\bar1}E_{\bar1\bar2}E_{\bar2\bar3}+(a_3-a_2)E_{1\bar1}E_{\bar1\bar3}+(a_3-a_1+1)E_{1\bar2}E_{\bar2\bar3}+(a_3-a_1+1)(a_3-a_2)E_{1\bar3}.
\]

- \(\beta=\delta_2-\epsilon_2\)，\(a_2+b_2=0\)：

\[
S_{-\beta}=E_{21}E_{1\bar1}E_{\bar1\bar2}+(a_2-a_1)E_{21}E_{1\bar2}+(b_2-b_1-1)E_{2\bar1}E_{\bar1\bar2}+(a_2-a_1)(b_2-b_1-1)E_{2\bar2}.
\]

这三个式子在 Lean 里也证明了：`example_2_1`、`example_2_2`、`example_2_3` {{lean:example_2_1}}，说的是定义 `S` 展开后就是论文印出的式子。它们是 \(U(\mathfrak{gl}(m|n))\) 里的恒等式，对任意 \(\lambda\) 成立，用处是检验可信定义。

## 在论文中的作用

这是论文的主公式。Theorem 1 说它给出奇异向量；Corollary 3 把 \(c_k\) 换成 \(U(\mathfrak h)\) 里的 \(C_k\)，得到 Šapovalov 元；Proposition 9 把它搬到 \(\mathfrak{osp}\)。

## 在形式化里

Lean 用位置记号：位置 \(r<m\) 时 `cCoeff` 是 \(\lambda_p-\lambda_r+(r-p-1)\)，\(r\ge m\) 时是 \(\lambda_q-\lambda_r-(q-r)\)；`EJ` 沿降序表 \(q,j_p,\dots,j_1,p\) 相乘；`S` 对 `Finset.Ioo p q` 的全部子集求和。仓库里的检验脚本另用论文的记号写了一遍 (3)(4)(6)，两套系数逐个相等。

## 出处

- LLW 2019 式 (3)–(7)、LLW 2019 Example 2。
