## Definition

Take \(\beta=\delta_s-\epsilon_t\), and let \(\lambda=(a_m,\dots,a_1\mid b_1,\dots,b_n)\) be \(\beta\)-atypical.

- **(3)(4)**: for the indices between \(\bar s\) and \(t\),

\[
c_{\overline{s-k}}=a_s-a_{s-k}+k-1\quad(1\le k\le s-1),\qquad c_{t-k}=b_t-b_{t-k}-k\quad(1\le k\le t-1).
\]

- **(5)**: \(\mathcal A\) is the set of all subsets \(J=\{j_1<\dots<j_p\}\) of the open interval \((\bar s,t)\), \(2^{s+t-2}\) in number. Put \(E_J=E_{t,j_p}E_{j_p,j_{p-1}}\cdots E_{j_1,\bar s}\) (for \(J=\varnothing\), \(E_J=E_{t,\bar s}\)). Then \(\{E_J\}_{J\in\mathcal A}\) is a basis of \(U(\mathfrak n^-)_{-\beta}\).
- **(6)**: \(d_J=\prod_{\bar s<k<t,\ k\notin J}c_k\).
- **(7)**: \(S_{-\beta}=\sum_{J\in\mathcal A}d_JE_J\).

When \(J\) is the full interval, \(E_J=E_{t,t-1}\cdots E_{2,1}E_{1,\bar1}E_{\bar1,\bar2}\cdots E_{\overline{s-1},\bar s}\) is the leading term, with coefficient \(1\).

## Intuition

\(E_J\) is a chain that goes from \(\bar s\) to \(t\) along the total order, and \(J\) is the set of intermediate indices it passes through. The coefficient is multiplicative over the "skipped positions": each skipped position \(k\) contributes a factor \(c_k\). Here \(c_k\) is \(a_s-a_k\) or \(b_t-b_k\) plus a constant that changes linearly with the position; this is the contribution of \(\rho\). The same shape can be read off from small cases by solving the equations directly, without using the paper's formula ([[formula-checks]]).

## Examples

Example 2 of the paper:

- \(\beta=\delta_2-\epsilon_1\), \(a_2+b_1+1=0\): \(S_{-\beta}=E_{1\bar1}E_{\bar1\bar2}+(a_2-a_1)E_{1\bar2}\).
- \(\beta=\delta_3-\epsilon_1\), \(a_3+b_1+2=0\):

\[
S_{-\beta}=E_{1\bar1}E_{\bar1\bar2}E_{\bar2\bar3}+(a_3-a_2)E_{1\bar1}E_{\bar1\bar3}+(a_3-a_1+1)E_{1\bar2}E_{\bar2\bar3}+(a_3-a_1+1)(a_3-a_2)E_{1\bar3}.
\]

- \(\beta=\delta_2-\epsilon_2\), \(a_2+b_2=0\):

\[
S_{-\beta}=E_{21}E_{1\bar1}E_{\bar1\bar2}+(a_2-a_1)E_{21}E_{1\bar2}+(b_2-b_1-1)E_{2\bar1}E_{\bar1\bar2}+(a_2-a_1)(b_2-b_1-1)E_{2\bar2}.
\]

These three formulas are also proved in Lean: `example_2_1`, `example_2_2`, `example_2_3` {{lean:example_2_1}} say that the definition `S` expands to the formulas printed in the paper. They are identities in \(U(\mathfrak{gl}(m|n))\), valid for every \(\lambda\), and serve as a test of the trusted definitions.

## Role in the paper

This is the main formula of the paper. Theorem 1 says it gives a singular vector. Corollary 3 replaces \(c_k\) by \(C_k\) in \(U(\mathfrak h)\) and obtains the Šapovalov element. Proposition 9 carries it over to \(\mathfrak{osp}\).

## In the formalization

Lean uses positions. For a position \(r<m\), `cCoeff` is \(\lambda_p-\lambda_r+(r-p-1)\), and for \(r\ge m\) it is \(\lambda_q-\lambda_r-(q-r)\). `EJ` multiplies along the descending list \(q,j_p,\dots,j_1,p\), and `S` sums over all subsets of `Finset.Ioo p q`. A check script in the repository writes (3)(4)(6) once more in the paper's notation, and the two sets of coefficients agree one by one.

## Sources

- LLW 2019 Eqs. (3)–(7), LLW 2019 Example 2.
