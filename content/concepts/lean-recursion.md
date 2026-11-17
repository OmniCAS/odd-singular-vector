## 内容

Lean 证明 Theorem 1 的前半时，没有照论文把对子集 \(J\) 的求和四个一组重排，而是把 \(S_{-\beta}\) 写成一个递推的终点。设 \(v\) 是权为 \(\lambda\)、被 \(\mathfrak n^+\) 零化的向量，位置 \(p<q\) 对应 \(\bar s\) 与 \(t\)，\(c_r\) 是 (3)(4) 的标量：

\[
h_p^x=E_{x,p}v,\qquad h_{r+1}^x=c_{r+1}h_r^x+E_{x,r+1}h_r^{r+1}\qquad(x>r+1).
\]

那么 \(S_{-\beta}v=h_{q-1}^q\)（`S_eq_HH`；它来自 `sum_powerset_chainProd`：对任何有限集与任何系数，子集上的和等于沿降序表的递推）。然后对 \(r\) 归纳三条不变量（`Stage`）：

1. `low`：\(E_{j,j+1}h_r^x=0\)（\(j<r\)）；
2. `mid`：\(E_{r,r+1}h_r^{r+1}=\kappa_rh_{r-1}^r\)，以及 \(x>r+1\) 时 \(E_{r,r+1}h_r^x=\mp E_{x,r+1}h_{r-1}^r\)；
3. `high`：\(E_{j,j+1}h_r^x=[x=j+1]\,h_r^j\)（\(j>r\)）。

其中 \(\kappa_r=c_r+\lambda_r+1\mp\lambda_{r+1}\)（\(E_{r,r+1}\) 为奇时取加号）。最后，被单根向量零化就被整个 \(\mathfrak n^+\) 零化。

## 直观理解

每一步只用一两次交换关系，标量只在两处进入：`kappa_step`（\(\kappa_r=\pm c_{r+1}\)，用在 `low`）与 `kappa_last`（\(\kappa_{q-1}=0\)）。偶单根处它们是 \(c\) 之间的线性恒等式；涉及奇单根时，它们恰好就是 atypical 条件。还有一个小观察：按公式 (3)，\(c_p=-1\)，所以 \(\kappa\) 的公式在 \(r=p\) 时也成立，归纳的起点不用另外讨论。

## 证据与范围

- 这是**已证并经 comparator 认证**的证明，目标是 `primitive_S_smul_hwv` 与 `hasWeight_S_smul_hwv`（配置 `comparator/singular.json`）。
- 证明对任意域、任意 \(U(\mathfrak{gl}(m|n))\)-模里权为 \(\lambda\) 且被 \(\mathfrak n^+\) 零化的向量成立（`isPrimitive_S_smul`、`hasWeight_S_smul`），不限于 Verma 模的最高权向量。
- 写证明之前，递推与三条不变量在 \(m+n\le6\) 上用计算核对过 1764 个等式（[计算](#/computations?at=recursion)）。

## 在论文中的作用

它代替论文对奇异性的证明，结论相同。非零与唯一不在它的范围内（见 [[theorem-1]]）。

## 出处

- LLW 2019 Theorem 1（被代替的证明）。
- Lean：`lean/OddSingularVector/Recursion.lean`、`lean/OddSingularVector/Singular.lean`。
