## 定义

设 \(\delta_m,\dots,\delta_1,\epsilon_1,\dots,\epsilon_n\in\mathfrak h^*\) 是 \(E_{\bar m\bar m},\dots,E_{\bar1\bar1},E_{11},\dots,E_{nn}\) 的对偶基。\(\mathfrak h^*\) 上的对称双线性型为

\[
(\delta_i,\delta_j)=\delta_{ij},\qquad(\epsilon_i,\epsilon_j)=-\delta_{ij},\qquad(\delta_i,\epsilon_j)=0 .
\]

- 单根：\(\delta_m-\delta_{m-1},\dots,\delta_2-\delta_1,\ \delta_1-\epsilon_1,\ \epsilon_1-\epsilon_2,\dots,\epsilon_{n-1}-\epsilon_n\)；只有 \(\delta_1-\epsilon_1\) 是奇的。
- 偶正根 \(\delta_i-\delta_j\)（\(i>j\)）与 \(\epsilon_p-\epsilon_q\)（\(p<q\)）；奇正根 \(\delta_i-\epsilon_p\)。
- 根向量：\(\mathfrak g_{\delta_i-\delta_j}=\mathbb CE_{\bar i\bar j}\)，\(\mathfrak g_{\epsilon_p-\epsilon_q}=\mathbb CE_{pq}\)，\(\mathfrak g_{\delta_i-\epsilon_p}=\mathbb CE_{\bar ip}\)，\(\mathfrak g_{\epsilon_p-\delta_i}=\mathbb CE_{p\bar i}\)。
- Weyl 向量

\[
\rho=\tfrac12\Big(\sum_{\alpha\in\Phi_0^+}\alpha-\sum_{\alpha\in\Phi_1^+}\alpha\Big)=\sum_{i=1}^m i\,\delta_i-\sum_{j=1}^n j\,\epsilon_j-\frac{m+n+1}{2}\,\mathbf 1_{m|n},\qquad \mathbf 1_{m|n}=\sum_i\delta_i-\sum_j\epsilon_j .
\]

## 直观理解

奇正根 \(\beta=\delta_i-\epsilon_p\) 满足 \((\beta,\beta)=1-1=0\)：它是 isotropic 的。李代数里没有这样的根，正是这种根带来了 [[atypical]] 的现象。这样定义的 \(\rho\) 使 Casimir 元在 \(M(\lambda)\) 上按 \((\lambda+\rho,\lambda+\rho)-(\rho,\rho)\) 作用；因为 \((\beta,\beta)=0\)，

\[
(\lambda-\beta+\rho,\lambda-\beta+\rho)=(\lambda+\rho,\lambda+\rho)-2(\lambda+\rho,\beta),
\]

所以 \(\lambda\) 与 \(\lambda-\beta\) 的 Casimir 值相等，恰好当 \((\lambda+\rho,\beta)=0\)。

## 例子

\(\mathfrak{gl}(1|1)\)：唯一的正根是 \(\delta_1-\epsilon_1\)（奇），定义给出 \(\rho=-\tfrac12(\delta_1-\epsilon_1)\)；公式给出 \(\delta_1-\epsilon_1-\tfrac32(\delta_1-\epsilon_1)\)，一致。

## 在论文中的作用

\(\rho\) 进入 atypical 条件 (2)，从而决定 (3)(4) 里 \(c_k\) 的常数项。论文的 \(\rho\) 公式与 (2) 在 \(m,n\le4\) 上经计算核对（[计算](#/computations?at=rho-atypical)）。

## 出处

- LLW 2019 §2.1。
