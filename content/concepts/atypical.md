## 定义

设 \(\beta\) 是奇正根。权 \(\lambda\) 称为 \(\beta\)-**atypical** 的，如果 \((\lambda+\rho,\beta)=0\)。对 \(\beta=\delta_s-\epsilon_t\)，代入 \(\rho\) 与双线性型，得到论文的 (2)：

\[
\lambda\ \text{是}\ (\delta_s-\epsilon_t)\text{-atypical 的}\iff a_s+b_t+s-t=0 .
\]

## 直观理解

\(\beta\) 是 isotropic 的，所以 \((\lambda-\beta+\rho,\lambda-\beta+\rho)=(\lambda+\rho,\lambda+\rho)-2(\lambda+\rho,\beta)\)。Casimir 元在 \(M(\mu)\) 上按 \((\mu+\rho,\mu+\rho)-(\rho,\rho)\) 作用，非零同态 \(M(\lambda-\beta)\to M(\lambda)\) 要求两边的值相等，也就是 atypical。这种连接不来自 Weyl 群，是超的情形特有的。

## 例子

- \(\mathfrak{gl}(1|1)\)，\(\beta=\delta_1-\epsilon_1\)：\(a_1+b_1=0\)。
- \(\mathfrak{gl}(2|1)\)，\(\beta=\delta_2-\epsilon_1\)：\(a_2+b_1+1=0\)。
- \(\mathfrak{gl}(2|2)\)，\(\beta=\delta_2-\epsilon_2\)：\(a_2+b_2=0\)。

## 在论文中的作用

atypical 条件在 Theorem 1 的证明里只用一次：验证奇单根向量 \(E_{\bar11}\) 零化 \(S_{-\beta}v\) 时，得到的标量恰好是 \(a_s+b_t+s-t\)。Lean 的证明也一样：标量恒等式 `kappa_step`、`kappa_last` 在偶单根处只是 \(c_k\) 之间的线性恒等式，只有涉及奇单根时才用到 atypical 条件（[[lean-recursion]]）。

## 在形式化里

`Atypical lam p q` 用位置写：\(\lambda_p+\lambda_q+(m-p)-(q-m+1)=0\)，其中 \(s=m-p\)，\(t=q-m+1\)。`shift lam p q` 是 \(\lambda-\beta\)：在 \(p\) 处减 1，在 \(q\) 处加 1。

## 出处

- LLW 2019 §2.1、LLW 2019 式 (2)。
