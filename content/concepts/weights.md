## 定义

论文把权 \(\lambda=a_m\delta_m+\dots+a_1\delta_1+b_1\epsilon_1+\dots+b_n\epsilon_n\) 记作

\[
\lambda=(a_m,\dots,a_1\mid b_1,\dots,b_n),\qquad a_i=\lambda(E_{\bar i\bar i}),\ b_j=\lambda(E_{jj}).
\]

- \(\lambda\) 是**整**的：所有 \(a_i-a_j\) 与 \(b_p-b_q\) 是整数。
- \(\lambda\) 是**支配**的：\(a_m\ge a_{m-1}\ge\dots\ge a_1\)，\(b_1\ge b_2\ge\dots\ge b_n\)。
- \(P^+\) 是支配整权的集合；\(\lambda\in P^+\) 恰是 \(\mathfrak g_0=\mathfrak{gl}(m)\oplus\mathfrak{gl}(n)\) 有最高权为 \(\lambda\) 的有限维不可约模 \(L^0(\lambda)\) 的条件。

## 直观理解

\(\lambda\) 就是最高权向量上对角元 \(E_{ii}\) 的本征值。支配整的条件只看偶部：分别对 \(\mathfrak{gl}(m)\) 与 \(\mathfrak{gl}(n)\) 要求最高权沿全序递减。

## 例子

\(\mathfrak{gl}(2|1)\)：\(\lambda=(a_2,a_1\mid b_1)\) 支配整，当且仅当 \(a_2-a_1\in\mathbb Z_{\ge0}\)；\(b_1\) 没有限制。

## 常见误区

论文的文字定义是“对一切 \(\alpha\in\Phi_0^+\)，\((\lambda,\alpha)\in\mathbb Z_{\ge0}\)”。因为 \((\epsilon_p,\epsilon_p)=-1\)，对 \(\alpha=\epsilon_p-\epsilon_q\)（\(p<q\)）它给出 \(b_q-b_p\ge0\)，与紧接着的坐标条件 \(b_p-b_q\ge0\) 相反。应当用余根：\(2(\lambda,\alpha)/(\alpha,\alpha)\in\mathbb Z_{\ge0}\)。后文用的都是坐标形式，所以结论不受影响（[勘误 1](#/errata)）。

## 在论文中的作用

Theorem 5 要求 \(\lambda\) 与 \(\lambda-\beta\) 都属于 \(P^+\)。\(\lambda-\beta\) 支配推出 \(c_{\bar i}>0\)、\(1+c_j<0\)，使 (14) 的系数非零；例如 \(a_s-1\ge a_{s-1}\) 就是 \(c_{\overline{s-1}}=a_s-a_{s-1}\ge1\)。

## 出处

- LLW 2019 §2.1。
