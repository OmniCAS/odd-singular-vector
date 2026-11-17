## 陈述

**Theorem 5**（LLW 2019）. 设 \(\beta\in\Phi_1^+\)，\(\lambda\in P^+\)，\(\lambda-\beta\in P^+\)，\((\lambda+\rho,\beta)=0\)。则 \(S_{-\beta}v_\lambda^+\) 是 Kac 模 \(K(\lambda)\) 里权为 \(\lambda-\beta\) 的奇异向量，在相差标量的意义下唯一。特别地

\[
\mathrm{Hom}_{\mathfrak g}\big(K(\lambda-\beta),K(\lambda)\big)=\mathbb C.\tag{13}
\]

## 证明的结构

1. 由 Lemma 4(1) 反复化简，

\[
S_{-\beta}v\equiv\Big(\prod_{\bar s<i\le\bar1}c_i\Big)\Big(\prod_{1\le j<t}(1+c_j)\Big)E_{t,\bar s}v\pmod{J_\lambda}.\tag{14}
\]

2. \(\lambda-\beta\in P^+\) 推出 \(c_{\bar i}>0\)、\(1+c_j<0\)，所以系数非零；Lemma 4(2) 说 \(E_{t,\bar s}v\notin J_\lambda\)。于是 \(S_{-\beta}v\notin J_\lambda\supseteq I_\lambda\)，它在 \(K(\lambda)\) 里非零，由 Theorem 1 是奇异向量。
3. 唯一性归结为

\[
\dim\mathrm{Hom}_{\mathfrak g_{\bar0}}\big(L^0(\lambda-\beta),\Lambda(\mathfrak g_{-1})\otimes L^0(\lambda)\big)\le1,\tag{15}
\]

它成立，因为 \(\Lambda(\mathfrak g_{-1})\) 的权 \(-\beta\) 子空间是一维的。论文说所要的不等式与 (15)“由 Frobenius 互反等价”；实际上只有 (15) 推出所要的不等式这一个方向（[勘误 5](#/errata)）。

## 例子

Remark 7：\(\mathfrak{gl}(2|1)\)，\(\beta=\delta_2-\epsilon_1\)，\(b_1=-a_2-1\)。公式给出 \(S_{-\beta}=E_{1\bar1}E_{\bar1\bar2}+c_{\bar1}E_{1\bar2}\)。若 \(a_1=a_2\)，则 \(c_{\bar1}=0\)，而 \(E_{\bar1\bar2}v\in I_\lambda\)，所以 \(S_{-\beta}v\) 在 \(K(\lambda)\) 里是零。这时 \(\lambda-\beta\) 不支配，说明条件 \(\lambda-\beta\in P^+\) 不能去掉。计算还表明，在算过的情形里这个条件是充要的（[[kac-dominance]]）。

## 在论文中的作用

第二个主定理。(13) 是 Serganova 的结果（Serganova 1996 Theorem 5.5），在 \(\mathfrak{gl}(m|n)\) 有限维模范畴的 Kazhdan–Lusztig 理论里起基础作用（Serganova 1996、Brundan 2003）；这里给出构造性的证明（Remark 6）。

## Lean 里的状态

没有写成 Lean。(11)、(14) 与本定理的结论在小情形上经计算核对（[计算](#/computations?at=kac-modules)）。

## 出处

- LLW 2019 Theorem 5、LLW 2019 式 (13)–(15)、LLW 2019 Remark 6、LLW 2019 Remark 7。
- Serganova 1996 Theorem 5.5。
