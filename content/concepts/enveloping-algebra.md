## 定义

李超代数 \(\mathfrak g\) 的泛包络代数 \(U(\mathfrak g)\) 是张量代数 \(T(\mathfrak g)\) 模去由

\[
x\otimes y-(-1)^{|x||y|}y\otimes x-[x,y]\qquad(x,y\ \text{齐次})
\]

生成的双边理想。它是结合代数，\(\mathfrak g\) 的表示就是 \(U(\mathfrak g)\)-模。

关系对 \(x,y\) 是双线性的，所以只需对基元素写。对 \(\mathfrak g=\mathfrak{gl}(m|n)\)：\(U(\mathfrak{gl}(m|n))\) 是生成元 \(E_{ij}\)（\(i,j\in I\)）的自由结合代数模去

\[
E_{ij}E_{kl}-(-1)^{|E_{ij}||E_{kl}|}E_{kl}E_{ij}=\delta_{jk}E_{il}-(-1)^{|E_{ij}||E_{kl}|}\delta_{li}E_{kj}.
\]

## 直观理解

在 \(U(\mathfrak g)\) 里，括号变成“乘积减去带符号的反向乘积”。于是 \(\mathfrak g\) 的作用可以写成乘法，计算奇异向量就是在这个代数里把 \(E_{ij}\) 往右移，直到碰到最高权向量。

## 例子

\(\mathfrak{gl}(1|1)\) 里取 \(x=E_{\bar11}\)、\(y=E_{1\bar1}\)（都是奇的）：关系给出 \(xy+yx=E_{\bar1\bar1}+E_{11}\)。对奇元素 \(x\) 有 \(x^2=\tfrac12[x,x]\)，而 \([E_{\bar11},E_{\bar11}]=0\)，所以 \(E_{\bar11}^2=0\)：在 \(U(\mathfrak g)\) 里，一个奇根向量的平方可以是零。

## 在论文中的作用

Theorem 1 的“\(S_{-\beta}v_\lambda^+\) 被 \(\mathfrak n^+\) 零化”是 \(U(\mathfrak{gl}(m|n))\) 里的恒等式：只用上面的关系就能证明，不需要知道 \(U\) 的基。Lean 的可信定义 `OddSingularVector.U` 正是这样写的（Mathlib 的 `FreeAlgebra` 模去关系 `Rel`，用 `RingQuot` 取商）。代价是，从定义看不出 \(U\) 有多大，这要靠 [[super-pbw]]。

## 常见误区

- 关系里的符号 \((-1)^{|E_{ij}||E_{kl}|}\) 只在两个生成元都是奇的时候为 \(-1\)。\(E_{ij}\) 为奇，当且仅当 \(i,j\) 恰有一个带上划线。
- 奇元素的平方不总是零：\(x^2=\tfrac12[x,x]\)，例如 \(\mathfrak{osp}(1|2)\) 里奇根向量的平方是一个非零的偶根向量（的倍数）。

## 出处

- Cheng–Wang 2012 Ch. 1。
- LLW 2019 §2.2（Verma 模的定义用到 \(U(\mathfrak g)\)）。
- Lean：`lean/OddSingularVector/Defs/GL.lean`。
