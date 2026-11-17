## 定义

李超代数是 \(\mathbb Z/2\)-分次的向量空间 \(\mathfrak g=\mathfrak g_{\bar0}\oplus\mathfrak g_{\bar1}\)，带双线性的括号 \([\cdot,\cdot]\)，满足 \([\mathfrak g_{\bar a},\mathfrak g_{\bar b}]\subseteq\mathfrak g_{\bar a+\bar b}\)，并且对齐次元素 \(x,y,z\) 有

\[
[x,y]=-(-1)^{|x||y|}[y,x],\qquad [x,[y,z]]=[[x,y],z]+(-1)^{|x||y|}[y,[x,z]].
\]

这里 \(|x|\in\{0,1\}\) 是 \(x\) 的奇偶性。\(\mathfrak g_{\bar0}\) 是通常的李代数，\(\mathfrak g_{\bar1}\) 是它的模。

## 直观理解

规则只有一条：交换两个奇元素的位置时多一个负号（符号规则）。于是两个奇元素的括号是对称的，\([x,y]=[y,x]\)，而 \([x,x]\) 一般不为零。矩阵的例子里，括号就是超交换子 \(XY-(-1)^{|X||Y|}YX\)。

## 例子

- 最基本的例子是 [[gl-mn|\(\mathfrak{gl}(m|n)\)]]：分块矩阵 \(\begin{pmatrix}A&B\\C&D\end{pmatrix}\)，对角块为偶，非对角块为奇。
- \(\mathfrak{gl}(1|1)\)：基 \(E_{\bar1\bar1},E_{11}\)（偶）与 \(E_{\bar11},E_{1\bar1}\)（奇）。两个奇元素的括号是 \([E_{\bar11},E_{1\bar1}]=E_{\bar11}E_{1\bar1}+E_{1\bar1}E_{\bar11}=E_{\bar1\bar1}+E_{11}\)，即单位矩阵，它是中心元素。
- [[osp|正交辛李超代数 \(\mathfrak{osp}(M|2n)\)]]：保持一个偶的超对称双线性型的算子。

## 在论文中的作用

论文的全部计算都在 \(\mathfrak{gl}(m|n)\) 与 \(\mathfrak{osp}\) 里做，符号规则决定了公式 (7) 的证明中每一项的符号。Mathlib 里没有李超代数这个结构；Lean 形式化不定义一般的李超代数，而是直接写出 \(U(\mathfrak{gl}(m|n))\) 的生成元与关系（见 [[enveloping-algebra]]）。

## 出处

- Cheng–Wang 2012 Ch. 1。
- LLW 2019 §2.1。
