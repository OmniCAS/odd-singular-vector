## 陈述

设 \(\mathfrak g\) 是李超代数，\(x_1,\dots,x_a\) 是 \(\mathfrak g_{\bar0}\) 的基，\(y_1,\dots,y_b\) 是 \(\mathfrak g_{\bar1}\) 的基。则单项式

\[
x_1^{k_1}\cdots x_a^{k_a}\,y_1^{\varepsilon_1}\cdots y_b^{\varepsilon_b}\qquad(k_i\ge0,\ \varepsilon_j\in\{0,1\})
\]

构成 \(U(\mathfrak g)\) 的基。基元的次序可以任意取定，奇元素的指数至多为 1。

## 直观理解

和李代数的 PBW 定理一样：任何单词都能用交换关系重排成有序单项式，而且结果唯一。区别是奇元素满足 \(y^2=\tfrac12[y,y]\)，所以奇变量的指数只能是 0 或 1，\(U(\mathfrak g)\) 的“大小”和 \(S(\mathfrak g_{\bar0})\otimes\Lambda(\mathfrak g_{\bar1})\) 一样。

## 例子

- \(\mathfrak{gl}(1|1)\)：\(\mathfrak n^-=\mathbb CE_{1\bar1}\) 是奇的，所以 \(U(\mathfrak n^-)\) 只有两个基元素 \(1\) 与 \(E_{1\bar1}\)。
- \(\mathfrak{gl}(m|n)\)，\(\beta=\delta_s-\epsilon_t\)：论文断言 \(U(\mathfrak n^-)\) 的权 \(-\beta\) 子空间以 \(\{E_J\}_{J\in\mathcal A}\) 为基，维数 \(2^{s+t-2}\)。这在 \(m+n\le7\) 的全部情形上算过（[[formula-checks]]）。

## 在论文中的作用

论文几处默认使用它：(5) 之后断言 \(\{E_J\}\) 是权空间的基；Theorem 1 的唯一性证明从向量等式里读出系数；Lemma 4(2) 用到 \(U(\mathfrak n^-)=U(\mathfrak n^-_{\bar1})\oplus U(\mathfrak n^-)\mathfrak n^-_{\bar0}\)；Theorem 5 的证明用到 \(K(\lambda)\cong\Lambda(\mathfrak g_{-1})\otimes L^0(\lambda)\)。

## 在形式化里

Mathlib 只有李代数泛包络代数的定义与泛性质，没有 PBW；Tau Ceti 有非超的 PBW、三角分解与 Verma 模，没有超的版本。论文用到的是 PBW 的两半，形式化要分别处理：

- **线性无关**：有序单项式作用在 \(v_\lambda^+\) 上线性无关。由它得到非零：只要造一个具体的 \(U\)-模，把 \(M(\lambda)\) 映过去，在那里计算。对应的陈述是 `hwv_ne_zero` {{lean:hwv_ne_zero}} 与 `theorem_1_singular` {{lean:theorem_1_singular}}。
- **张成**：\(M(\lambda)\) 由有序单项式作用在 \(v_\lambda^+\) 上张成。从向量等式读出系数要用它，对应的陈述是 `theorem_1_unique` {{lean:theorem_1_unique}} 与 `theorem_1_hom` {{lean:theorem_1_hom}}。

形式化里，“线性无关”一半来自[Verma 模的模型](#/lean/item/model)：在超 Fock 空间上逐行构造的表示，\(M(\lambda)\) 映过去以后可以取系数；“张成”一半是[张成与权](#/lean/item/span)：按行归纳证明有序单项式张成，再用权空间的独立性得到权 \(\lambda-\beta\) 的向量是链的组合。完整的 PBW 定理（模型与 \(M(\lambda)\) 同构）没有单独写成定理，唯一性只用到链的线性无关。

## 出处

- Cheng–Wang 2012 Ch. 1。
- LLW 2019 §2.2、LLW 2019 Lemma 4、LLW 2019 Theorem 5（证明中使用）。
