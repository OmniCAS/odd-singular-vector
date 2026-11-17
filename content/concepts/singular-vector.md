## 定义

\(\mathfrak g\)-模 \(V\) 里的向量 \(v\) 称为**奇异向量**，如果 \(v\ne0\) 且 \(\mathfrak n^+\cdot v=0\)。因为 \(\mathfrak n^+\) 由单根向量生成，只需验证

\[
E_{\bar i,\overline{i-1}}\,v=0\ \ (1<i\le m),\qquad E_{\bar1,1}\,v=0,\qquad E_{j-1,j}\,v=0\ \ (1<j\le n).
\]

## 直观理解

奇异向量是 \(M(\lambda)\) 里“另一个最高权向量”：它生成的子模是 \(M(\mu)\) 的商，\(\mu\) 是它的权。由 Verma 模的泛性质，

\[
\mathrm{Hom}_{\mathfrak g}\big(M(\mu),M(\lambda)\big)\ \cong\ \{\,w\in M(\lambda)_\mu:\ \mathfrak n^+w=0\,\},\qquad f\mapsto f(v_\mu^+).
\]

所以“权 \(\mu\) 的奇异向量相差标量唯一”等价于“这个 Hom 空间是一维的”。

## 例子

\(\mathfrak{gl}(2|1)\)，\(\beta=\delta_2-\epsilon_1\)，\(a_2+b_1+1=0\)：

\[
S_{-\beta}v=E_{1\bar1}E_{\bar1\bar2}v+(a_2-a_1)E_{1\bar2}v
\]

是权 \(\lambda-\beta\) 的奇异向量（LLW 2019 Example 2(1)）。

## 在论文中的作用

Theorem 1、Theorem 5、Proposition 9 与 Conjecture 8 说的都是奇异向量的存在与唯一。

## 在形式化里

Lean 把两件事分开：`IsPrimitive ℂ m n v` 只说“被所有 \(E_{ij}\)（\(i<j\)）零化”，`IsSingular` 再加上 \(v\ne0\)；`HasWeight μ v` 说 \(E_{ii}v=\mu_iv\)。`primitive_S_smul_hwv` {{lean:primitive_S_smul_hwv}} 只涉及 `IsPrimitive` 与 `HasWeight`；“非零”在 `theorem_1_singular` {{lean:theorem_1_singular}} 里。

## 出处

- LLW 2019 §2.2。
