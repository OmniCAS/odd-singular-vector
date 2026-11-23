## 陈述

这一节给出 \(\mathfrak{osp}\) 的奇异向量的**显式公式**，并且已在 Lean 里认证。公式不在论文里：LeanProver 在形式化 [[conjecture-8]] 时从 Casimir 元的乘积推出它；其中 \(\mathfrak g_0\) 的部分是经典的（见下面“文献”）。它对 \(\mathfrak{osp}(2m+1|2n)\) 与 \(\mathfrak{osp}(2m|2n)\)（论文 §2.4 的 Borel，\(\delta\) 在前）的三类奇正根 \(\beta=\delta_s+\epsilon_t\)、\(\delta_s-\epsilon_t\)、\(\delta_s\) 是同一个式子；\(\delta_s\) 只在 \(\mathfrak{osp}(2m+1|2n)\) 里是根，而且不是 isotropic 的。

**基与根向量.** 自然表示 \(V\) 的基向量按权命名：\(\delta_i\)、\(\epsilon_k\)，以及权相反的 \(\bar\delta_i\)、\(\bar\epsilon_k\)；\(\mathfrak{osp}(2m+1|2n)\) 还有权为 \(0\) 的 \((0)\)。把它们排成

\[
\delta_n<\dots<\delta_1<\epsilon_1<\dots<\epsilon_m<(0)<\bar\epsilon_m<\dots<\bar\epsilon_1<\bar\delta_1<\dots<\bar\delta_n .
\]

对两个基向量 \(x,y\)，\(F_{x,y}\in\mathfrak{osp}\) 是矩阵为 \(E_{x,y}-\theta_{x,y}E_{\bar y,\bar x}\) 的元素（\(\theta_{x,y}=\pm1\) 由双线性型决定，逐个写成 [[osp]] 的生成元见[可信定义](#/lean/item/def-osp-chain)），权为 \(\mathrm{wt}(x)-\mathrm{wt}(y)\)。\(x\) 在 \(y\) 之前时它是正根向量，之后时是负根向量。对 \(\epsilon\) 那一块里的 \(x\)，\(F_{x,\bar x}=0\)。

**起点与两条链.** 取起点 \(i_0\)：\(\beta=\delta_s+\epsilon_t\) 取 \(i_0=\bar\epsilon_t\)，\(\beta=\delta_s-\epsilon_t\) 取 \(i_0=\epsilon_t\)，\(\beta=\delta_s\) 取 \(i_0=(0)\)。于是 \(F_{i_0,\delta_s}\) 是 \(-\beta\) 的根向量。令

- \(R\)：\(\epsilon\) 那一块（\(\epsilon_1,\dots,\epsilon_m,(0),\bar\epsilon_m,\dots,\bar\epsilon_1\)）里排在 \(i_0\) 之前的基向量；
- \(C=\{\delta_{s-1},\dots,\delta_1\}\)：排在 \(\delta_s\) 之后的 \(\delta\)。

**一次式.** 记 \(\lambda=(a_n,\dots,a_1\mid b_1,\dots,b_m)\)，\(l_k=b_k+\rho_k\)，其中 \(\rho_k=m-k\)（\(\mathfrak{osp}(2m|2n)\)）或 \(m-k+\tfrac12\)（\(\mathfrak{osp}(2m+1|2n)\)）是 \(\rho\) 的 \(\epsilon\) 坐标。令 \(\ell(\epsilon_k)=l_k\)，\(\ell(\bar\epsilon_k)=-l_k\)，\(\ell((0))=-\tfrac12\)，

\[
A(x)=\ell(i_0)-\ell(x)\quad(x\in R),\qquad B(\delta_j)=a_s-a_j+(s-j)\quad(\delta_j\in C).
\]

等价地 \(A(x)=\tfrac12\big(|l+\mathrm{wt}(i_0)|^2-|l+\mathrm{wt}(x)|^2\big)\)，\(|\cdot|\) 是 \(\epsilon\) 坐标的标准范数。例如 \(\beta=\delta_s+\epsilon_t\) 时：

| \(x\) | \(\epsilon_t\) | \(\epsilon_k\)（\(k\ne t\)） | \((0)\) | \(\bar\epsilon_k\)（\(k>t\)） |
| --- | --- | --- | --- | --- |
| \(A(x)\) | \(-2l_t\) | \(-(l_t+l_k)\) | \(\tfrac12-l_t\) | \(l_k-l_t\) |

**公式.** 对 \(I\subseteq R\)，按次序从后往前写 \(I=\{x_1>x_2>\dots>x_a\}\)，\(x_0=i_0\)；对 \(J\subseteq C\) 写 \(J=\{k_1<\dots<k_b\}\)，\(k_0=\delta_s\)。令

\[
W=\sum_{I\subseteq R}\ \sum_{J\subseteq C}\ \prod_{x\in R\setminus I}A(x)\prod_{k\in C\setminus J}B(k)\cdot F_{x_0,x_1}\cdots F_{x_{a-1},x_a}\cdot F_{k_1,k_0}\cdots F_{k_b,k_{b-1}}\cdot F_{x_a,k_b}.
\]

每一项是三段根向量之积：\(\epsilon\) 那一块里从 \(i_0\) 往前走的一条链，\(\delta\) 那一块里从 \(\delta_s\) 往后走的一条链，以及连接两条链末端的一个奇根向量。系数是“没有走到的位置”上的一次式之积。

**定理**（Lean 证明并经 comparator 认证）. 对上面三类根与任意权 \(\lambda\)：

1. **权与零化.** \(Wv_\lambda^+\) 的权是 \(\lambda-\beta\)；若 \(2(\lambda+\rho,\beta)=(\beta,\beta)\)，它被 \(\mathfrak n^+\) 零化。
2. **在哪里为零.** 对 \(\delta_s-\epsilon_t\)、\(\delta_s\)，以及 \(\mathfrak{osp}(2m+1|2n)\) 的 \(\delta_s+\epsilon_t\)，\(Wv_\lambda^+\ne0\) 对每个 \(\lambda\) 成立。对 \(\mathfrak{osp}(2m|2n)\) 的 \(\delta_s+\epsilon_t\)，\(Wv_\lambda^+=0\) 当且仅当 \(l_t=0\)。
3. **张成.** 若 \(2(\lambda+\rho,\beta)=(\beta,\beta)\) 且 \(Wv_\lambda^+\ne0\)，则 \(M(\lambda)\) 里权为 \(\lambda-\beta\)、被 \(\mathfrak n^+\) 零化的向量都是 \(Wv_\lambda^+\) 的倍数。
4. **\(l_t=0\) 处用导数.** 对 \(\mathfrak{osp}(2m|2n)\) 的 \(\delta_s+\epsilon_t\)：沿直线 \(\lambda+\tau\beta\)（它留在超平面里），\(A(x)\) 变成 \(A(x)+\tau A'(x)\)，\(A'(\epsilon_t)=-2\)，其余 \(A'(x)=-1\)，\(B(k)\) 变成 \(B(k)+\tau\)。把 \(W\) 每一项的系数换成它对 \(\tau\) 在 \(0\) 处的导数，得到 \(W'\)（Lean 证明了 \(W'\) 确实是 \(W(\lambda+\tau\beta)\) 的一次项）。\(W'v_\lambda^+\) 对每个 \(\lambda\) 都不为零；若 \(\lambda\) atypical 且 \(l_t=0\)，它是权为 \(\lambda-\beta\) 的奇异向量，并且张成。

所以在超平面的每个权上都有显式的、张成的奇异向量：一般是 \(Wv_\lambda^+\)，只有 \(\mathfrak{osp}(2m|2n)\) 的 \(\delta_s+\epsilon_t\) 在 \(l_t=0\) 上换成 \(W'v_\lambda^+\)。\(\beta=\delta_s\pm\epsilon_t\) 是 isotropic 的，\((\beta,\beta)=0\)，条件就是 atypical 条件 \((\lambda+\rho,\beta)=0\)；\(\beta=\delta_s\) 时条件是 \(a_s+s-m-1=0\)，这时还有 \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\)（包括 \(m=0\)，即 \(\mathfrak{osp}(1|2n)\)）。在 \(l_t\ne0\) 处 \(W'v_\lambda^+\) 一般不是奇异向量，那里用 \(Wv_\lambda^+\) 本身。

## 例子

\(\mathfrak{osp}(3|2)\)（\(m=n=1\)），\(\beta=\delta_1+\epsilon_1\)，\(\lambda=(a\mid b_1)\)。atypical 条件是 \(a=b_1+1\)。这里 \(i_0=\bar\epsilon_1\)，\(R=\{\epsilon_1,(0)\}\)，\(C=\varnothing\)，\(l_1=b_1+\tfrac12\)，\(A(\epsilon_1)=-2l_1\)，\(A((0))=\tfrac12-l_1\)。四个子集 \(I\) 里，\(I=\{\epsilon_1\}\) 那一项含 \(F_{\bar\epsilon_1,\epsilon_1}=0\)，所以

\[
W=F_{\bar\epsilon_1,(0)}F_{(0),\epsilon_1}F_{\epsilon_1,\delta_1}-2l_1\,F_{\bar\epsilon_1,(0)}F_{(0),\delta_1}+l_1(2l_1-1)\,F_{\bar\epsilon_1,\delta_1}.
\]

第一项是三个单根向量之积；最后一项是 \(f_\beta=F_{\bar\epsilon_1,\delta_1}\) 本身。这是 \(\mathfrak{osp}(2m+1|2n)\) 的情形，所以 \(Wv_\lambda^+\) 对每个 \(\lambda\) 都不为零，在 \(a=b_1+1\) 上就是唯一的奇异向量。这个手写的展开与 Lean 定义的逐字转写在 12 个随机权上相等（算出来的）。

\(\mathfrak{osp}(6|2)\) 的 \(\delta_1+\epsilon_1\) 是 [[example-10]]：\(R\) 有 5 个基向量，\(W\) 是对 \(2^5\) 个子集的和，其中含 \(F_{x,\bar x}\) 的项是零。\(f_\beta\) 那一项的系数是 \(\prod_{x\in R}A(x)=-2l_1\,(l_1+l_2)(l_1+l_3)(l_1-l_2)(l_1-l_3)\)；\(l_1=b_1+2\)，\(l_2=b_2+1\)，\(l_3=b_3\)，所以除去 \(-2l_1\) 后它正是 Example 10 第 15 项的系数 \((b_1-b_2+1)(b_1+b_2+3)(b_1-b_3+2)(b_1+b_3+2)\)。这是 \(\mathfrak{osp}(2m|2n)\) 的情形：\(Wv_\lambda^+\) 恰在 \(l_1=b_1+2=0\) 上为零，那里奇异向量由 \(W'v_\lambda^+\) 给出；在超平面的其余地方 \(Wv_\lambda^+\) 张成奇异向量，而 Lean 证明了链和向量正是改正后的 Example 10 的元素的 \(-2(b_1+2)=-2l_1\) 倍，对每个 \(\lambda\) 都成立（`example_10_chain` {{lean:example_10_chain}}）。为什么要除去 \(-2l_1\)，见下面的“首项系数”。

## 直观理解

按 \(\delta\) 的次数分次，\(\mathfrak g_0=\mathfrak{gl}(n)\oplus\mathfrak{so}\) 是偶的，权 \(\lambda-\beta\) 的向量都落在 \(\mathfrak g_{-1}\otimes M_0(\lambda)\) 里（\(M_0\) 是 \(\mathfrak g_0\) 的 Verma 模）。两个 Casimir 元 \(\Omega_{\mathfrak{so}}\)、\(\Omega_{\mathfrak{gl}}\) 在 \(F_{x,k}v_\lambda^+\) 上是三角的：作用一次只多出“链再延长一步”的项。用乘积 \(\prod_{x\in R}(\Omega_{\mathfrak{so}}-c_x)\prod_{k\in C}(\Omega_{\mathfrak{gl}}-c_k)\) 把 \(f_\beta v_\lambda^+\) 推到两个 Casimir 的一个公共本征空间上，展开就是链和；标量之差 \(c_{i_0}-c_x\)、\(c_{\delta_s}-c_k\) 化简成 \(A(x)\)、\(B(k)\) 的倍数。这个乘积对每个 \(\lambda\) 都被 \(\mathfrak g_0\) 的正部分零化；在超平面上，\(\mathfrak{osp}\) 的 Casimir 元说明它也被奇的正根向量零化。

这与 [[conjecture-8]] 的 Lean 存在性证明用的是同一个乘积。那里只说明了它被 \(\mathfrak n^+\) 零化，在它为零的地方沿直线取极限；链和公式把这个乘积显式展开了。

## 与论文的公式的关系

- **\(\delta_s-\epsilon_t\).** 这时 \(R=\{\epsilon_1,\dots,\epsilon_{t-1}\}\)，\(A(\epsilon_k)=l_t-l_k=b_t-b_k-(t-k)\)，正是公式 (7) 在 \(\epsilon\) 位置上的 \(c_k\)。但 \(\delta\) 位置上 \(B(k)\) 与论文的 \(c_k\) 差 \(1\)，而且论文把 \(\mathfrak{gl}(n)\) 的链写在奇根向量的右边，这里写在左边，所以 \(W\) 与 [[proposition-9]] 的 \(S_{-\beta}\) 不是逐项相同的表达式。但在超平面上 \(Wv_\lambda^+\) 处处非零并张成奇异向量（Lean 已认证），所以两者给出同一条线。逐项的换算没有做。
- **\(\delta_s+\epsilon_t\).** 论文只给了 [[example-10]] 一个例子，并说公式不容易推广。按 PBW 单项式写，系数确实不都是一次因子之积（Example 10 第 5 项的系数是不可约的二次式）。链和换了写法：链上的根向量之积不是 PBW 单项式，在这种写法下系数是一次式之积。把它展开成 PBW 单项式，每个 PBW 系数是若干个这样的乘积的整系数组合，一般不再是乘积。

## 没有写成 Lean 的

下面这些有纸面证明（LeanProver 的证明稿，经另一个模型实例审稿，没有经过人审查），没有写成 Lean：

- **首项系数.** 字母最多的 PBW 单项式（单根向量之积）在 \(W\) 里的系数记作 \(c_0\)。\(c_0=\pm1\)，只有一个例外：\(\mathfrak{osp}(2m|2n)\) 且 \(\beta=\delta_s+\epsilon_t\) 时 \(c_0=\pm2l_t\)。Example 10 里除去的 \(-2l_1\) 就是这个 \(c_0\)（相差符号）。（除以 \(2l_t\) 之后是处处非零的多项式族，这一点已认证，见下面“证据与范围”。）
- **\(f_\beta\) 那一项.** 把 PBW 单项式的奇字母排在最右（SageMath 的实验与案例都用这个次序），非空的链都落在 \(U(\mathfrak n_0^-)F_{x_a,k_b}v_\lambda^+\) 里，所以 \(f_\beta v_\lambda^+\) 只来自空链，在 \(W\) 里的系数是 \(\prod_RA\prod_CB\)。除以 \(c_0\)，就是[猜测 C1](#/exp/fbeta-coefficient) 的乘积（相差一个常数）。换一种 PBW 次序，这个系数会变。

## 证据与范围

- Lean，\(\delta\) 在前的 Borel，共 26 条陈述，对 \(\mathfrak{osp}(2M+1|2N)\) 与 \(\mathfrak{osp}(2M|2N)\) 的全部 \(M,N\)：
  - 权、零化，以及“所有 \(A\)、\(B\) 都不为零 \(\Rightarrow\) 非零”：`chain_plus_weight` {{lean:chain_plus_weight}}、`chain_plus_primitive` {{lean:chain_plus_primitive}}、`chain_plus_singular` {{lean:chain_plus_singular}}、`chain_minus_weight` {{lean:chain_minus_weight}}、`chain_minus_primitive` {{lean:chain_minus_primitive}}、`chain_minus_singular` {{lean:chain_minus_singular}}、`chain_zero_weight` {{lean:chain_zero_weight}}、`chain_zero_primitive` {{lean:chain_zero_primitive}}、`chain_zero_singular` {{lean:chain_zero_singular}}（证明的四步见[形式化条目](#/lean/item/chain-formula)）；
  - 在哪里为零：`chain_plus_ne_zero_odd` {{lean:chain_plus_ne_zero_odd}}、`chain_plus_eq_zero_iff_even` {{lean:chain_plus_eq_zero_iff_even}}、`chain_minus_ne_zero` {{lean:chain_minus_ne_zero}}、`chain_zero_ne_zero` {{lean:chain_zero_ne_zero}}（证明取模型里的首项，见[形式化条目](#/lean/item/chain-zero)）；
  - 张成：`chain_plus_unique` {{lean:chain_plus_unique}}、`chain_minus_unique` {{lean:chain_minus_unique}}、`chain_zero_unique` {{lean:chain_zero_unique}}，以及 \(\delta_s\) 的 Hom：`hom_delta` {{lean:hom_delta}}；\(m=0\) 也包括在内的 `chain_zero_unique_all` {{lean:chain_zero_unique_all}}、`hom_delta_all` {{lean:hom_delta_all}}（[形式化条目](#/lean/item/chain-unique)）；
  - \(l_t=0\) 处的导数：`dchain_plus_derivative` {{lean:dchain_plus_derivative}}、`dchain_plus_ne_zero` {{lean:dchain_plus_ne_zero}}、`dchain_plus_weight` {{lean:dchain_plus_weight}}、`dchain_plus_primitive` {{lean:dchain_plus_primitive}}、`dchain_plus_singular` {{lean:dchain_plus_singular}}、`dchain_plus_unique` {{lean:dchain_plus_unique}}（[形式化条目](#/lean/item/chain-deriv)）；
  - 除以 \(2l_t\)：\(\mathfrak{osp}(2M|2N)\) 的 \(\delta_s+\epsilon_t\)，链和向量是 \(2l_t\,v(\lambda)\)，\(v(\lambda)\) 的系数是 \(\lambda\) 的多项式、对每个 \(\lambda\) 都不为零，在 \(l_t=0\) 上等于导数的一半：`chain_plus_div_even` {{lean:chain_plus_div_even}}（[形式化条目](#/lean/item/chain-div)）。所以 \(v(\lambda)\) 在每个 \(\beta\)-atypical 权上都是张成的奇异向量。
- Lean，Example 10（\(\mathfrak{osp}(6|2)\)，\(\delta_1+\epsilon_1\)，改正两个单项式后），另 5 条：链和向量对每个 \(\lambda\) 都是它的 \(-2(b_1+2)\) 倍，`example_10_chain` {{lean:example_10_chain}}（[形式化条目](#/lean/item/ex-10)）。
- Lean，\(\epsilon\) 在前的 Borel（\(\mathfrak{osp}(2M|2N)\)，\(M,N\ge1\)，\(\beta=\epsilon_p\pm\delta_q\)；\(M=1\) 就是 \(C(N+1)\) 的标准 Borel），另 14 条，用另一组[可信定义](#/lean/item/def-osp-eps)（这些文件里 \(\delta_q\) 是位置 \(q-1\)，与上面的文件不同）：
  - 权：`eps_plus_weight` {{lean:eps_plus_weight}}、`eps_minus_weight` {{lean:eps_minus_weight}}；被 \(\mathfrak n^+\) 零化：`eps_plus_primitive` {{lean:eps_plus_primitive}}、`eps_minus_primitive` {{lean:eps_minus_primitive}}；处处不为零：`eps_plus_ne_zero` {{lean:eps_plus_ne_zero}}、`eps_minus_ne_zero` {{lean:eps_minus_ne_zero}}；
  - 张成与 \(\mathrm{Hom}=\mathbb C\)：`eps_plus_unique` {{lean:eps_plus_unique}}、`eps_minus_unique` {{lean:eps_minus_unique}}、`eps_plus_hom` {{lean:eps_plus_hom}}、`eps_minus_hom` {{lean:eps_minus_hom}}；超平面之外为零：`eps_plus_off` {{lean:eps_plus_off}}、`eps_minus_off` {{lean:eps_minus_off}}、`eps_hom_plus_off` {{lean:eps_hom_plus_off}}、`eps_hom_minus_off` {{lean:eps_hom_minus_off}}（[形式化条目](#/lean/item/eps-borel)）；
  - \(\beta=\epsilon_p-\delta_q\) 时这个向量与 Levi \(\mathfrak{gl}(m|n)\) 里的公式 (7) 逐项相等：这是算出来的（另有纸面理由），没有写成 Lean。
- 可信定义的转写用程序核对过（不是证明）：把 `Defs/OSPChain.lean` 逐字搬到 Python，在 \(N+M\le4\) 的 152 个情形里，向量在超平面上被 \(\mathfrak n^+\) 零化、权正确、与解线性方程组得到的奇异向量成比例；其中向量为零的 15 例都是 \(\mathfrak{osp}(2M|2N)\)、\(\delta_s+\epsilon_t\) 的 \(l_t=0\)。
- 代入演算（算出来的，不是证明）：六个小例子逐步写成 \(W(\lambda)=\dots=c_0\,v\)，与 SageMath 直接解出的奇异向量逐个系数对比，包括 Example 10 的 15 个系数，见[公式演算](#/worked)。

## 文献

公式不在 Liu–Luo–Wang 的论文里：论文在 Proposition 9 之后说公式不容易推广到 \(\delta_s+\epsilon_t\)，最后把一般的闭公式留作问题。但公式里 \(\mathfrak g_0\) 的部分是经典的：\(\epsilon\) 那一块的链和是 Mickelsson–Zhelobenko 代数的降算子公式（Molev 的综述 [arXiv:math/0211289](https://arxiv.org/abs/math/0211289) 的 (3.8)，B、C、D 型写成一个式子），\(\delta\) 那一块是 \(\mathfrak{gl}\) 的同类公式（同一综述的 (2.16)–(2.17)），一次式 \(A\)、\(B\) 与那里的分母对得上；Casimir 乘积的写法是特征恒等式给出的投影（同一综述的 Proposition 2.16）。所以不能把它叫作新公式。

在一次有限的检索里，没有查到把这个向量认作 \(\mathfrak{osp}\) 的 \(\delta_s+\epsilon_t\) 奇异向量的一般陈述。最接近的是 Su–Zhang（[arXiv:0911.0735](https://arxiv.org/abs/0911.0735)，\(\mathfrak{osp}(k|2)\) 的广义 Verma 模）：在一个引理的证明里写出了 \(\mathfrak{osp}(2m+1|2)\)、\(\delta+\epsilon_1\) 的同类向量，它的系数还没有和这里逐项对上。

非迷向的根 \(\delta_s\)（\(\mathfrak{osp}(2m+1|2n)\)，标准 Borel）另有 Sale 2017（[arXiv:1710.09966](https://arxiv.org/abs/1710.09966)）：那里已经给出奇异向量的存在与一个显式公式，没有确定 Hom 的维数是否为 1。这里认证的一维性（每个 \(m\ge0\)）不在那里；两个公式没有逐项比较。

## 在论文中的作用

论文 §2.4 只对 \(\delta_s-\epsilon_t\) 给出公式（Proposition 9），对 \(\delta_s+\epsilon_t\) 只有 Example 10，并把一般的闭公式留作问题。链和公式给出 \(\mathfrak{osp}\) 的这两类根（以及 \(\delta_s\)）的奇异向量的统一写法；对 \(\delta_s+\epsilon_t\)，它就是 Conjecture 8 里那个唯一的奇异向量（\(\mathfrak{osp}(2m|2n)\) 在 \(l_t=0\) 上换成它沿 \(\beta\) 的导数）。

## 出处

- LeanProver 的形式化：`lean/OddSingularVector/Defs/OSPChain.lean`（定义），`lean/OddSingularVector/OSP/` 下的 `ChainFormula.lean` 等（证明）。
- Molev，*Gelfand–Tsetlin bases for classical Lie algebras*，arXiv:math/0211289，(2.16)–(2.17)、(3.8)、Proposition 2.16。
- Su–Zhang，*Generalised Verma modules for the orthosymplectic Lie superalgebra osp(k|2)*，arXiv:0911.0735。
- 记号沿用 LLW 2019 §2.4。
