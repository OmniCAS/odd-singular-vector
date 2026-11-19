## 陈述

这一节的公式**不在论文里**。它是 LeanProver 在形式化 [[conjecture-8]] 时得到的；与文献的对照没有做。它对 \(\mathfrak{osp}(2m+1|2n)\) 与 \(\mathfrak{osp}(2m|2n)\)（论文 §2.4 的 Borel，\(\delta\) 在前）的三类奇正根 \(\beta=\delta_s+\epsilon_t\)、\(\delta_s-\epsilon_t\)、\(\delta_s\) 是同一个式子；\(\delta_s\) 只在 \(\mathfrak{osp}(2m+1|2n)\) 里是根，而且不是 isotropic 的。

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

1. \(Wv_\lambda^+\) 的权是 \(\lambda-\beta\)；
2. 若 \(2(\lambda+\rho,\beta)=(\beta,\beta)\)，\(Wv_\lambda^+\) 被 \(\mathfrak n^+\) 零化；
3. 若此外所有 \(A(x)\)（\(x\in R\)）与 \(B(k)\)（\(k\in C\)）在 \(\lambda\) 处都不为零，则 \(Wv_\lambda^+\ne0\)，它是权为 \(\lambda-\beta\) 的奇异向量。

\(\beta=\delta_s\pm\epsilon_t\) 是 isotropic 的，\((\beta,\beta)=0\)，条件 2 就是 atypical 条件 \((\lambda+\rho,\beta)=0\)；\(\beta=\delta_s\) 时条件是 \(a_s+s-m-1=0\)。条件 3 在超平面的一个非空 Zariski 开子集上成立。

## 例子

\(\mathfrak{osp}(3|2)\)（\(m=n=1\)），\(\beta=\delta_1+\epsilon_1\)，\(\lambda=(a\mid b_1)\)。atypical 条件是 \(a=b_1+1\)。这里 \(i_0=\bar\epsilon_1\)，\(R=\{\epsilon_1,(0)\}\)，\(C=\varnothing\)，\(l_1=b_1+\tfrac12\)，\(A(\epsilon_1)=-2l_1\)，\(A((0))=\tfrac12-l_1\)。四个子集 \(I\) 里，\(I=\{\epsilon_1\}\) 那一项含 \(F_{\bar\epsilon_1,\epsilon_1}=0\)，所以

\[
W=F_{\bar\epsilon_1,(0)}F_{(0),\epsilon_1}F_{\epsilon_1,\delta_1}-2l_1\,F_{\bar\epsilon_1,(0)}F_{(0),\delta_1}+l_1(2l_1-1)\,F_{\bar\epsilon_1,\delta_1}.
\]

第一项是三个单根向量之积；最后一项是 \(f_\beta=F_{\bar\epsilon_1,\delta_1}\) 本身。这个手写的展开与 Lean 定义的逐字转写在 12 个随机权上相等（算出来的）。

\(\mathfrak{osp}(6|2)\) 的 \(\delta_1+\epsilon_1\) 是 [[example-10]]：\(R\) 有 5 个基向量，\(W\) 是对 \(2^5\) 个子集的和，其中含 \(F_{x,\bar x}\) 的项是零。\(f_\beta\) 那一项的系数是 \(\prod_{x\in R}A(x)=-2l_1\,(l_1+l_2)(l_1+l_3)(l_1-l_2)(l_1-l_3)\)；\(l_1=b_1+2\)，\(l_2=b_2+1\)，\(l_3=b_3\)，所以除去 \(-2l_1\) 后它正是 Example 10 第 15 项的系数 \((b_1-b_2+1)(b_1+b_2+3)(b_1-b_3+2)(b_1+b_3+2)\)。为什么要除去 \(-2l_1\)，见下面“没有写成 Lean 的”。

## 直观理解

按 \(\delta\) 的次数分次，\(\mathfrak g_0=\mathfrak{gl}(n)\oplus\mathfrak{so}\) 是偶的，权 \(\lambda-\beta\) 的向量都落在 \(\mathfrak g_{-1}\otimes M_0(\lambda)\) 里（\(M_0\) 是 \(\mathfrak g_0\) 的 Verma 模）。两个 Casimir 元 \(\Omega_{\mathfrak{so}}\)、\(\Omega_{\mathfrak{gl}}\) 在 \(F_{x,k}v_\lambda^+\) 上是三角的：作用一次只多出“链再延长一步”的项。用乘积 \(\prod_{x\in R}(\Omega_{\mathfrak{so}}-c_x)\prod_{k\in C}(\Omega_{\mathfrak{gl}}-c_k)\) 把 \(f_\beta v_\lambda^+\) 推到两个 Casimir 的一个公共本征空间上，展开就是链和；标量之差 \(c_{i_0}-c_x\)、\(c_{\delta_s}-c_k\) 化简成 \(A(x)\)、\(B(k)\) 的倍数。这个乘积对每个 \(\lambda\) 都被 \(\mathfrak g_0\) 的正部分零化；在超平面上，\(\mathfrak{osp}\) 的 Casimir 元说明它也被奇的正根向量零化。

这与 [[conjecture-8]] 的 Lean 存在性证明用的是同一个乘积。那里只说明了它被 \(\mathfrak n^+\) 零化，在它为零的地方沿直线取极限；链和公式把这个乘积显式展开了。

## 与论文的公式的关系

- **\(\delta_s-\epsilon_t\).** 这时 \(R=\{\epsilon_1,\dots,\epsilon_{t-1}\}\)，\(A(\epsilon_k)=l_t-l_k=b_t-b_k-(t-k)\)，正是公式 (7) 在 \(\epsilon\) 位置上的 \(c_k\)。但 \(\delta\) 位置上 \(B(k)\) 与论文的 \(c_k\) 差 \(1\)，而且论文把 \(\mathfrak{gl}(n)\) 的链写在奇根向量的右边，这里写在左边，所以 \(W\) 与 [[proposition-9]] 的 \(S_{-\beta}\) 不是逐项相同的表达式。两者都给出奇异向量，由 Proposition 9 的唯一性（Lean 已认证），在 \(Wv_\lambda^+\ne0\) 的地方两个向量成比例。逐项的换算没有做。
- **\(\delta_s+\epsilon_t\).** 论文只给了 [[example-10]] 一个例子，并说公式不容易推广。按 PBW 单项式写，系数确实不都是一次因子之积（Example 10 第 5 项的系数是不可约的二次式）。链和换了写法：链上的根向量之积不是 PBW 单项式，在这种写法下系数是一次式之积。把它展开成 PBW 单项式，每个 PBW 系数是若干个这样的乘积的整系数组合，一般不再是乘积。

## 没有写成 Lean 的

Lean 只证了“所有 \(A\)、\(B\) 都不为零 \(\Rightarrow\) 非零”。下面这些有纸面证明（LeanProver 的证明稿，经另一个模型实例审稿，没有经过人审查），没有写成 Lean：

- **恰好在哪里为零.** 字母最多的 PBW 单项式（单根向量之积）在 \(W\) 里的系数记作 \(c_0\)。\(c_0=\pm1\)，只有一个例外：\(\mathfrak{osp}(2m|2n)\) 且 \(\beta=\delta_s+\epsilon_t\) 时 \(c_0=\pm2l_t\)，这时 \(W\) 恰在 \(l_t=0\) 上为零，\(W/c_0\) 的系数仍是多项式，并且对每个 \(\lambda\) 都不为零。其余情形 \(W\) 对每个 \(\lambda\) 都不为零。Example 10 里除去的 \(-2l_1\) 就是这个 \(c_0\)（相差符号）。
- **\(f_\beta\) 那一项.** 把 PBW 单项式的奇字母排在最右（SageMath 的实验与案例都用这个次序），非空的链都落在 \(U(\mathfrak n_0^-)F_{x_a,k_b}v_\lambda^+\) 里，所以 \(f_\beta v_\lambda^+\) 只来自空链，在 \(W\) 里的系数是 \(\prod_RA\prod_CB\)。除以 \(c_0\)，就是[猜测 C1](#/exp/fbeta-coefficient) 的乘积（相差一个常数）。换一种 PBW 次序，这个系数会变。
- **\(\delta_s\) 的唯一性**，以及 \(\epsilon\) 在前的 Borel（例如 \(\mathfrak{osp}(2|2n)\) 的 distinguished Borel）上的同类公式；纸面证明对 \(\mathfrak{osp}(2m|2n)\) 的这种 Borel 也成立。

## 证据与范围

- Lean：九条陈述 `chain_plus_weight` {{lean:chain_plus_weight}}、`chain_plus_primitive` {{lean:chain_plus_primitive}}、`chain_plus_singular` {{lean:chain_plus_singular}}、`chain_minus_weight` {{lean:chain_minus_weight}}、`chain_minus_primitive` {{lean:chain_minus_primitive}}、`chain_minus_singular` {{lean:chain_minus_singular}}、`chain_zero_weight` {{lean:chain_zero_weight}}、`chain_zero_primitive` {{lean:chain_zero_primitive}}、`chain_zero_singular` {{lean:chain_zero_singular}}，对 \(\mathfrak{osp}(2M+1|2N)\) 与 \(\mathfrak{osp}(2M|2N)\) 的全部 \(M,N\)。证明的四步见[形式化条目](#/lean/item/chain-formula)。
- 可信定义的转写用程序核对过（不是证明）：把 `Defs/OSPChain.lean` 逐字搬到 Python，在 \(N+M\le4\) 的 152 个情形里，向量在超平面上被 \(\mathfrak n^+\) 零化、权正确、与解线性方程组得到的奇异向量成比例；其中向量为零的 15 例都是 \(\mathfrak{osp}(2M|2N)\)、\(\delta_s+\epsilon_t\) 的 \(l_t=0\)。

## 在论文中的作用

论文 §2.4 只对 \(\delta_s-\epsilon_t\) 给出公式（Proposition 9），对 \(\delta_s+\epsilon_t\) 只有 Example 10。链和公式给出 \(\mathfrak{osp}\) 的这两类根（以及 \(\delta_s\)）的奇异向量的统一写法；对 \(\delta_s+\epsilon_t\)，它是 Conjecture 8 里那个同态的像的显式表达式（在它不为零的地方）。它是本仓库的结果，不是论文的。

## 出处

- LeanProver 的形式化：`lean/OddSingularVector/Defs/OSPChain.lean`（定义），`lean/OddSingularVector/OSP/ChainFormula.lean`（证明）。
- 记号沿用 LLW 2019 §2.4。
