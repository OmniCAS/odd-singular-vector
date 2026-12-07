## 定义

设 \(\mathfrak b\) 是 basic 李超代数的一个 Borel，\(\beta\) 是奇正根，\(H_\beta=\{\lambda:2(\lambda+\rho,\beta)=(\beta,\beta)\}\)，\(V_\beta(\lambda)\) 是 \(M(\lambda)\) 里权为 \(\lambda-\beta\) 的奇异向量（连同零）。**失败集合**是

\[
F(\mathfrak b,\beta)=\{\lambda\in H_\beta:\ \dim V_\beta(\lambda)\ge2\}.
\]

它是 \(H_\beta\) 的 Zariski 闭子集（方程组的系数是 \(\lambda\) 的多项式，维数 \(\ge2\) 是子式为零）。超平面之外为零是 Casimir 论证，处处成立；奇反射能传过去的地方（例如 \(\mathfrak{osp}\) 的每个 Borel），超平面上不为零也已证明，那里二分成立就是 \(F(\mathfrak b,\beta)=\varnothing\)。记 \(\Lambda=\lambda+\rho\)，\(\kappa=\Lambda-\beta\)。

## 证据与范围

以下是**算出来的**（精确运算，\(\lambda\) 取符号参数，在 \(H_\beta\) 上分层，对每个 \(\lambda\) 成立，只对算过的代数成立）：

- \(\mathfrak{osp}\)：13 个代数（到 \(\mathfrak{osp}(6|4)\)、\(\mathfrak{osp}(7|2)\)、\(\mathfrak{osp}(2|8)\)），偶部分取定时的全部 Borel 与全部奇正根，583 对；41 对的失败集合非空，都是 \(\beta=\delta_s+\epsilon_t\)。\(\mathfrak{osp}(2|2n)\)、\(\mathfrak{osp}(3|2)\)、\(\mathfrak{osp}(5|2)\)、\(\mathfrak{osp}(7|2)\) 里都是空的。
- **形状.** 116 个分量（100 个是 \(\{\dim\ge2\}\) 的，16 个是 \(\{\dim\ge3\}\) 的）全是仿射子空间，每个形如 \(\{\Lambda\perp x_1,\dots,x_r\}\)（\(\Lambda\) 型）或 \(\{\kappa\perp x_1,\dots,x_r\}\)（\(\kappa\) 型），\(x_j\) 是 3 个或 4 个字母（\(\delta_s\)、\(\epsilon_t\)），两种各占一半，由 \(\Lambda\mapsto\beta-\Lambda\) 成对互换。
- **维数.** 分量一般点上：86 个是 2，14 个是 3（同一个 Borel 里有三条支路）；另有两个点上是 5（\(\mathfrak{osp}(6|4)\)，字母 \(\epsilon_1\,\delta_2\,\epsilon_2\,\delta_1\,\epsilon_3\)，\(\beta=\delta_2+\epsilon_1\)，\(\Lambda=0\) 与 \(\kappa=0\)）。
- \(G(3)\)：4 个 Borel、28 对里只有一个非空：两个孤立的点，二维，既不是 \(\Lambda\) 型也不是 \(\kappa\) 型，来自非迷向的单根 \(\delta\)。\(F(4)\)：6 个 Borel、48 对里 6 个非空，共 20 条直线，二维，都是 \(\Lambda\) 型或 \(\kappa\) 型。
- \(D(2,1;\alpha)\)（9 个 \(\alpha\) 值）：只有单根全是奇根的 Borel、\(\beta=\alpha_1+\alpha_2+\alpha_3\) 一个非空，\(F=\{0,\beta\}\)。这一条已在 Lean 里认证，对每个 \(\alpha\ne0,-1\)。

**两条支路能解释多少.** 100 个 \(\{\dim\ge2\}\) 的分量里，82 个由同一个 Borel 里的两条（或三条）支路解释，18 个不能（“问题 Q”照原样不成立）。按类来说都能：

**猜想 Q′**（只有计算）. 设偶部分取定时各 Borel 的奇单根都迷向。对 \(\lambda\in H_\beta\)，令 \(C(\lambda)\) 为从 \(\mathfrak b\) 经对 \(\Lambda\)、\(\kappa\) 都 typical 的奇反射能到的 Borel 的集合，\(T_{\tilde{\mathfrak b}}\) 为奇反射给出的同构 \(V^{\tilde{\mathfrak b}}_\beta\to V^{\mathfrak b}_\beta\)。则

\[
V_\beta(\lambda)=\sum_{\tilde{\mathfrak b}\in C(\lambda)}T_{\tilde{\mathfrak b}}\big(S^+_{\tilde{\mathfrak b}}(\lambda)+S^-_{\tilde{\mathfrak b}}(\lambda)\big),
\]

其中 \(S^+\) 是落在某个 \(N_\alpha(\lambda)=U(\mathfrak n^-)f_\alpha v\)（\(\alpha\) 是迷向单根，\((\Lambda,\alpha)=0\)）里的奇异向量之和，\(S^-\) 是落在某个 \(f_\alpha M(\lambda)\)（\((\kappa,\alpha)=0\)）里的之和。在 \(H_\beta\) 的一般点上这是平凡的（\(\beta\) 在类里某个 Borel 上是单根）。在 \(\mathfrak{osp}\) 的 116 个分量、\(F(4)\) 的 20 条直线与 \(D(2,1;\alpha)\) 上成立；一般情形没有证明。\(G(3)\) 那两个点要把非迷向的单根 \(\delta\) 的支路算进去。

**纸面证明的部分.** 失败集合是闭的；沿对 \(\Lambda\)、\(\kappa\) 都 typical 的奇反射维数不变，所以若终点的 Borel 上二分成立，\(F(\mathfrak b,\beta)\) 包含在超平面 \((\Lambda,\alpha_i)=0\)、\((\kappa,\alpha_i)=0\) 之并里；两条支路给出的下界与 \(\mathfrak{osp}(2m|2n)\) 的一族见 [[two-branches]]。

## 在论文中的作用

论文之外。按任意 Borel 来读 [[conjecture-8]]，它说的是每个失败集合都是空的；这里记录哪些不空、长什么样。

## 常见误区

- 失败集合的分量成对出现，看起来像 Verma 模同态的一个对偶 \(\mathrm{Hom}(M(\mu),M(\lambda))\cong\mathrm{Hom}(M(-\lambda-2\rho),M(-\mu-2\rho))\) 给出的；超的情形下这个对偶没有证明，这里没有用它。
- 这些数字只对算过的代数成立；失败集合的一般刻画（哪些子空间出现，维数 3 与 5 的规律）没有解决。

## 出处

- LeanProver 计算：`computations/open/` 的 `strat_all.py`、`taskA.py`、`taskB.py`、`taskC.py`、`compare_AB.py`（本仓库），见[计算核对](#/computations?at=open-failure-sets)。
