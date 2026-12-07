上一章的定理只管“恰有一个奇单根、分次深度不超过 2”的 Borel。这一章讲其余的 Borel：\(\mathfrak{gl}(m|n)\) 的**每个** Borel 子代数都有同样的二分，并且有一个显式的奇异向量；这个结果可以归到其他型里支撑是 A 型的根上；奇反射能把一部分结论传给别的 Borel；但对有几个奇单根的 Borel，二分一般**不成立**：最小的例子在 \(D(2,1;\alpha)\) 里，那里对每个 \(\lambda\) 的答案已认证；原因是两条互不相交的“支路”，由此在 \(\mathfrak{osp}(2m|2n)\) 里有无穷多的例子。之后是 \(\mathfrak{osp}\)、\(G(3)\)、\(F(4)\) 全部 Borel 的计算，\(F(4)\) 的第三个 Borel，\(\mathfrak{sl}(n|n)\)、\(\mathfrak{psl}(n|n)\)，以及最终的覆盖表。

这一章的结论大多是**纸面证明**（LeanProver 的证明稿，经另一个模型实例审稿，没有经过人审查，没有形式化）或**算出来的**（精确计算，只对算过的情形成立），每一条都标明。已在 Lean 里认证的是：\(\mathfrak{gl}(m|n)\) 与 \(\mathfrak{sl}(m|n)\)（\(m\ne n\)）各自的两个 Borel（标准的与两块对调的，[上一章](#/classification)），以及下面的反例：\(D(2,1;\alpha)\) 单根全是奇根的那个 Borel 上，对每个 \(\lambda\) 的完整答案（[登记表](#/lean/item/d21-mixed)、[登记表](#/lean/item/d21-mixed-all)）。记号与问题同上一章：\(V_\beta(\lambda)\) 是 \(M(\lambda)\) 里权为 \(\lambda-\beta\)、被 \(\mathfrak n^+\) 零化的向量，超平面 \(H_\beta=\{\lambda:2(\lambda+\rho,\beta)=(\beta,\beta)\}\)，“二分成立”指对每个 \(\lambda\)：\(\lambda\notin H_\beta\) 时 \(V_\beta(\lambda)=0\)，\(\lambda\in H_\beta\) 时 \(\dim V_\beta(\lambda)=1\)。超平面之外为零的那一半对每个 basic 型、每个 Borel、每个正根都成立（Casimir 元的论证，与分次无关）。

## 设定：gl(m|n) 的任意 Borel

取超空间 \(V\) 的一组齐次基 \(z_1,\dots,z_N\)，奇偶 \(|1|,\dots,|N|\) 任意，记 \(\sigma_i=(-1)^{|i|}\)。\(\mathfrak g=\mathfrak{gl}(V)\) 的矩阵单位 \(E_{ij}\) 的奇偶是 \(|i|+|j|\)，

\[
[E_{ij},E_{kl}]=\delta_{jk}E_{il}-(-1)^{(|i|+|j|)(|k|+|l|)}\delta_{li}E_{kj}.
\]

\(\mathfrak h\) 是对角阵，\(\mathfrak b\) 是上三角阵，单根向量 \(e_a=E_{a,a+1}\)。\(\varepsilon_i\) 记 \(z_i\) 的权（不管奇偶；本书别处把偶的记作 \(\delta\)、奇的记作 \(\epsilon\)，这一章不用这个区分），型是超迹型 \((\varepsilon_i,\varepsilon_j)=\sigma_i\delta_{ij}\)，权写成 \(\lambda=(\lambda_1,\dots,\lambda_N)\)。包含对角阵的每个 Borel 子代数恰好对应基的一种排法，所以这个设定包括了 \(\mathfrak{gl}(m|n)\) 的全部 Borel；“偶的全在前”与“奇的全在前”是上一章的两个，其余的有几个奇单根（奇偶在相邻位置之间变一次，就有一个奇单根）。

对 \(1\le i<j\le N\)，正根 \(\beta_{ij}=\varepsilon_i-\varepsilon_j\)（奇偶是 \(|i|+|j|\)），令

\[
L_{ij}(\lambda)=(\lambda+\rho,\beta_{ij})-\tfrac12(\beta_{ij},\beta_{ij})=\sigma_i\lambda_i-\sigma_j\lambda_j+\sum_{i<a<j}\sigma_a,
\]

并对从 \(j\) 降到 \(i\) 的每条链 \(j=i_0>i_1>\dots>i_s=i\) 求和：

\[
w_{ij}(\lambda)=\sum_{j=i_0>i_1>\dots>i_s=i}\Big(\prod_{i<r<j,\ r\notin\{i_1,\dots,i_{s-1}\}}\sigma_r\,L_{ir}(\lambda)\Big)\,E_{i_0i_1}E_{i_1i_2}\cdots E_{i_{s-1}i_s}\,v_\lambda,\qquad w_{ii}(\lambda)=v_\lambda.
\]

系数是没有走到的位置 \(r\) 上的一次式之积。走遍全部位置的那条链 \(E_{j,j-1}\cdots E_{i+1,i}v_\lambda\) 的系数是 \(1\)，而这些乘积都是某个 PBW 次序下的单项式，所以 \(w_{ij}(\lambda)\) 对每个 \(\lambda\) 都不为零。

## 定理

**定理.** 设 \(\mathfrak b\) 是 \(\mathfrak{gl}(m|n)\) 的任意一个包含对角阵的 Borel 子代数（记号如上），\(\beta=\beta_{ij}\) 是任意正根（偶的或奇的），\(\lambda\in\mathfrak h^*\)。则

(a) 权为 \(\lambda-\beta\)、被所有 \(e_a\)（\(a\ne j-1\)）零化的向量恰好构成直线 \(\mathbb C\,w_{ij}(\lambda)\)；

(b) \(e_{j-1}w_{ij}(\lambda)=\sigma_{j-1}L_{ij}(\lambda)\,w_{i,j-1}(\lambda)\)；

(c) \(2(\lambda+\rho,\beta)=(\beta,\beta)\) 时 \(V_\beta(\lambda)=\mathbb C\,w_{ij}(\lambda)\)，否则 \(V_\beta(\lambda)=0\)。

所以对 \(\mathfrak{gl}(m|n)\) 的每个 Borel 子代数与每个奇正根，二分成立，并且超平面上的奇异向量由显式的 \(w_{ij}(\lambda)\) 张成。

**状态**：纸面证明。另外算过（不是证明）：\(N\le7\) 时首尾奇偶不同的全部 63 个奇偶序列，\(\lambda\) 取符号参数，用常数主元消元只剩一个未知数，余下的方程是常数乘 \(L\)；\(N\le7\) 的全部 252 个奇偶序列，公式给出的 \(w\) 满足 \(e_aw=0\)（\(a\le N-2\)）与 (b)，作为 \(\lambda\) 的多项式恒等。标准 Borel 与两块对调的 Borel 已在 Lean 里认证（[\(\mathfrak{gl}(m|n)\) 的第二个 Borel](#/lean/item/gl-second)）。

对标准 Borel 与奇的 \(\beta\)，(c) 在超平面上就是 [[theorem-1]]（那里的向量 \(S_{-\beta}v_\lambda^+\) 因而是 \(w_{ij}(\lambda)\) 的倍数，两个公式没有逐项比较），超平面之外是上一章的认证结果。对偶的 \(\beta\) 与 \(\mathfrak{gl}(N)\)，\(w_{ij}\) 就是经典的降算子公式：\((\lambda+\rho,\beta^\vee)=1\) 时权 \(s_\beta\cdot\lambda\) 的奇异向量。对 \(\mathfrak{gl}(m|n)\) 的任意 Borel（每一种奇偶排法）与对它和标准 Borel 都为正的奇根，这样的显式表达式是已知的：对降链求和、系数是一次因子之积的 Šapovalov 元，见“出处”。那里没有维数与唯一性的结论，也没有“超平面之外为零”。这里补上的是：对每个 \(\lambda\)，(a) 那条直线与 (b) 的递推，以及由此得到的二分，即超平面上每一点恰好一维、超平面之外为零。\(w_{ij}\) 与已有的表达式同形，两者没有逐项比较；在超平面上，两者由 (c) 成比例。

## 一个例子：gl(2|2)

取 \(\mathfrak{gl}(2|2)\)，基的奇偶依次是偶、奇、偶、奇（三个奇单根），\(\beta=\varepsilon_1-\varepsilon_4\)。这时 \(L_{12}=\lambda_1+\lambda_2\)，\(L_{13}=\lambda_1-\lambda_3-1\)，\(L_{14}=\lambda_1+\lambda_4\)，四条链给出

\[
w=\big(E_{43}E_{32}E_{21}+(\lambda_1-\lambda_3-1)E_{42}E_{21}-(\lambda_1+\lambda_2)E_{43}E_{31}-(\lambda_1+\lambda_2)(\lambda_1-\lambda_3-1)E_{41}\big)v_\lambda,
\]

它恰在 \(\lambda_1+\lambda_4=0\) 时是奇异向量。

## 证明的思路

完整的证明在本仓库的论文里（见“出处”）；这里是骨架。由下面“归到支撑上”，可以设 \(i=1\)、\(j=N\)。记 \(\beta_k=\varepsilon_1-\varepsilon_k\)，\(L_k=L_{1k}\)，\(X_k(\lambda)\) 为权 \(\lambda-\beta_k\)、被 \(e_a\)（\(a\le k-2\)）零化的向量。

1. **一个双射 \(X_N\to X_{N-1}\).** \(E_{N,k}\)（\(k<N\)）张成 \(\mathfrak n^-\) 里括号为零的理想，权 \(\lambda-\beta_N\) 的向量唯一地写成 \(\sum_kE_{N,k}y_k\)，\(y_k\) 的权是 \(\lambda-\beta_k\)。被 \(e_a\)（\(a\le N-2\)）零化，等价于 \(y_k\in X_k(\lambda)\)，并且 \(y_{k-1}=\sigma_{k-1}\sigma_k\,e_{k-1}y_k\)。所以 \(w\mapsto y_{N-1}\) 是线性双射，归纳得 \(\dim X_N(\lambda)=1\)，对每个 \(\lambda\)。
2. **递推 \(\varphi_k=\sigma_{k-1}L_k\).** 取 \(X_k\) 的生成元 \(\tilde w_k\)，有 \(e_{k-1}\tilde w_k=\varphi_k(\lambda)\tilde w_{k-1}\)。比较 \(E_{k-1,k-2}\) 处的分量得递推 \(\varphi_k=(\lambda-\beta_{k-1})(h_{k-1})+\sigma_{k-2}\sigma_{k-1}\varphi_{k-1}\)，\(h_{k-1}=E_{k-1,k-1}-\sigma_{k-1}\sigma_kE_{kk}\)；归纳得 \(\varphi_k=\sigma_{k-1}L_k\)。
3. **展开.** 把 \(\tilde w_k\) 的分解逐层展开，就是对链求和的 \(w_{1k}\)；这给出 (a)、(b)。被 \(\mathfrak n^+\) 零化还差 \(e_{N-1}\)，它把 \(w_{1N}\) 乘上 \(\sigma_{N-1}L_N\) 送到不为零的 \(w_{1,N-1}\)，而 \(2L_N=2(\lambda+\rho,\beta)-(\beta,\beta)\)，这就是 (c)。

## 归到支撑上；支撑是 A 型的根

**归到支撑上**（纸面证明）。正根 \(\beta=\sum n_\alpha\alpha\) 的支撑 \(S\) 是 \(n_\alpha\ne0\) 的单根。由 \(\mathfrak h\) 与 \(S\) 张成的根空间组成的子代数 \(\mathfrak l_S\)，以 \(S\) 为单根，有自己的 Borel 与 Verma 模 \(M_{\mathfrak l}(\lambda)\)。权 \(\lambda-\beta\) 的向量都落在 \(M_{\mathfrak l}(\lambda)\) 里，它被 \(\mathfrak n^+\) 零化当且仅当被 \(\mathfrak l_S\) 的正部分零化，两边的超平面也相同（每个 Borel 的每个单根 \(\alpha\) 都满足 \((\rho,\alpha)=(\alpha,\alpha)/2\)，这是一个标准事实）。所以 \(V_\beta(\lambda)\) 只依赖于支撑。

**支撑是 A 型的根**（纸面证明）。若 \(S\) 里的根恰好是 \(\pm(\alpha_a+\dots+\alpha_c)\) 这种形状（\(S\) 适当排序后），则 \([\mathfrak l_S,\mathfrak l_S]\cong\mathfrak{sl}(p|q)\)，问题归到上面的定理，二分成立。这一步要求 \(\mathfrak g\) 的根空间都是一维的，所以不包括 \(\mathfrak{psl}(2|2)\)。由此：

- \(\mathfrak{sl}(m|n)\)，\(m\ne n\)：**每个** Borel 子代数都有二分，用同样的向量（标准的与两块对调的两个已在 Lean 里认证，[登记表](#/lean/item/sl-second)）；
- \(\mathfrak{osp}(\ell|2n)\) 由一组字母的排法 \(z_1>\dots>z_k\) 给出的 Borel：每个正根 \(z_a-z_c\)，以及 \(\ell\) 为偶、\(z_k\) 是 \(\epsilon\) 时的 \(z_a+z_k\)；
- \(D(2,1;\alpha)\)、\(F(4)\) 的每个奇单根，\(G(3)\) 的每个迷向奇单根，以及支撑是这种链的根。\(G(3)\) 有的 Borel 带非迷向的奇单根 \(\delta\)，这时 \(2\delta\) 是根，支撑不是 A 型。

## 奇反射：能传过去什么

设 \(\alpha\) 是 \(\mathfrak b\) 的迷向奇单根，\(\mathfrak b'\) 是把 \(\alpha\) 换成 \(-\alpha\) 得到的 Borel。对 \(\mathfrak b\) 为正、不等于 \(\alpha\) 的根 \(\beta\)，乘 \(f_\alpha\) 把 \(\mathfrak b\)-奇异向量送到 \(\mathfrak b'\)-奇异向量，乘 \(e_\alpha\) 送回来，两次合起来是乘一个与 \(\lambda\) 有关的数；在两个超平面之外这是同构，超平面也一一对应（纸面证明）。

**命题**（纸面证明）. 设 \(\mathfrak b\)、\(\mathfrak b_0\) 的偶部分相同，奇根 \(\beta\) 对两者都为正，并且对 \(\mathfrak b_0\) 二分成立。则对 \(\mathfrak b\)：

- 对**每个** \(\lambda\)，\(V_\beta(\lambda)\ne0\) 当且仅当 \(\lambda\in H_\beta\)；
- 对一般的 \(\lambda\in H_\beta\)（除去有限个不包含 \(H_\beta\) 的超平面），\(\dim V_\beta(\lambda)=1\)。

证明：从 \(\mathfrak b_0\) 经一串奇反射走到 \(\mathfrak b\)，每一步的单根都不与 \(\beta\) 成比例；一般的 \(\lambda\) 处维数相同；再用维数的上半连续性得到整个超平面上都不为零，超平面之外用 Casimir 元。

由此，\(\mathfrak{osp}(\ell|2n)\) 的每个 Borel 与每个奇正根、\(D(2,1;\alpha)\) 第四个 Borel 的 \(\varepsilon_1+\varepsilon_2+\varepsilon_3\)、\(F(4)\) 第三个 Borel 的两个次数为 3 的根，都有前一条（每个 \(\lambda\)）和后一条（一般的 \(\lambda\)）。下一节说明，“一般的 \(\lambda\)”不能改成“每个 \(\lambda\)”。

## 二分不成立的例子：D(2,1;α)

**定理**（**认证**）. 设 \(\mathfrak g=D(2,1;\alpha)\)，\(\alpha\ne0,-1\)，\(\mathfrak b\) 是单根

\[
\alpha_1=-\varepsilon_1+\varepsilon_2+\varepsilon_3,\quad \alpha_2=\varepsilon_1-\varepsilon_2+\varepsilon_3,\quad \alpha_3=\varepsilon_1+\varepsilon_2-\varepsilon_3
\]

全是奇根的那个 Borel，\(\beta=\alpha_1+\alpha_2+\alpha_3=\varepsilon_1+\varepsilon_2+\varepsilon_3\)（迷向的奇正根）。则对每个 \(\lambda\)：

\[
\dim V_\beta(\lambda)=\begin{cases}2, & \lambda=0\ \text{或}\ \lambda=\beta,\\ 1, & \lambda\in H_\beta,\ \lambda\ne0,\beta,\\ 0, & \lambda\notin H_\beta,\end{cases}
\]

\(\dim\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))\) 与之相同。三个奇单根各自的二分成立（纸面证明）。连同只有一个奇单根的三个 Borel（已认证），\(D(2,1;\alpha)\) 的四个 Borel、全部奇正根、全部权都有了认证的答案。

**证明.** 记 \(c_k=(\alpha_i,\alpha_j)\)（\(\{i,j,k\}=\{1,2,3\}\)），则 \(c_1+c_2+c_3=0\)，每个 \(c_k\ne0\)，\((\beta,\alpha_i)=-c_i\)。三个单根都迷向，所以 \(\rho=0\)，\(H_\beta=\{(\lambda,\beta)=0\}\)。记 \(\lambda_i=(\lambda,\alpha_i)\)。

1. 超平面之外为零：Casimir 元。
2. 在 \(\alpha_i\) 处做奇反射，得到的 Borel 只有一个奇单根（\(\varepsilon_i\) 在前的那个），对它 \(\beta\) 的二分已认证。\(\lambda_i\ne0\) 且 \(\lambda_i\ne-c_i\) 时这个奇反射给出同构（上一节），所以只要有一个 \(i\) 满足这两条，\(\dim V_\beta(\lambda)=1\)。
3. 剩下的是每个 \(\lambda_i\in\{0,-c_i\}\)。令 \(T=\{i:\lambda_i=-c_i\}\)，则 \(0=(\lambda,\beta)=\sum_i\lambda_i=-\sum_{i\in T}c_i\)。由于 \(c_1+c_2+c_3=0\) 而每个 \(c_k\ne0\)，只能 \(T=\varnothing\) 或 \(T=\{1,2,3\}\)，即 \(\lambda=0\) 或 \(\lambda=\beta\)。
4. 在这两点直接解方程。权 \(\lambda-\beta\) 的向量都写成 \(w=\sum_\pi a_\pi f_{\pi(1)}f_{\pi(2)}f_{\pi(3)}v\)（对六个置换求和），六个乘积张成五维的权空间，之间恰有一个线性关系。由 \(e_if_j=-f_je_i+\delta_{ij}h_i\)，\(e_1w=0\) 是两个方程
\(
(\lambda_1+c_1)a_{123}-(\lambda_1-c_2)a_{213}+\lambda_1a_{231}=0,\qquad (\lambda_1+c_1)a_{132}-(\lambda_1-c_3)a_{312}+\lambda_1a_{321}=0,
\)
\(e_2w=0\)、\(e_3w=0\) 由轮换 \(1\to2\to3\to1\) 得到。\(\lambda=0\) 时六个方程化为三个独立的方程 \(c_1a_{123}+c_2a_{213}=0\)、\(c_1a_{132}+c_3a_{312}=0\)、\(c_2a_{231}+c_3a_{321}=0\)；\(\lambda=\beta\) 时同样剩下三个。两种情形的解都构成三维空间，它包含那个线性关系，所以 \(\dim V_\beta=3-1=2\)。∎

\(\lambda=0\) 处的两个向量可以写出来。在 \(M(0)\) 里令

\[
w_3=(c_2f_1f_2-c_1f_2f_1)f_3v,
\]

\(w_1\)、\(w_2\) 由轮换得到。\(e_3\) 与 \(f_1,f_2\) 反交换，\(e_3f_3v=0\)，所以 \(e_3w_3=0\)；用 \(c_1+c_2+c_3=0\) 直接算出 \(e_1w_3=0\)、\(e_2w_3=0\)。在 PBW 基里，\(w_1\) 在 \(g_1f_1v\)（\(g_1=[f_2,f_3]\)）上的系数是 \(-c_2\ne0\)，而 \(w_3\) 在那里的系数是零，所以 \(w_1,w_3\) 线性无关。

**Lean 里认证的**：对 \(\alpha\ne0,-1\)，\(\lambda=0\) 在超平面上，\(M(0)\) 里有两个线性无关的权为 \(-\beta\) 的奇异向量（[登记表](#/lean/item/d21-mixed)）；以及上面定理的全部：\(\beta\) 在超平面 \(\{(\lambda,\beta)=0\}\) 上，超平面之外为零，超平面上 \(\lambda\ne0,\beta\) 时一维，\(\lambda=0\) 与 \(\lambda=\beta\) 时恰好二维，三条各连同 \(\mathrm{Hom}\) 的说法，共七条（[登记表](#/lean/item/d21-mixed-all)）。Lean 的证明照上面的路线走：能用奇反射的地方用奇反射，其余解那六个方程。

**原因.** \(\lambda=0\) 时每个 \(f_iv\) 都是奇异向量，而 \(M(-\alpha_i)\) 里有对应偶根 \(\alpha_j+\alpha_k\) 的奇异向量；这给出三个同态 \(M(-\beta)\to M(0)\)，它们之间只有一个线性关系。在 A 型里，这种排布中三个奇单根有两个互相正交，对应的 \(f\) 反交换，这几个合成重合（上面的定理）；这里三个单根两两不正交。\(\lambda=\beta\) 是对称的另一侧。下一节把这个机制写成一般的命题。

**算出来的**（精确运算，\(\lambda\) 取符号参数）：\(D(2,1;\alpha)\) 取 \(\alpha=2,3,\tfrac12,\tfrac57,1,-\tfrac32,-4,\tfrac73,-\tfrac29\)，括号照 Lean 的可信定义转写；四个 Borel 的全部奇正根里，只有这个 Borel 的 \(\beta\) 不成立，\(\dim V_\beta(\lambda)\ge2\) 的 \(\lambda\) 恰好是 \(0\) 与 \(\beta\)，维数是 2。

**对 Conjecture 8 的读法.** 论文对“相对于一个三角分解”的 Verma 模提出 [[conjecture-8]]。按任意 Borel 来读，它的结论在这个例子里不成立。对标准 Borel（上一章）与 \(\mathfrak{gl}(m|n)\) 的每个 Borel（本章的定理），它成立。

## 两条支路

上面的例子背后有一个一般的机制（纸面证明，细节见 [[two-branches]]）。记 \(\Lambda=\lambda+\rho\)，\(\kappa=\Lambda-\beta\)。设 \(\alpha\) 是 \(\mathfrak b\) 的迷向奇单根；这时 \((\rho,\alpha)=0\)，所以 \((\lambda,\alpha)=(\Lambda,\alpha)\)。

1. **一条支路.** 若 \((\lambda,\alpha)=0\)，则 \(f_\alpha v_\lambda\) 是奇异向量，给出同态 \(\varphi_\alpha:M(\lambda-\alpha)\to M(\lambda)\)，像是 \(N_\alpha(\lambda)=U(\mathfrak n^-)f_\alpha v_\lambda\)。\(M(\lambda-\alpha)\) 里不在 \(\varphi_\alpha\) 的核里的奇异向量，被送成 \(M(\lambda)\) 里非零的奇异向量。另一侧：若 \(y\) 是 \(M(\lambda)\) 里权为 \(\lambda-\beta+\alpha\) 的奇异向量，\((\kappa,\alpha)=0\)，则 \(f_\alpha y\) 是奇异向量。
2. **两条支路不相交.** 若 \(\alpha\ne\alpha'\) 是两个迷向奇单根，\((\alpha,\alpha')\ne0\)，则
\(
U(\mathfrak n^-)f_\alpha\cap U(\mathfrak n^-)f_{\alpha'}=0,\qquad f_\alpha U(\mathfrak n^-)\cap f_{\alpha'}U(\mathfrak n^-)=0 .
\)
要点：\(g=[f_\alpha,f_{\alpha'}]\) 不为零（\([e_\alpha,g]=-(\alpha,\alpha')f_{\alpha'}\)），并且与 \(f_\alpha\)、\(f_{\alpha'}\) 交换；在 \(f_\alpha,f_{\alpha'},g\) 张成的子代数的包络代数里直接比较基，再用 PBW。若 \((\alpha,\alpha')=0\)，交是 \(U(\mathfrak n^-)f_{\alpha'}f_\alpha\ne0\)。A 型里一个奇根支撑两端的奇单根互相正交：这就是上面的定理里二分成立、这里不成立的差别。
3. **两条支路给出两维.** 设 \(\alpha_1\ne\alpha_2\) 如上，\((\Lambda,\alpha_1)=(\Lambda,\alpha_2)=0\)，并且每个 \(M(\lambda-\alpha_i)\) 里有一个权为 \(\lambda-\beta\) 的奇异向量 \(z_i\)，不在 \(\varphi_{\alpha_i}\) 的核里。则 \(\varphi_{\alpha_1}(z_1)\)、\(\varphi_{\alpha_2}(z_2)\) 线性无关，\(\dim V_\beta(\lambda)\ge2\)。\(\kappa\) 一侧对称：\((\kappa,\alpha_i)=0\)，用 \(f_{\alpha_i}y_i\)。
4. **一个判据.** 设 \(\alpha_1,\alpha_2\) 在 \(\beta\) 里的系数都是 1，\(\gamma_i=\beta-\alpha_i\) 是正根（必然是偶的、非迷向的），支撑是 A 型。则在超平面里两个余维 2 的仿射子空间
\(
Z^+=\{(\Lambda,\alpha_1)=(\Lambda,\alpha_2)=(\Lambda,\beta)=0\},\qquad Z^-=\{(\kappa,\alpha_1)=(\kappa,\alpha_2)=(\kappa,\beta)=0\}
\)
上 \(\dim V_\beta(\lambda)\ge2\)。证明：在 \(Z^+\) 上 \(\lambda-\alpha_i\) 落在 \(\gamma_i\) 的超平面上，支撑是 A 型的偶根有二分，所以 \(z_i\) 存在；看权就知道它不在 \(\varphi_{\alpha_i}\) 的核里。\(Z^-\) 同样。

在 \(D(2,1;\alpha)\) 里，\(\gamma_i=\alpha_j+\alpha_k\)，\(Z^+=\{0\}\)，\(Z^-=\{\beta\}\)。

**转移**（纸面证明）. 沿一串奇反射，若每一步的单根 \(\alpha_i\) 都满足 \((\Lambda,\alpha_i)\ne0\ne(\kappa,\alpha_i)\)，维数不变。所以失败集合不落在这些超平面里的分量会传过去；若终点的 Borel 上二分成立，起点的失败集合就包含在超平面 \((\Lambda,\alpha_i)=0\)、\((\kappa,\alpha_i)=0\) 之并里。

## osp(2m|2n) 的一族失败

**命题**（纸面证明）. 设 \(\mathfrak g=\mathfrak{osp}(2m|2n)\)，\(m\ge2\)，\(n\ge1\)，Borel 的字母序列以 \(\dots\delta\,\epsilon\) 结尾（\(\delta=\delta_1\) 是最后一个 \(\delta\)，\(\epsilon=\epsilon_m\) 是最后一个 \(\epsilon\)）。对排在 \(\delta\) 之前的每个 \(\epsilon_i\)，\(\beta=\epsilon_i+\delta\) 是迷向的奇正根，并且在超平面里两个余维 2 的仿射子空间

\[
Z^+=\{(\Lambda,\epsilon_i)=(\Lambda,\delta)=(\Lambda,\epsilon)=0\},\qquad Z^-=\beta+Z^+
\]

上 \(\dim V_\beta(\lambda)\ge2\)。

证明：最后两个单根 \(\delta-\epsilon\)、\(\delta+\epsilon\) 是迷向奇根，互不正交（\((\delta-\epsilon,\delta+\epsilon)=(\delta,\delta)-(\epsilon,\epsilon)\ne0\)），在 \(\beta\) 里的系数都是 1；\(\gamma_1=\epsilon_i+\epsilon\)、\(\gamma_2=\epsilon_i-\epsilon\) 是偶正根，支撑都是 A 型（\(\gamma_1\) 的支撑是字母 \(\epsilon_i,\dots,\delta,-\epsilon\) 的链，因为 \(\delta+\epsilon=\delta-(-\epsilon)\)）。用上一节的判据；\(\Lambda\perp\delta-\epsilon,\delta+\epsilon,\beta\) 就是 \(\Lambda\perp\epsilon_i,\delta,\epsilon\)。

\(\mathfrak{osp}(4|2)\) 取字母 \(\epsilon_1\,\delta_1\,\epsilon_2\) 就是 \(D(2,1;1)\)，回到上一节的例子。沿奇反射还能传得更远：\(\mathfrak{osp}(6|2)\) 的字母 \(\epsilon_1\,\epsilon_2\,\delta_1\,\epsilon_3\) 在 \(\epsilon_2-\delta_1\) 处反射，得到只有**两个**奇单根的 \(\epsilon_1\,\delta_1\,\epsilon_2\,\epsilon_3\)；对 \(\beta=\epsilon_1+\delta_1\) 与 \(Z^\pm\) 上一般的点，这个反射对 \(\Lambda\)、\(\kappa\) 都 typical，所以那个 Borel 上的失败也有纸面证明，不只是计算。

## osp 的计算：有几个奇单根的 Borel

下面全是**算出来的**，不是证明。方法：\(\lambda\) 取符号参数，在超平面 \(H_\beta\) 上对方程组做消元，只用不会为零的主元；没有这样的主元时，按某个元素的一次因子把 \(H_\beta\) 分成几种情形。这些情形划分 \(H_\beta\)，每种情形上秩不变，所以结果是**每个** \(\lambda\) 的 \(\dim V_\beta(\lambda)\)，只对算过的代数成立。

**\(\mathfrak{osp}\).** 13 个代数 \(\mathfrak{osp}(3|2)\)、\(\mathfrak{osp}(4|2)\)、\(\mathfrak{osp}(5|2)\)、\(\mathfrak{osp}(6|2)\)、\(\mathfrak{osp}(7|2)\)、\(\mathfrak{osp}(2|4)\)、\(\mathfrak{osp}(3|4)\)、\(\mathfrak{osp}(4|4)\)、\(\mathfrak{osp}(5|4)\)、\(\mathfrak{osp}(6|4)\)、\(\mathfrak{osp}(2|6)\)、\(\mathfrak{osp}(3|6)\)、\(\mathfrak{osp}(2|8)\)，偶部分取定时的全部 Borel（\(\delta\) 与 \(\epsilon\) 的每一种穿插排法；D 型还有把最后一个 \(\epsilon\) 换号得到的）与全部奇正根，共 583 对 \((\mathfrak b,\beta)\)：

- 542 对：二分对每个 \(\lambda\) 成立；
- 41 对：不成立，都是 \(\beta=\delta_s+\epsilon_t\)；
- 没有未判定的。较早的一轮计算没有先限制到超平面上，算了字母全为正的 443 对，有 4 对没有算完；现在其中 1 对成立、3 对不成立。

\(\mathfrak{osp}(2|2n)\)（\(n=2,3,4\)）与 \(\mathfrak{osp}(2m+1|2)\)（\(m\le3\)）里没有不成立的。最小的不成立的情形（字母从大到小排）：

| 代数 | 字母 | 奇单根个数 | \(\beta\) | \(\dim\ge2\) 的 \(\lambda\) |
| --- | --- | --- | --- | --- |
| \(\mathfrak{osp}(4|2)\) | \(\epsilon_1\,\delta_1\,\epsilon_2\) | 3 | \(\delta_1+\epsilon_1\) | 两个点（这就是 \(D(2,1;1)\)） |
| \(\mathfrak{osp}(3|4)\) | \(\delta_2\,\epsilon_1\,\delta_1\) | 3 | \(\delta_2+\epsilon_1\) | 两个点 |
| \(\mathfrak{osp}(6|2)\) | \(\epsilon_1\,\delta_1\,\epsilon_2\,\epsilon_3\) | **2** | \(\delta_1+\epsilon_1\) | 四条直线 |
| \(\mathfrak{osp}(6|2)\) | \(\epsilon_1\,\epsilon_2\,\delta_1\,\epsilon_3\) | 3 | \(\delta_1+\epsilon_1\)，\(\delta_1+\epsilon_2\) | 各两条直线 |
| \(\mathfrak{osp}(4|4)\) | \(\delta_2\,\epsilon_1\,\delta_1\,\epsilon_2\) | 4 | \(\delta_1+\epsilon_1\)；\(\delta_2+\epsilon_1\) | 两条直线；两个点（\(\Lambda=0\) 与 \(\kappa=0\)，维数 3） |
| \(\mathfrak{osp}(4|4)\) | \(\epsilon_1\,\delta_2\,\delta_1\,\epsilon_2\) | 3 | \(\delta_1+\epsilon_1\)，\(\delta_2+\epsilon_1\) | 各两条直线 |
| \(\mathfrak{osp}(4|4)\) | \(\epsilon_1\,\delta_2\,\epsilon_2\,\delta_1\) | 3 | \(\delta_2+\epsilon_1\) | 两条直线 |

字母全为正的 Borel 里，其余不成立的在 \(\mathfrak{osp}(5|4)\)（5 对）、\(\mathfrak{osp}(3|6)\)（3 对）与 \(\mathfrak{osp}(6|4)\)（19 对）；换号的 Borel 在 \(\mathfrak{osp}(4|4)\) 与 \(\mathfrak{osp}(6|4)\) 里另有 1 对与 3 对。

**失败集合的形状**（[[failure-set]]）. 41 对的失败集合共有 116 个分量（100 个是 \(\{\dim\ge2\}\) 的，16 个是 \(\{\dim\ge3\}\) 的），全是仿射子空间，每个形如 \(\{\Lambda\perp x_1,\dots,x_r\}\) 或 \(\{\kappa\perp x_1,\dots,x_r\}\)，\(x_1,\dots,x_r\) 是 3 个或 4 个字母，并且成对出现，由 \(\Lambda\mapsto\beta-\Lambda\) 互换。（这个对称是 Verma 模之间同态的一个对偶会给出的；超的情形下我们没有证明这个对偶，也没有用它。）分量的一般点上，维数在 86 个上是 2，在 14 个上是 3（同一个 Borel 里有三条支路）；另有两个点上是 5：\(\mathfrak{osp}(6|4)\)，字母 \(\epsilon_1\,\delta_2\,\epsilon_2\,\delta_1\,\epsilon_3\)，\(\beta=\delta_2+\epsilon_1\)，\(\Lambda=0\) 与 \(\kappa=0\)。

**和两条支路的关系.**

- 上面的判据恰好在 22 个两支路集合上适用，正是 \(\mathfrak{osp}(2m|2n)\) 那一族在 \(\mathfrak{osp}(4|2)\)、\(\mathfrak{osp}(4|4)\)、\(\mathfrak{osp}(6|2)\)、\(\mathfrak{osp}(6|4)\) 里的全部实例，那里维数都是 2。维数为 2 的两支路集合共 70 个，其余 48 个不满足判据的条件（\(\beta-\alpha\) 是 \(2\delta_j\)，或不是根，或 \(\alpha\) 在 \(\beta\) 里系数为 2），那里的失败只有计算。
- “每个失败都由同一个 Borel 里的两条支路给出”不成立：100 个 \(\{\dim\ge2\}\) 的分量里 82 个是这样，18 个不是（\(\mathfrak{osp}(3|6)\) 的两个 Borel，与 \(\mathfrak{osp}(6|4)\) 的一类七个 Borel）。那里两条支路属于同一类里的两个不同的 Borel：两个互不正交的根各在一个 Borel 里是单根，但从不同时是单根。
- 按类来说，数据支持下面的猜想（**猜想 Q′**，只有计算）：设所有奇单根都迷向。对 \(\lambda\in H_\beta\)，取从 \(\mathfrak b\) 经对 \(\Lambda\)、\(\kappa\) 都 typical 的奇反射能到的全部 Borel（\(\mathfrak b\) 的类），把它们的支路向量用奇反射的同构送回 \(M_{\mathfrak b}(\lambda)\)；它们张成 \(V_\beta(\lambda)\)。这在 \(\mathfrak{osp}\) 的 116 个分量、\(F(4)\) 的 20 条直线与 \(D(2,1;\alpha)\) 上成立；一般情形没有证明。
- 一个代数引理（纸面证明，[[two-branches]] 里关于相邻 Borel 的引理）：\(U(\mathfrak n^-)f_\alpha f_\eta\cap U(\mathfrak n^-)f_{\alpha'}=0\)。它说明不了 \(\mathfrak{osp}(3|6)\) 那两个 Borel 上相邻 Borel 的支路与本 Borel 的支路线性无关（相邻 Borel 的支路子模更大）；那里的线性无关与支路向量的存在都只有计算。

## G(3) 与 F(4) 的其余 Borel

同样的方法，**算出来的**。偶部分取定时，\(G(3)\) 有 4 个 Borel（标准的一个只有一个奇单根，其余三个有两个），\(F(4)\) 有 6 个（(i)、(ii) 与第三个只有一个奇单根；两个有两个；一个有三个）。

| 代数 | Borel | 对 (Borel, 奇正根) | 成立 | 不成立 |
| --- | --- | --- | --- | --- |
| \(G(3)\) | 4 | 28 | 27 | 1 |
| \(F(4)\) | 6 | 48 | 42 | 6 |

- 只有一个奇单根的 Borel 上全部成立；不成立的都在有多个奇单根的 Borel 上。
- \(G(3)\) 唯一不成立的：单根 \(\epsilon_1-\epsilon_2\)、\(\epsilon_2-\delta\)、\(\delta\) 的 Borel（\(\delta\) 是非迷向的奇单根），\(\beta=-\epsilon_3+\delta\)，恰在两个孤立的权上二维，它们由 \(\Lambda\mapsto\beta-\Lambda\) 互换。那里 \(2(\Lambda,\delta)=(\delta,\delta)\)，奇异向量都落在 \(U(\mathfrak n^-)f_\delta v\) 里：失败来自非迷向的单根 \(\delta\)，不是两条迷向的支路。非迷向的奇根 \(\delta\) 本身在四个 Borel 上都成立。
- \(F(4)\) 的 6 对：失败集合是直线之并（共 20 条，上面维数为 2），都是 \(\Lambda\) 型或 \(\kappa\) 型，都由两条迷向的支路给出（16 条在同一个 Borel 里，4 条要按类）。

所以对 \(D(2,1;\alpha)\)（认证）、\(G(3)\) 与 \(F(4)\)（计算），偶部分取定时的每个 Borel、每个奇正根、每个权，二分是否成立都已判定。

**题外：偶根也会失败.** 这个项目只管奇根。顺带算到：有几个奇单根的 Borel 上，偶正根 \(\gamma\) 在超平面 \(2(\Lambda,\gamma)=(\gamma,\gamma)\) 上的奇异向量也可以多于一维。\(G(3)\)：28 对 (Borel, 偶正根) 里 17 对成立，7 对在孤立的点上二维（只在两个 Borel 上），\(\gamma=2\delta\) 的 4 对在整个超平面上为零（\(2\delta\) 是奇根 \(\delta\) 的两倍）；\(D(2,1;\alpha)\)（\(\alpha=2,\tfrac57\)）：24 对全部成立；\(F(4)\) 有三个奇单根的 Borel：10 个偶正根里 7 个成立、3 个不成立。这些只记录，没有研究。

## F(4) 的第三个 Borel

单根 \(\tfrac12(-\varepsilon_1+\varepsilon_2+\varepsilon_3-\delta),\ \delta,\ \varepsilon_1-\varepsilon_2,\ \varepsilon_2-\varepsilon_3\)，只有一个奇单根，但分次深度是 4，不满足上一章定理的条件。

- **六个次数为 1 的奇正根**（\(\tfrac12(\pm\varepsilon_1\pm\varepsilon_2\pm\varepsilon_3\pm\delta)\) 中三个 \(\varepsilon\) 的符号恰有一个负号的）：纸面证明。论文对次数为 1 的根的论证只用到“\(\beta\) 里奇单根出现一次”，不需要深度不超过 2；这里 \([\mathfrak g_0,\mathfrak g_0]=\mathfrak{sl}(2)\oplus\mathfrak{sl}(3)\)，\(\mathfrak g_{-1}\cong\mathbb C^2\boxtimes\mathbb C^3\)，所需的条件都成立。二分对每个 \(\lambda\) 成立。
- **两个次数为 3 的奇正根** \(\tfrac12(\varepsilon_1+\varepsilon_2+\varepsilon_3\pm\delta)\)：它们对偶部分相同的 (ii) 也是正根，所以由奇反射：对每个 \(\lambda\)，\(V_\beta(\lambda)\ne0\) 当且仅当 \(\lambda\in H_\beta\)，一般的 \(\lambda\in H_\beta\) 上维数为 1（纸面证明）；超平面上每一点维数都是 1 是**算出来的**（子式生成单位理想，Gröbner 基；2026-12-07 用上面的分层方法重算，结论相同）。现有的办法（奇反射、两条支路）给不出每一点的证明。


## sl(n|n) 与 psl(n|n)

设 \(n\ge2\)，\(\mathfrak g=\mathfrak{gl}(n|n)\) 取任意 Borel，\(\mathfrak g'=\mathfrak{sl}(n|n)\)，\(\mathfrak h'=\mathfrak h\cap\mathfrak g'\)。超迹作为 \(\mathfrak h\) 上的线性型记作 \(\tau\)：它在 \(\mathfrak h'\) 上为零，在根格里，并且与每个根正交。

- **按根格分次的陈述**（纸面证明）. \(M(\lambda)\) 限制到 \(\mathfrak{sl}(n|n)\) 就是它的 Verma 模 \(M'(\lambda')\)。按 \(\mathfrak{gl}(n|n)\) 的根格给 \(M'(\lambda')\) 分次，二分对每个 Borel 成立：次数 \(-\beta\) 的奇异向量在 \((\lambda'+\rho,\beta)=(\beta,\beta)/2\) 时构成一条直线，否则为零。\(\mathfrak{psl}(n|n)\)（在单位阵上为零的权）也一样。
- **按权的陈述**（归约是纸面证明）. \(M'(\lambda')\) 里权为 \((\lambda-\beta)|_{\mathfrak h'}\) 的部分是 \(\bigoplus_kM(\lambda)_{\lambda-\beta-k\tau}\)，所以按权的二分成立，当且仅当对所有 \(k\ne0\) 与所有 \(\lambda\)，\(V_{\beta+k\tau}(\lambda)=0\)。标准 Borel 下只有 \(0\le k\le n-1\)。Casimir 元本身排除不了这些权：它给出的条件是 \((\lambda+\rho,\beta)+k\lambda(I)=0\)。

**例外的权在哪里**（纸面证明，标准 Borel）. 设 \(\beta=\delta_a-\epsilon_b\)，\(k\ge1\)，记 \(a_i=(\Lambda,\delta_i)\)、\(c_j=(\Lambda,\epsilon_j)\)，\(A=\{a_i\}\)、\(C=\{c_j\}\) 是各有 \(n\) 个元素的多重集。若 \(V_{\beta+k\tau}(\lambda)\ne0\)，则下面三种情形之一成立：

1. \(a_a=c_b\)，并且 \(A=C\)（\(\Lambda\) 的 atypical 度是 \(n\)）；
2. \(k=1\)，\(a_a\ne c_b\)，\(A\sqcup\{a_a-1\}=C\sqcup\{c_b-1\}\)：\(A\) 与 \(C\) 有 \(n-1\) 个公共元素，剩下的是 \(c_b-1\in A\) 与 \(a_a-1\in C\)；
3. \(k\ge2\)，\(c_b-a_a=mk\)，\(m\) 是非零整数，\(|m|\le n-1\)：\(m>0\) 时 \(a_a,a_a+k,\dots,a_a+(m-1)k\in A\)，\(a_a-1,a_a-1+k,\dots,a_a-1+(m-1)k\in C\)；\(m<0\) 时 \(a_a-1-jk\in A\)、\(a_a-jk\in C\)（\(1\le j\le|m|\)）；\(A\) 与 \(C\) 其余的元素相同。

证明：\(\lambda\) 与 \(\lambda-\beta-k\tau\) 的中心特征标必须相同，而 \(U(\mathfrak{gl}(n|n))\) 的中心由超对称多项式给出，所以形式和 \(D=\sum_i[a_i]-\sum_j[c_j]\) 在两个权上相同。这是一个差分方程 \(D(x)-D(x+k)=E(x)\)，\(E\) 只有四项；解它就得到这三种情形。所以在有限个仿射子空间（余维至少 \(n-1\)，\(\Lambda\) 在其上 atypical）的并之外，\(\mathfrak{sl}(n|n)\)、\(\mathfrak{psl}(n|n)\) 按权的陈述成立。

- **算出来的**：\(\mathfrak{gl}(2|2)\)、\(\mathfrak{gl}(3|3)\)、\(\mathfrak{gl}(4|4)\) 的标准 Borel，每个奇正根 \(\beta\) 与 \(1\le k\le n-1\)，权空间 \(\lambda-\beta-k\tau\) 上的方程对每个 \(\lambda\) 只有零解（\(n=4\)：48 个方程组，未知数最多 48964 个，只用非零常数作主元就消完了，所以上面的三类集合不需要另算）。所以 \(n=2,3,4\) 时，\(\mathfrak{sl}(n|n)\)、\(\mathfrak{psl}(n|n)\) 的标准 Borel 下按权的二分成立。\(n\ge5\) 在那三类集合上没有解决。
- **其他的 Borel**（纸面证明，平凡）. 上面都是标准 Borel，那里 \(\tau\) 是正根之和。别的 Borel 上，两个正奇根可以相差 \(\tau\)；两个根之差最多有四个非零坐标，所以这只在 \(n=2\) 发生。\(\mathfrak{gl}(2|2)\) 里基的奇偶依次为偶奇奇偶时，单根 \(\varepsilon_1-\varepsilon_2\) 与 \(\varepsilon_3-\varepsilon_4\) 相差 \(\tau\)；依次为偶奇偶奇时，\(\varepsilon_1-\varepsilon_4\) 与 \(\varepsilon_2-\varepsilon_3\) 相差 \(\tau\)；奇偶对调的两种同样。对这样一对 \(\beta_1-\beta_2=\tau\)，\(M'\) 里限制到 \(\mathfrak h'\) 后同权的奇异向量包含 \(V_{\beta_1}(\lambda)\oplus V_{\beta_2}(\lambda)\)，在 \(H_{\beta_1}\cap H_{\beta_2}\) 上至少二维（是否恰好二维没有证明：在有的排法下 \(\beta_1+\tau\) 也是正根之和）：对 \(\mathfrak{sl}(2|2)\) 是余维 2 的集合，对 \(\mathfrak{psl}(2|2)\) 是整个超平面。所以 \(\mathfrak{sl}(2|2)\)、\(\mathfrak{psl}(2|2)\) 既非标准也非反标准的四个 Borel 上，按权的陈述**不成立**（两个同权的根向量）；另外两个上成立（计算）。其中 \(\mathfrak{psl}(2|2)\) 的一种情形文献里已有（见“出处”）。\(n\ge3\) 的非标准 Borel 上，\(\beta+k\tau\)（\(k\ne0\)）从不是根，除了奇反射的转移之外没有结果。
- \(\mathfrak{sl}(1|1)\) 按权的陈述平凡地不成立：\(\beta=\tau\) 限制到 \(\mathfrak h'\) 上是零。

## 最终的覆盖表

“认证”= Lean 证明经 comparator 接受；“纸面”= 完整的文字证明，没有写成 Lean，没有经人审查；“计算”= 精确计算，只对算过的情形成立。逐格的细节见[上一章](#/classification)。

| 情形 | \(V_\beta(\lambda)\ne0\Leftrightarrow\lambda\in H_\beta\) | \(H_\beta\) 上处处恰好一维 | 显式向量 |
| --- | --- | --- | --- |
| \(\mathfrak{gl}(m|n)\)，标准与两块对调的 Borel | 认证 | 认证 | 认证 |
| \(\mathfrak{gl}(m|n)\)，其余每个 Borel | 纸面 | 纸面 | 纸面（\(w_{ij}\)） |
| \(\mathfrak{sl}(m|n)\)，\(m\ne n\)，标准与两块对调的 Borel | 认证 | 认证 | 认证 |
| \(\mathfrak{sl}(m|n)\)，\(m\ne n\)，其余每个 Borel | 纸面 | 纸面 | 纸面 |
| \(\mathfrak{sl}(n|n)\)、\(\mathfrak{psl}(n|n)\)，按根格分次 | 纸面 | 纸面 | 纸面 |
| \(\mathfrak{sl}(n|n)\)、\(\mathfrak{psl}(n|n)\)，按权，标准 Borel | 计算（\(n=2,3,4\)） | 计算（\(n=2,3,4\)）；例外只在三类显式的集合上：纸面；\(n\ge5\) 没有解决 | — |
| \(\mathfrak{sl}(2|2)\)、\(\mathfrak{psl}(2|2)\)，按权，另外四个 Borel | — | **不成立**（纸面，平凡） | — |
| \(\mathfrak{osp}\)，“\(\delta\) 在前”与“\(\epsilon\) 在前” | 认证 | 认证 | 认证 |
| \(\mathfrak{osp}\)，其余的 Borel，支撑是 A 型的根 \(z-z'\) | 纸面 | 纸面 | 纸面 |
| \(\mathfrak{osp}\)，其余的 Borel，其余的奇根 | 纸面 | 一般的 \(\lambda\)：纸面；每个 \(\lambda\)：**一般不成立**：字母以 \(\delta\,\epsilon\) 结尾的一族（纸面）；到 \(\mathfrak{osp}(6|4)\) 的 583 对里 41 对不成立，都是 \(\delta_s+\epsilon_t\)，其余成立（计算） | — |
| \(D(2,1;\alpha)\)，只有一个奇单根的三个 Borel | 认证 | 认证 | 认证 |
| \(D(2,1;\alpha)\)，第四个 Borel，三个奇单根 | 纸面 | 纸面 | 纸面（\(f_\alpha v\)） |
| \(D(2,1;\alpha)\)，第四个 Borel，\(\beta=\varepsilon_1+\varepsilon_2+\varepsilon_3\) | 认证 | **不成立**：\(\lambda=0\)、\(\beta\) 处恰好二维，超平面上其余各点一维（认证） | — |
| \(G(3)\) 的标准 Borel；\(F(4)\) 的 (i)、(ii) | 认证 | 认证 | 认证 |
| \(F(4)\) 第三个 Borel，六个次数为 1 的根 | 纸面 | 纸面 | — |
| \(F(4)\) 第三个 Borel，两个次数为 3 的根 | 纸面 | 计算（一般的 \(\lambda\)：纸面） | — |
| \(G(3)\)、\(F(4)\) 其余的 Borel | 超平面之外为零；奇反射适用处存在（纸面）；每个 \(\lambda\)：计算 | 每个 \(\lambda\) 都已判定（计算）：\(G(3)\) 的 28 对里 1 对、\(F(4)\) 的 48 对里 6 对不成立，其余成立；支撑是 A 型的根：纸面 | — |

**Kac 模**（不在这张表的问题里）. \(\mathfrak{gl}(m|n)\) 与 \(\mathfrak{osp}(2|2n)\) 取标准 Borel，\(\lambda\in P^+\)：Kac 模 \(K(\lambda)\) 里权 \(\lambda-\beta\) 的奇异向量，在 \((\lambda+\rho,\beta)=0\) 且 \(\lambda-\beta\in P^+\) 时恰好一维，否则为零（纸面证明，经典的论证，不是新结果；有计算核对）。见 [[theorem-5]] 与 [[kac-dominance]]。

## 现在的问题

上一章的猜想（每个 basic 型、每个 Borel、每个奇正根，二分成立）现在的答案：对 \(\mathfrak{gl}(m|n)\)、\(\mathfrak{sl}(m|n)\)（\(m\ne n\)）的每个 Borel 成立；对支撑是 A 型的根成立；奇反射能传过去的地方，“不为零当且仅当在超平面上”对每个 \(\lambda\) 成立，“恰好一维”对一般的 \(\lambda\) 成立；而对有几个奇单根的 Borel，“恰好一维”一般不成立。\(D(2,1;\alpha)\) 对每个 \(\lambda\) 的答案已认证；\(\mathfrak{osp}(2m|2n)\) 有一族无穷多的失败（纸面证明），机制是两条支路（纸面证明）；\(\mathfrak{osp}\) 到 \(\mathfrak{osp}(6|4)\)、\(G(3)\)、\(F(4)\) 的每个 Borel，每个权都已判定（计算）。

剩下的问题：

- 猜想 Q′ 的证明；失败集合的一般刻画：哪些 \(\{\Lambda\perp\dots\}\) 会出现，维数 3 与 5 的规律。
- 支路向量的存在：\(\beta-\alpha\) 是偶根的倍数、或 \(\alpha\) 在 \(\beta\) 里系数为 2 的情形（70 个二维的两支路集合里的 48 个）。
- \(F(4)\) 第三个 Borel 的两个次数为 3 的根，以及 \(G(3)\)、\(F(4)\) 其余 Borel 的结论：证明。
- \(\mathfrak{sl}(n|n)\)、\(\mathfrak{psl}(n|n)\) 按权的陈述：\(n\ge5\) 的标准 Borel，在三类集合上；\(n\ge3\) 的其他 Borel。
- Theorem 5 里 \(S_{-\beta}v\) 在 \(K(\lambda)\) 中不为零：没有写成 Lean。偶根的失败：没有研究。
- 纸面证明没有经人审查；文献检索是有限的。

没有处理的仍是：LLW 的 Corollary 3 的唯一性（照原文不成立，见[勘误](#/errata)）；strange 型与 Cartan 型；Kac 模一节没有写成 Lean。

这项工作于 2026-12-06 收束；2026-12-07 为当时列出的开放问题重开了一轮（本章的 \(D(2,1;\alpha)\) 完整答案、两条支路、\(\mathfrak{osp}(2m|2n)\) 的一族、有几个奇单根的 Borel 的计算、\(\mathfrak{sl}(n|n)\) 的例外集合，以及 Kac 模的维数命题），之后再次收束，上面的问题不再推进。

## 出处

- LLW 2019：Theorem 1、Conjecture 8、Corollary 3。
- 任意 Borel 下 \(\mathfrak{gl}(m|n)\) 的 Šapovalov 元的显式表达式：Musson 2022 的 Theorem 3.7（arXiv:2203.02813）；\(\mathfrak{gl}(m)\) 的偶根与标准 Borel 的同形表达式：Musson 2022 的 Theorem 2.3、2.6。那里没有维数、唯一性与超平面之外为零的结论。
- 每个 Borel 的单根都满足 \((\rho,\alpha)=(\alpha,\alpha)/2\)：Cheng–Wang 的书（Prop. 1.33）；Musson 的书（Cor. 8.5.4）。
- \(D(2|1;\zeta)\) 的标准 Borel：Cheng–Wang 2017 的 Lemma 2.3 给出四个奇正根的奇异向量，唯一性在其后的注记里叙述，没有给证明（据 arXiv HTML 版本阅读）；与上面的反例不矛盾，那里是另一个 Borel。
- 两条支路：第 1 条里 \(f_\alpha v\) 生成的子模与第 2 条“两条支路不相交”是 Hirota 2025 的 Proposition 3.24 与 Lemma 5.14（arXiv:2502.14274）；本章用的是 \(U(\mathfrak n^-)f_\alpha\cap U(\mathfrak n^-)f_{\alpha'}\) 这个代数的形式，所以重新证明了一遍。那篇文章没有写出同一个 Borel 的两个 Verma 模之间 \(\mathrm{Hom}\) 至少二维的情形。
- Verma 模之间 \(\mathrm{Hom}\) 的维数是否一般不超过 1，文献里写明是不知道的：Musson 2017（arXiv:1710.10528）§2。
- 文献里查到的二维的 \(\mathrm{Hom}\)：\(\mathfrak{psl}(2|2)\) 的一个 Borel，原因是根空间二维（两个同权的根向量）：Musson 2026 §4.9 末（arXiv:2607.29155）；它是上面 \(\mathfrak{sl}(2|2)\)、\(\mathfrak{psl}(2|2)\) 另外四个 Borel 中的一种情形。根空间都是一维的代数（\(D(2,1;\alpha)\)、\(\mathfrak{osp}\)、\(G(3)\)、\(F(4)\)）里本章这样的例子，在我们查过的文献中没有见到；检索是有限的。
- 中心特征标与超对称多项式：标准结果。
- 本章的证明：LeanProver 的证明稿（本仓库的论文，没有经人审查）；计算的脚本在仓库的 `computations/borels/` 与 `computations/open/`，规模与结果见[计算核对](#/computations)。
