上一章的定理只管“恰有一个奇单根、分次深度不超过 2”的 Borel。这一章讲其余的 Borel：\(\mathfrak{gl}(m|n)\) 的**每个** Borel 子代数都有同样的二分，并且有一个显式的奇异向量；这个结果可以归到其他型里支撑是 A 型的根上；奇反射能把一部分结论传给别的 Borel；但对有几个奇单根的 Borel，二分一般**不成立**，最小的例子在 \(D(2,1;\alpha)\) 里。最后是 \(F(4)\) 的第三个 Borel 与 \(\mathfrak{sl}(n|n)\)、\(\mathfrak{psl}(n|n)\)，以及最终的覆盖表。

这一章的结论大多是**纸面证明**（LeanProver 的证明稿，经另一个模型实例审稿，没有经过人审查，没有形式化）或**算出来的**（精确计算，只对算过的情形成立），每一条都标明。已在 Lean 里认证的是：\(\mathfrak{gl}(m|n)\) 与 \(\mathfrak{sl}(m|n)\)（\(m\ne n\)）各自的两个 Borel（标准的与两块对调的，[上一章](#/classification)），以及下面反例的下界：\(D(2,1;\alpha)\) 单根全是奇根的那个 Borel 上，\(\lambda=0\) 处奇异向量至少二维（[登记表](#/lean/item/d21-mixed)）。记号与问题同上一章：\(V_\beta(\lambda)\) 是 \(M(\lambda)\) 里权为 \(\lambda-\beta\)、被 \(\mathfrak n^+\) 零化的向量，超平面 \(H_\beta=\{\lambda:2(\lambda+\rho,\beta)=(\beta,\beta)\}\)，“二分成立”指对每个 \(\lambda\)：\(\lambda\notin H_\beta\) 时 \(V_\beta(\lambda)=0\)，\(\lambda\in H_\beta\) 时 \(\dim V_\beta(\lambda)=1\)。超平面之外为零的那一半对每个 basic 型、每个 Borel、每个正根都成立（Casimir 元的论证，与分次无关）。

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

**命题**（至少二维：**认证**；恰好二维：纸面证明；另有两套程序的计算核对）. 设 \(\mathfrak g=D(2,1;\alpha)\)，\(\alpha\ne0,-1\)，\(\mathfrak b\) 是单根

\[
\alpha_1=-\varepsilon_1+\varepsilon_2+\varepsilon_3,\quad \alpha_2=\varepsilon_1-\varepsilon_2+\varepsilon_3,\quad \alpha_3=\varepsilon_1+\varepsilon_2-\varepsilon_3
\]

全是奇根的那个 Borel，\(\beta=\alpha_1+\alpha_2+\alpha_3=\varepsilon_1+\varepsilon_2+\varepsilon_3\)（迷向的奇正根），\(\lambda=0\)。则 \(0\in H_\beta\)，而 \(\dim V_\beta(0)=2\)：\(\mathrm{Hom}_{\mathfrak g}(M(-\beta),M(0))\) 是二维的。

记 \(c_k=(\alpha_i,\alpha_j)\)（\(\{i,j,k\}=\{1,2,3\}\)），则 \(c_1+c_2+c_3=0\)，每个 \(c_k\ne0\)。三个单根都迷向，所以 \(\rho=0\)，\(H_\beta=\{(\lambda,\beta)=0\}\) 含 \(0\)。在 \(M(0)\) 里令

\[
w_3=(c_2f_1f_2-c_1f_2f_1)f_3v,
\]

\(w_1\)、\(w_2\) 由轮换得到。\(e_3\) 与 \(f_1,f_2\) 反交换，\(e_3f_3v=0\)，所以 \(e_3w_3=0\)；用 \(c_1+c_2+c_3=0\) 直接算出 \(e_1w_3=0\)、\(e_2w_3=0\)。于是 \(w_1,w_2,w_3\in V_\beta(0)\)。在 PBW 基里，\(w_1\) 在 \(g_1f_1v\)（\(g_1=[f_2,f_3]\)）上的系数是 \(-c_2\ne0\)，而 \(w_3\) 在那里的系数是零，所以 \(w_1,w_3\) 线性无关。另一方面，\(e_1,e_2,e_3\) 的方程在六个乘积 \(f_{\pi(1)}f_{\pi(2)}f_{\pi(3)}v\) 上的秩是 3，六个乘积之间有一个线性关系，所以维数恰好是 \(6-3-1=2\)。

**Lean 里认证的**（[登记表](#/lean/item/d21-mixed)）：对 \(\alpha\ne0,-1\)，\(\lambda=0\) 在超平面上；\(M(0)\) 里有两个线性无关的权为 \(-\beta\) 的奇异向量；有两个线性无关的同态 \(M(-\beta)\to M(0)\)。所以“至少二维”已认证；“恰好二维”是上面的纸面证明，“只在 \(\lambda\in\{0,\beta\}\) 处多于一维”是下面的计算。Lean 证明里线性无关用奇反射：把 \(M(0)\) 映到已有的 Fock 模型里，一个向量的像为零，另一个不为零。

**原因.** \(\lambda=0\) 时每个 \(f_iv\) 都是奇异向量，而 \(M(-\alpha_i)\) 里有对应偶根 \(\alpha_j+\alpha_k\) 的奇异向量；这给出三个同态 \(M(-\beta)\to M(0)\)，它们之间只有一个线性关系。在 A 型里，这种排布中三个奇单根有两个互相正交，对应的 \(f\) 反交换，这几个合成重合（上面的定理）；这里三个单根两两不正交。

**算出来的**（精确运算，\(\lambda\) 取符号参数）：\(D(2,1;\alpha)\) 取 \(\alpha=2,3,\tfrac12,\tfrac57,1,-\tfrac32,-4\)，括号照 Lean 的可信定义转写；对 \(\beta=\varepsilon_1+\varepsilon_2+\varepsilon_3\)，\(\dim V_\beta(\lambda)\ge2\) 的 \(\lambda\) 恰好是两个点 \(\lambda=0\) 与 \(\lambda=\beta\)，在那里维数是 2；三个奇单根各自的二分成立。

**对 Conjecture 8 的读法.** 论文对“相对于一个三角分解”的 Verma 模提出 [[conjecture-8]]。按任意 Borel 来读，它的结论在这个例子里不成立。对标准 Borel（上一章）与 \(\mathfrak{gl}(m|n)\) 的每个 Borel（本章的定理），它成立。

## osp 的计算

下面全是**算出来的**（精确运算，\(\lambda\) 取符号参数，消元与 Gröbner 基），不是证明。算了 \(\mathfrak{osp}(3|2)\)、\(\mathfrak{osp}(4|2)\)、\(\mathfrak{osp}(5|2)\)、\(\mathfrak{osp}(6|2)\)、\(\mathfrak{osp}(7|2)\)、\(\mathfrak{osp}(2|4)\)、\(\mathfrak{osp}(3|4)\)、\(\mathfrak{osp}(4|4)\)、\(\mathfrak{osp}(5|4)\)、\(\mathfrak{osp}(6|4)\)、\(\mathfrak{osp}(2|6)\)、\(\mathfrak{osp}(3|6)\)、\(\mathfrak{osp}(2|8)\) 的全部 Borel（\(\delta\) 与 \(\epsilon\) 的每一种穿插排法）与全部奇正根，共 443 对 \((\mathfrak b,\beta)\)：

- 405 对：二分对每个 \(\lambda\) 成立；
- 34 对：不成立，都是 \(\beta=\delta_s+\epsilon_t\)；不成立的点是 \(H_\beta\) 里余维至少 2 的真闭子集，与上一节的命题一致；
- 4 对：没有算完（Gröbner 那一步的子式太多），都是 \(\mathfrak{osp}(6|4)\) 或 \(\mathfrak{osp}(3|6)\) 的 \(\delta_s+\epsilon_t\)。

\(\mathfrak{osp}(2|2n)\)（\(n=2,3,4\)）与 \(\mathfrak{osp}(2m+1|2)\)（\(m\le3\)）里没有不成立的。最小的不成立的情形（字母从大到小排）：

| 代数 | 字母 | 奇单根个数 | \(\beta\) | \(\dim\ge2\) 的 \(\lambda\) |
| --- | --- | --- | --- | --- |
| \(\mathfrak{osp}(4|2)\) | \(\epsilon_1\,\delta_1\,\epsilon_2\) | 3 | \(\delta_1+\epsilon_1\) | 两个点（这就是 \(D(2,1;1)\)） |
| \(\mathfrak{osp}(3|4)\) | \(\delta_2\,\epsilon_1\,\delta_1\) | 3 | \(\delta_2+\epsilon_1\) | 两个点 |
| \(\mathfrak{osp}(6|2)\) | \(\epsilon_1\,\delta_1\,\epsilon_2\,\epsilon_3\) | **2** | \(\delta_1+\epsilon_1\) | 四条直线 |
| \(\mathfrak{osp}(6|2)\) | \(\epsilon_1\,\epsilon_2\,\delta_1\,\epsilon_3\) | 3 | \(\delta_1+\epsilon_1\)，\(\delta_1+\epsilon_2\) | 各两条直线 |
| \(\mathfrak{osp}(4|4)\) | \(\delta_2\,\epsilon_1\,\delta_1\,\epsilon_2\) | 4 | \(\delta_1+\epsilon_1\)；\(\delta_2+\epsilon_1\)（在 \(\lambda=0\) 处维数是 3） | 两条直线；见计算记录 |
| \(\mathfrak{osp}(4|4)\) | \(\epsilon_1\,\delta_2\,\delta_1\,\epsilon_2\) | 3 | \(\delta_1+\epsilon_1\)，\(\delta_2+\epsilon_1\) | 各两条直线 |
| \(\mathfrak{osp}(4|4)\) | \(\epsilon_1\,\delta_2\,\epsilon_2\,\delta_1\) | 3 | \(\delta_2+\epsilon_1\) | 两条直线 |

其余不成立的在 \(\mathfrak{osp}(5|4)\)（5 对）、\(\mathfrak{osp}(3|6)\)（3 对）与 \(\mathfrak{osp}(6|4)\)（16 对）。所以已经有只有两个奇单根的 Borel 不成立（\(\mathfrak{osp}(6|2)\)，算出来的）。

## F(4) 的第三个 Borel

单根 \(\tfrac12(-\varepsilon_1+\varepsilon_2+\varepsilon_3-\delta),\ \delta,\ \varepsilon_1-\varepsilon_2,\ \varepsilon_2-\varepsilon_3\)，只有一个奇单根，但分次深度是 4，不满足上一章定理的条件。

- **六个次数为 1 的奇正根**（\(\tfrac12(\pm\varepsilon_1\pm\varepsilon_2\pm\varepsilon_3\pm\delta)\) 中三个 \(\varepsilon\) 的符号恰有一个负号的）：纸面证明。论文对次数为 1 的根的论证只用到“\(\beta\) 里奇单根出现一次”，不需要深度不超过 2；这里 \([\mathfrak g_0,\mathfrak g_0]=\mathfrak{sl}(2)\oplus\mathfrak{sl}(3)\)，\(\mathfrak g_{-1}\cong\mathbb C^2\boxtimes\mathbb C^3\)，所需的条件都成立。二分对每个 \(\lambda\) 成立。
- **两个次数为 3 的奇正根** \(\tfrac12(\varepsilon_1+\varepsilon_2+\varepsilon_3\pm\delta)\)：它们对偶部分相同的 (ii) 也是正根，所以由奇反射：对每个 \(\lambda\)，\(V_\beta(\lambda)\ne0\) 当且仅当 \(\lambda\in H_\beta\)，一般的 \(\lambda\in H_\beta\) 上维数为 1（纸面证明）；超平面上每一点维数都是 1 是**算出来的**（子式生成单位理想，Gröbner 基）。

## sl(n|n) 与 psl(n|n)

设 \(n\ge2\)，\(\mathfrak g=\mathfrak{gl}(n|n)\) 取任意 Borel，\(\mathfrak g'=\mathfrak{sl}(n|n)\)，\(\mathfrak h'=\mathfrak h\cap\mathfrak g'\)。超迹作为 \(\mathfrak h\) 上的线性型记作 \(\tau\)：它在 \(\mathfrak h'\) 上为零，在根格里，并且与每个根正交。

- **按根格分次的陈述**（纸面证明）. \(M(\lambda)\) 限制到 \(\mathfrak{sl}(n|n)\) 就是它的 Verma 模 \(M'(\lambda')\)。按 \(\mathfrak{gl}(n|n)\) 的根格给 \(M'(\lambda')\) 分次，二分对每个 Borel 成立：次数 \(-\beta\) 的奇异向量在 \((\lambda'+\rho,\beta)=(\beta,\beta)/2\) 时构成一条直线，否则为零。\(\mathfrak{psl}(n|n)\)（在单位阵上为零的权）也一样。
- **按权的陈述**（归约是纸面证明）. \(M'(\lambda')\) 里权为 \((\lambda-\beta)|_{\mathfrak h'}\) 的部分是 \(\bigoplus_kM(\lambda)_{\lambda-\beta-k\tau}\)，所以按权的二分成立，当且仅当对所有 \(k\ne0\) 与所有 \(\lambda\)，\(V_{\beta+k\tau}(\lambda)=0\)。标准 Borel 下只有 \(0\le k\le n-1\)。
- **算出来的**：\(\mathfrak{gl}(2|2)\)、\(\mathfrak{gl}(3|3)\) 的标准 Borel，每个奇正根 \(\beta\) 与 \(1\le k\le n-1\)，权空间 \(\lambda-\beta-k\tau\)（维数到 185）上的方程对每个 \(\lambda\) 只有零解。所以 \(\mathfrak{sl}(2|2)\)、\(\mathfrak{sl}(3|3)\)、\(\mathfrak{psl}(2|2)\)、\(\mathfrak{psl}(3|3)\) 的标准 Borel 下按权的二分成立。一般的 \(n\) 还没有解决。Casimir 元本身排除不了这些权：它给出的条件是 \((\lambda+\rho,\beta)+k\lambda(I)=0\)。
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
| \(\mathfrak{sl}(n|n)\)、\(\mathfrak{psl}(n|n)\)，按权，\(n=2,3\)，标准 Borel | 计算 | 计算 | — |
| \(\mathfrak{osp}\)，“\(\delta\) 在前”与“\(\epsilon\) 在前” | 认证 | 认证 | 认证 |
| \(\mathfrak{osp}\)，其余的 Borel，支撑是 A 型的根 \(z-z'\) | 纸面 | 纸面 | 纸面 |
| \(\mathfrak{osp}\)，其余的 Borel，其余的奇根 | 纸面 | 一般的 \(\lambda\)：纸面；每个 \(\lambda\)：**一般不成立**（443 对算过的中 34 对不成立，都是 \(\delta_s+\epsilon_t\)），其余算过的成立 | — |
| \(D(2,1;\alpha)\)，只有一个奇单根的三个 Borel | 认证 | 认证 | 认证 |
| \(D(2,1;\alpha)\)，第四个 Borel，三个奇单根 | 纸面 | 纸面 | 纸面（\(f_\alpha v\)） |
| \(D(2,1;\alpha)\)，第四个 Borel，\(\beta=\varepsilon_1+\varepsilon_2+\varepsilon_3\) | 纸面 | **不成立**：\(\lambda=0\) 处至少二维（认证）；恰好二维（纸面）；恰在 \(\lambda\in\{0,\beta\}\)（计算） | — |
| \(G(3)\) 的标准 Borel；\(F(4)\) 的 (i)、(ii) | 认证 | 认证 | 认证 |
| \(F(4)\) 第三个 Borel，六个次数为 1 的根 | 纸面 | 纸面 | — |
| \(F(4)\) 第三个 Borel，两个次数为 3 的根 | 纸面 | 计算（一般的 \(\lambda\)：纸面） | — |
| \(G(3)\)、\(F(4)\) 其余的 Borel | 超平面之外为零；奇反射适用处存在 | 没有解决（支撑是 A 型的根除外） | — |

没有处理的仍是：Kac 模；LLW 的 Corollary 3 的唯一性（照原文不成立，见[勘误](#/errata)）；strange 型与 Cartan 型。这项工作于 2026-12-06 收束，这些不再推进。

## 现在的问题

上一章的猜想（每个 basic 型、每个 Borel、每个奇正根，二分成立）现在有了答案：对 \(\mathfrak{gl}(m|n)\)、\(\mathfrak{sl}(m|n)\)（\(m\ne n\)）的每个 Borel 成立；对支撑是 A 型的根成立；奇反射能传过去的地方，“不为零当且仅当在超平面上”对每个 \(\lambda\) 成立，“恰好一维”对一般的 \(\lambda\) 成立；而对有几个奇单根的 Borel，“恰好一维”一般不成立（\(D(2,1;\alpha)\)：至少二维已认证，恰好二维是纸面证明；\(\mathfrak{osp}\)：算出来的）。

剩下的问题是：对 A 型之外、有几个奇单根的 Borel，描述 \(H_\beta\) 里 \(\dim V_\beta(\lambda)\ge2\) 的那些 \(\lambda\)。在算过的例子里，这正是几个单根向量 \(f_\alpha v_\lambda\)（或由它们造出的向量）同时成为奇异向量的地方。其次：\(G(3)\)、\(F(4)\) 其余的 Borel；\(\mathfrak{sl}(n|n)\) 按权的陈述对一般的 \(n\)；以及纸面证明经人审查。

## 出处

- LLW 2019：Theorem 1、Conjecture 8、Corollary 3。
- 任意 Borel 下 \(\mathfrak{gl}(m|n)\) 的 Šapovalov 元的显式表达式：Musson 2022 的 Theorem 3.7（arXiv:2203.02813）；\(\mathfrak{gl}(m)\) 的偶根与标准 Borel 的同形表达式：Musson 2022 的 Theorem 2.3、2.6。那里没有维数、唯一性与超平面之外为零的结论。
- 每个 Borel 的单根都满足 \((\rho,\alpha)=(\alpha,\alpha)/2\)：Cheng–Wang 的书（Prop. 1.33）；Musson 的书（Cor. 8.5.4）。
- \(D(2|1;\zeta)\) 的标准 Borel：Cheng–Wang 2017 的 Lemma 2.3 给出四个奇正根的奇异向量，唯一性在其后的注记里叙述，没有给证明（据 arXiv HTML 版本阅读）；与上面的反例不矛盾，那里是另一个 Borel。
- 本章的证明：本仓库论文的第 9 节（LeanProver 的证明稿，没有经人审查）；计算的脚本与记录在项目目录（不在本站上）。
