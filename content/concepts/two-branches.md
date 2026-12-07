## 陈述

设 \(\mathfrak g\) 是 basic 李超代数，\(\mathfrak b=\mathfrak h\oplus\mathfrak n^+\) 是一个 Borel，\(M(\lambda)\) 是它的 Verma 模，\(v=v_\lambda\)。\(\beta\) 是奇正根，\(\Lambda=\lambda+\rho\)，\(\kappa=\Lambda-\beta\)。对迷向的奇单根 \(\alpha\)，取 \(e_\alpha,f_\alpha\)，\([e_\alpha,f_\alpha]=h_\alpha\)，\(f_\alpha^2=0\)；这时 \((\rho,\alpha)=0\)。

**引理 1（一条支路）.** 记 \(\mathfrak n'^-\) 为 \(\mathfrak n^-\) 里除 \(\mathfrak g_{-\alpha}\) 外的根空间之和，\(U'=U(\mathfrak n'^-)\)。

(a) \(\mathfrak n'^-\) 是子代数，\(U(\mathfrak n^-)=U'\oplus U'f_\alpha=U'\oplus f_\alpha U'\)；右乘 \(f_\alpha\) 的核是 \(U(\mathfrak n^-)f_\alpha\)，左乘 \(f_\alpha\) 的核是 \(f_\alpha U(\mathfrak n^-)\)。

(b) 若 \((\lambda,\alpha)=0\)，则 \(f_\alpha v\) 是奇异向量，同态 \(\varphi_\alpha:M(\lambda-\alpha)\to M(\lambda)\)，\(v_{\lambda-\alpha}\mapsto f_\alpha v\)，的像是 \(N_\alpha(\lambda)=U(\mathfrak n^-)f_\alpha v\)，核是 \(N_\alpha(\lambda-\alpha)\)。一般地，任何模里权为 \(\mu\) 的奇异向量 \(y\)，若 \((\mu,\alpha)=0\)，则 \(f_\alpha y\) 是奇异向量。

**引理 2（两条支路不相交）.** 设 \(\alpha\ne\alpha'\) 是迷向奇单根，\((\alpha,\alpha')\ne0\)。则

\[
U(\mathfrak n^-)f_\alpha\cap U(\mathfrak n^-)f_{\alpha'}=0,\qquad f_\alpha U(\mathfrak n^-)\cap f_{\alpha'}U(\mathfrak n^-)=0 .
\]

**命题 3（两条支路给出两维）.** 设 \(\alpha_1,\alpha_2\) 如引理 2。

- （\(\Lambda\) 一侧）若 \((\lambda,\alpha_i)=0\)，并且 \(M(\lambda-\alpha_i)\) 有权为 \(\mu\) 的奇异向量 \(z_i\notin N_{\alpha_i}(\lambda-\alpha_i)\)（\(i=1,2\)），则 \(\varphi_{\alpha_1}(z_1)\)、\(\varphi_{\alpha_2}(z_2)\) 是 \(M(\lambda)\) 里权为 \(\mu\) 的线性无关的奇异向量，\(\dim\mathrm{Hom}(M(\mu),M(\lambda))\ge2\)。
- （\(\kappa\) 一侧）若 \((\mu,\alpha_i)=0\)，并且 \(M(\lambda)\) 有权为 \(\mu+\alpha_i\) 的奇异向量 \(y_i\notin f_{\alpha_i}M(\lambda)\)（\(i=1,2\)），则 \(f_{\alpha_1}y_1\)、\(f_{\alpha_2}y_2\) 是权为 \(\mu\) 的线性无关的奇异向量。

**推论 4（判据）.** 设 \(\alpha_1,\alpha_2\) 如引理 2，在 \(\beta\) 里的系数都是 1，\(\gamma_i=\beta-\alpha_i\) 是正根（必然是偶的、非迷向的），并且对每个满足 \(2(\nu+\rho,\gamma_i)=(\gamma_i,\gamma_i)\) 的 \(\nu\)，\(M(\nu)\) 有权为 \(\nu-\gamma_i\) 的非零奇异向量（\(\gamma_i\) 的支撑是 A 型时成立）。则在

\[
Z^+=\{(\Lambda,\alpha_1)=(\Lambda,\alpha_2)=(\Lambda,\beta)=0\},\qquad Z^-=\{(\kappa,\alpha_1)=(\kappa,\alpha_2)=(\kappa,\beta)=0\}
\]

上，权 \(\lambda-\beta\) 的奇异向量至少二维。

**引理 5（相邻的两个 Borel）.** 设 \(\eta,\alpha'\) 是 \(\mathfrak b\) 的迷向奇单根，\((\eta,\alpha')\ne0\)；\(\alpha\) 是迷向奇正根，\((\alpha,\alpha')\ne0\)，并且 \(\alpha+\eta\)、\(\alpha-\alpha'\)、\(\alpha+\alpha'+\eta\) 都不是根。则 \(U(\mathfrak n^-)f_\alpha f_\eta\cap U(\mathfrak n^-)f_{\alpha'}=0\)。这只是一个代数引理：若 \((\Lambda,\eta)\ne0\)，\(\alpha\) 是 \(r_\eta(\mathfrak b)\) 的单根，\(r_\eta(\mathfrak b)\) 的那条支路是 \(U(\mathfrak n^-_{r_\eta(\mathfrak b)})f_\alpha f_\eta v\)，比 \(U(\mathfrak n^-)f_\alpha f_\eta v\) 大，所以由引理 5 推不出它与 \(\mathfrak b\) 的支路线性无关；下面例子里的线性无关是算出来的。

状态：引理 1–5、命题 3、推论 4 都是**纸面证明**（没有经人审查，没有写成 Lean）。推论 4 在 \(D(2,1;\alpha)\) 里给出的那两个点上的二维已在 Lean 里认证（那里的 Lean 证明走的是直接解方程，不是这个推论）。

## 证明

**引理 1.** 两个正根之和不是单根 \(\alpha\)，所以 \(\mathfrak n'^-\) 是子代数。取 \(\mathfrak n^-\) 的有序基，\(f_\alpha\) 排在最后（或最前），由 PBW，\(m\) 与 \(mf_\alpha\)（或 \(f_\alpha m\)）构成基，\(m\) 取遍 \(\mathfrak n'^-\) 的 PBW 单项式；\(f_\alpha^2=\tfrac12[f_\alpha,f_\alpha]=0\)。所以 \((u_0+u_1f_\alpha)f_\alpha=u_0f_\alpha\) 为零当且仅当 \(u_0=0\)。(b)：\(e_\alpha f_\alpha y=h_\alpha y-f_\alpha e_\alpha y=(\mu,\alpha)y=0\)；对别的单根 \(\alpha''\)，\(e_{\alpha''}f_\alpha y=\pm f_\alpha e_{\alpha''}y+[e_{\alpha''},f_\alpha]y=0\)，因为 \(\alpha''-\alpha\) 不是根。\(\varphi_\alpha(uv_{\lambda-\alpha})=uf_\alpha v\) 为零当且仅当 \(uf_\alpha=0\)，即 \(u\in U(\mathfrak n^-)f_\alpha\)。

**引理 2.** 令 \(g=[f_\alpha,f_{\alpha'}]=f_\alpha f_{\alpha'}+f_{\alpha'}f_\alpha\in\mathfrak g_{-\alpha-\alpha'}\)。它不为零：\([e_\alpha,g]=[h_\alpha,f_{\alpha'}]-[f_\alpha,[e_\alpha,f_{\alpha'}]]=-(\alpha,\alpha')f_{\alpha'}\ne0\)。它与 \(f_\alpha\)、\(f_{\alpha'}\) 交换：对奇的 \(x\)，\([x,x]=0\) 时 \([x,[x,y]]=\tfrac12[[x,x],y]=0\)。所以 \(\mathfrak a=\mathbb Cf_\alpha\oplus\mathbb Cf_{\alpha'}\oplus\mathbb Cg\) 是子代数，\(g\) 是偶的中心元，\(U(\mathfrak a)\) 有基 \(g^k,\ g^kf_\alpha,\ g^kf_{\alpha'},\ g^kf_{\alpha'}f_\alpha\)（\(k\ge0\)）。在 \(U(\mathfrak a)\) 里

\[
U(\mathfrak a)f_\alpha=\operatorname{span}\{g^kf_\alpha,\ g^kf_{\alpha'}f_\alpha\},\qquad U(\mathfrak a)f_{\alpha'}=\operatorname{span}\{g^kf_{\alpha'},\ g^kf_\alpha f_{\alpha'}=g^{k+1}-g^kf_{\alpha'}f_\alpha\}.
\]

比较 \(g^{k+1}\)、\(g^kf_\alpha\)、\(g^kf_{\alpha'}\)、\(g^kf_{\alpha'}f_\alpha\) 的系数，两者的交为零。由 PBW（\(\mathfrak a\) 的基排在最后），\(U(\mathfrak n^-)=\bigoplus_m m\,U(\mathfrak a)\)，所以 \(U(\mathfrak n^-)f_\alpha\cap U(\mathfrak n^-)f_{\alpha'}=0\)。左边的说法是镜像。若 \((\alpha,\alpha')=0\)，两个根向量反交换，交是 \(U(\mathfrak n^-)f_{\alpha'}f_\alpha\ne0\)。

**命题 3.** \(\varphi_{\alpha_i}(z_i)\) 是奇异向量，由引理 1(b) 不为零，并且落在 \(N_{\alpha_i}(\lambda)\) 里；由引理 2 两者线性无关。\(\kappa\) 一侧：\((\mu+\alpha_i,\alpha_i)=(\mu,\alpha_i)=0\)，所以 \(f_{\alpha_i}y_i\) 是奇异向量，由引理 1(a) 不为零，落在 \(f_{\alpha_i}M(\lambda)\) 里；用引理 2。

**推论 4.** \((\gamma_i,\gamma_i)=-2(\alpha_i,\beta)\)。在 \(Z^+\) 上取 \(\nu=\lambda-\alpha_i\)：\(2(\nu+\rho,\gamma_i)=2(\Lambda,\beta)-2(\Lambda,\alpha_i)-2(\alpha_i,\beta)=(\gamma_i,\gamma_i)\)，所以 \(M(\lambda-\alpha_i)\) 有权为 \(\lambda-\beta\) 的奇异向量 \(z_i\ne0\)。\(N_{\alpha_i}(\lambda-\alpha_i)\) 的权都 \(\le\lambda-2\alpha_i\)，而 \(\beta-2\alpha_i\) 在 \(\alpha_i\) 处的系数是 \(-1\)，所以 \(z_i\notin N_{\alpha_i}\)。在 \(Z^-\) 上，\((\Lambda,\alpha_i)=(\beta,\alpha_i)\)、\((\Lambda,\beta)=0\) 给出 \(2(\Lambda,\gamma_i)=(\gamma_i,\gamma_i)\)，所以 \(M(\lambda)\) 有权为 \(\lambda-\gamma_i=(\lambda-\beta)+\alpha_i\) 的奇异向量 \(y_i\)；\(f_{\alpha_i}M(\lambda)\) 的权都 \(\le\lambda-\alpha_i\)，所以 \(y_i\notin f_{\alpha_i}M(\lambda)\)。用命题 3。

**引理 5.** \(g_1=[f_\alpha,f_{\alpha'}]\) 与 \(g_2=[f_\eta,f_{\alpha'}]\) 不为零、权不同，\([f_\alpha,f_\eta]=0\)；\([g_1,f_\eta]\) 的权是 \(-(\alpha+\alpha'+\eta)\)，所以为零，由 Jacobi 恒等式 \([g_1,g_2]=0\)。于是 \(\operatorname{span}\{f_\alpha,f_\eta,f_{\alpha'},g_1,g_2\}\) 是子代数，\(g_1,g_2\) 是中心元，它的包络代数在 \(\mathbb C[g_1,g_2]\) 上自由，基是 \(f_\alpha,f_\eta,f_{\alpha'}\) 的八个单调乘积；像引理 2 一样比较基，再用 PBW。

## 直观理解

\(\Lambda\perp\alpha\) 时，从 \(M(\lambda)\) 到 \(M(\lambda-\beta)\) 可以“先走 \(\alpha\)”：先到 \(M(\lambda-\alpha)\)（同态 \(\varphi_\alpha\)），再走剩下的 \(\gamma=\beta-\alpha\)。两个互不正交的单根各给出一条这样的路，引理 2 说两条路的像不相交，所以两个同态线性无关。A 型里，一个奇根的支撑两端的两个奇单根总是互相正交的，两条路走到同一个向量：这就是 \(\mathfrak{gl}(m|n)\) 的每个 Borel 上二分仍然成立的原因。

## 例子

- \(D(2,1;\alpha)\)，单根全是奇根的 Borel，\(\beta=\alpha_1+\alpha_2+\alpha_3\)：三个单根两两不正交，\(\gamma_i=\alpha_j+\alpha_k\)，\(Z^+=\{0\}\)，\(Z^-=\{\beta\}\)，恰好是二分不成立的两个点（那里恰好二维）。
- \(\mathfrak{osp}(2m|2n)\)，字母以 \(\delta\,\epsilon\) 结尾的 Borel，\(\alpha_{1,2}=\delta\mp\epsilon\)，\(\beta=\epsilon_i+\delta\)：\(Z^+=\{\Lambda\perp\epsilon_i,\delta,\epsilon\}\)，见[各个 Borel 子代数](#/borels)。
- 引理 5 的例子：\(\mathfrak{osp}(3|6)\)，字母 \(\delta_3\,\delta_2\,\epsilon_1\,\delta_1\)，\(\eta=\delta_2-\epsilon_1\)，\(\alpha'=\epsilon_1-\delta_1\)，\(\alpha=\delta_3-\epsilon_1\)（它是 \(\delta_3\,\epsilon_1\,\delta_2\,\delta_1\) 的单根）。

## 在论文中的作用

论文之外。它解释了按任意 Borel 来读 [[conjecture-8]] 时，结论为什么会不成立，并给出 \(\mathfrak{osp}(2m|2n)\) 里一族无穷多的反例。算过的失败集合见 [[failure-set]]。

## 常见误区

- 推论 4 只给出下界（至少二维），不给出失败集合的全部：算过的二维的两支路集合里，有 48 个（共 70 个）不满足推论 4 的条件（\(\beta-\alpha\) 是偶根的倍数，或不是根，或 \(\alpha\) 在 \(\beta\) 里系数为 2），那里的失败只有计算。
- 两条支路不一定在同一个 Borel 里：见 [[failure-set]] 的猜想 Q′。
- 这里的例子不是文献里第一个二维的 \(\mathrm{Hom}\)：根空间二维的 \(\mathfrak{psl}(2|2)\) 里已有（见“出处”）。

## 出处

- 引理 1(b) 与引理 2：Hirota 2025（arXiv:2502.14274）的 Proposition 3.24 与 Lemma 5.14；这里用 \(U(\mathfrak n^-)f_\alpha\cap U(\mathfrak n^-)f_{\alpha'}\) 这个代数形式重新证明。
- \(\mathfrak{psl}(2|2)\) 的二维 \(\mathrm{Hom}\)：Musson 2026（arXiv:2607.29155）§4.9 末。
- 命题 3、推论 4、引理 5 及其在 \(D(2,1;\alpha)\)、\(\mathfrak{osp}(2m|2n)\) 上的推论：LeanProver（本仓库的论文，没有经人审查）。在查过的文献里没有见到。
