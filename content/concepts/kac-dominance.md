## 陈述

**命题**（纸面证明；经典论证，不是新结果）. 设 \(\mathfrak g=\mathfrak{gl}(m|n)\) 或 \(\mathfrak{osp}(2|2n)\)，取标准 Borel，\(\mathfrak g=\mathfrak g_{-1}\oplus\mathfrak g_0\oplus\mathfrak g_1\) 是 \(\mathbb Z\)-分次，\(P^+\) 是对 \(\mathfrak g_0\) 支配整的权，\(L^0(\lambda)\) 是 \(\mathfrak g_0\) 的单模，\(K(\lambda)=U(\mathfrak g)\otimes_{U(\mathfrak g_0\oplus\mathfrak g_1)}L^0(\lambda)\)（\(\mathfrak g_1L^0(\lambda)=0\)），\(\lambda\in P^+\)。对每个奇正根 \(\beta\)（\(\mathfrak g_1\) 的一个权），\(K(\lambda)\) 里权为 \(\lambda-\beta\) 的奇异向量

\[
\dim=\begin{cases}1, & (\lambda+\rho,\beta)=0\ \text{且}\ \lambda-\beta\in P^+,\\ 0, & \text{否则}.\end{cases}
\]

所以 \(\lambda-\beta\in P^+\) 时，\(\dim\mathrm{Hom}_{\mathfrak g}(K(\lambda-\beta),K(\lambda))\) 在 \((\lambda+\rho,\beta)=0\) 时是 1，否则是 0。对 \(\mathfrak{gl}(m|n)\)，\((\lambda+\rho,\beta)=0\)、\(\lambda-\beta\in P^+\) 的情形就是 [[theorem-5]] 的 (13)；\(\lambda-\beta\notin P^+\) 时没有这个权的奇异向量，这一半原来在本站上只是算出来的观察，现在是定理（平凡）。

## 证明

作为 \(\mathfrak g_0\)-模，\(K(\lambda)=\Lambda(\mathfrak g_{-1})\otimes L^0(\lambda)\)；\(\mathfrak g_0\) 中心里的分次元说明，权 \(\lambda-\beta\) 的向量都在 \(\mathfrak g_{-1}\otimes L^0(\lambda)\) 里。这样的向量是奇异向量，当且仅当它被 \(\mathfrak n_0^+\) 与 \(\mathfrak g_1\) 零化。对 \(x\in\mathfrak g_1\)、\(y\in\mathfrak g_{-1}\)、\(u\in L^0(\lambda)\)：\(x(y\otimes u)=[x,y]u\)。取 \(\mathfrak g_1\)、\(\mathfrak g_{-1}\) 的对偶基 \(x_i\)、\(y_i\)，\(\mathfrak g_0\) 的对偶基 \(h_a\)、\(h^a\)（不变型在 \(\mathfrak g_0\) 上非退化），令 \(\Phi(w)=\sum_iy_i\otimes x_iw\)；\(w\) 被 \(\mathfrak g_1\) 零化当且仅当 \(\Phi(w)=0\)。由不变性

\[
\Phi(y\otimes u)=\sum_iy_i\otimes[x_i,y]u=-\sum_a[h^a,y]\otimes h_au=-\Omega_0(y\otimes u),
\]

\(\Omega_0=\sum_ah^a\otimes h_a=\tfrac12\big(\Delta(C_0)-C_0\otimes1-1\otimes C_0\big)\)，\(C_0\) 是 \(\mathfrak g_0\) 的 Casimir 元，在最高权为 \(\nu\) 的模上作用为 \((\nu,\nu+2\rho_0)\)。\(\mathfrak g_{-1}\) 是最高权为 \(-\alpha_s\) 的单 \(\mathfrak g_0\)-模（\(\alpha_s\) 是奇单根）。被 \(\mathfrak n_0^+\) 零化的权 \(\lambda-\beta\) 的向量生成最高权为 \(\lambda-\beta\) 的 \(\mathfrak g_0\)-模，在它上面

\[
\Omega_0=\tfrac12\big[(\lambda-\beta,\lambda-\beta+2\rho_0)-(\lambda,\lambda+2\rho_0)-(\alpha_s,\alpha_s-2\rho_0)\big]=-(\lambda+\rho,\beta)
\]

（用 \(\rho=\rho_0-\rho_1\)，\(\rho_1\) 与偶根正交，所以 \((\rho_1,\beta)=(\rho_1,\alpha_s)\)；又 \((\rho,\alpha_s)=0\)）。所以权 \(\lambda-\beta\) 的奇异向量：\((\lambda+\rho,\beta)=0\) 时是 \(\mathfrak g_{-1}\otimes L^0(\lambda)\) 里这个权的全部 \(\mathfrak n_0^+\)-不变量，否则没有。这些不变量构成 \(\mathrm{Hom}_{\mathfrak g_0}(L^0(\lambda-\beta),\mathfrak g_{-1}\otimes L^0(\lambda))\)（\(\lambda-\beta\notin P^+\) 时为零）。对 \(\mathfrak{gl}(m|n)\)，\(\mathfrak g_{-1}\) 是 \(\mathfrak{gl}(m)\) 自然模的对偶与 \(\mathfrak{gl}(n)\) 自然模的张量积；对 \(\mathfrak{osp}(2|2n)\)，它是 \(\mathfrak{sp}(2n)\) 的自然模乘中心的一个特征标。它们都是 minuscule 的，所以 \(\mathfrak g_{-1}\otimes L^0(\lambda)=\bigoplus L^0(\lambda-\beta')\)，\(\beta'\) 取遍 \(\mathfrak g_1\) 的使 \(\lambda-\beta'\in P^+\) 的权，各出现一次。最后，\(\mu\in P^+\) 时 \(\mathrm{Hom}_{\mathfrak g}(K(\mu),K(\lambda))\) 就是 \(K(\lambda)\) 里权为 \(\mu\) 的奇异向量。∎

## 证据与范围

计算核对（与命题一致，没有不符）：

- 2026-12-07：\(\mathfrak{osp}(2|2)\)、\(\mathfrak{osp}(2|4)\)、\(\mathfrak{osp}(2|6)\) 与 \(\mathfrak{gl}(1|1)\)、\(\mathfrak{gl}(2|1)\)、\(\mathfrak{gl}(1|2)\)、\(\mathfrak{gl}(2|2)\)、\(\mathfrak{gl}(3|1)\) 的全部奇正根，盒子里的权，超平面上与超平面外，共 4917 个 \((\beta,\lambda)\)（[计算](#/computations?at=open-kac)）。
- 较早：\(\mathfrak{gl}(2|1)\)、\(\mathfrak{gl}(1|2)\)、\(\mathfrak{gl}(2|2)\)、\(\mathfrak{gl}(3|1)\)、\(\mathfrak{gl}(1|3)\)、\(\mathfrak{gl}(3|2)\)、\(\mathfrak{gl}(2|3)\) 的支配整 atypical 权：\(\lambda-\beta\) 支配时恰好一维且 \(S_{-\beta}v\notin I_\lambda\)；不支配时 \(S_{-\beta}v\in I_\lambda\)，并且没有这个权的奇异向量（[计算](#/computations?at=kac-modules)）。

## 常见误区

- 这个论证不用 \(S_{-\beta}\) 的公式，所以它不给出 Theorem 5 的另一半：\(\lambda-\beta\in P^+\) 时 \(S_{-\beta}v_\lambda\) 在 \(K(\lambda)\) 里的像不为零（论文的 (14)）。那一半仍是“论文加计算”。\(\lambda-\beta\notin P^+\) 时，由命题，那个像是零。
- 计算里把 \(K(\lambda)\) 取成 \(M(\lambda)/I_\lambda\)，即论文的 (10)；命题用的是诱导模的定义 (9)。
- 没有写成 Lean：要用到 \(\mathfrak g_0\) 的有限维表示论（Casimir 元的特征值，与 minuscule 模的张量积），形式化里没有。

## 在论文中的作用

补充 Theorem 5 与 Remark 7：Remark 7 用 \(\mathfrak{gl}(2|1)\) 的一个例子说明条件 \(\lambda-\beta\in P^+\) 不能去掉；命题说明它是充要的，并把维数命题推广到 \(\mathfrak{osp}(2|2n)\)。

## 出处

- 论证：Kac 的 typical 判据背后的经典的一次计算；\(\mathfrak{gl}(m|n)\) 的 (13) 是 Serganova 1996 的结果。这里的写法：LeanProver（本仓库的论文，没有经人审查）。
- 计算：`computations/open/taskE.py`（本仓库）；较早的 `check_paper_details.py`（研究目录，不在本仓库）。
