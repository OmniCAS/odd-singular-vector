## 定义

李超代数 \(\mathfrak g=\mathfrak g_{\bar0}\oplus\mathfrak g_{\bar1}\) 是**单**的，如果它不是零，也没有非零的真分次理想。下面只看复数域上有限维、奇部 \(\mathfrak g_{\bar1}\ne0\) 的单李超代数（奇部为零的就是单李代数）。按偶部在奇部上的作用分成三类：

- **classical**：\(\mathfrak g_{\bar0}\) 在 \(\mathfrak g_{\bar1}\) 上的表示完全可约；等价地，\(\mathfrak g_{\bar0}\) 是约化李代数。这时 \(\mathfrak g_{\bar1}\) 作为 \(\mathfrak g_{\bar0}\)-模要么不可约（**型 II**），要么是两个不可约模之和 \(\mathfrak g_{\bar1}=\mathfrak g_{-1}\oplus\mathfrak g_1\)（**型 I**）。
- classical 的里面，有非退化的、偶的、超对称的不变双线性型的叫 **basic**，其余的叫 **strange**。
- 不是 classical 的叫 **Cartan 型**。

## 直观理解

basic 型最像单李代数：有 Cartan 子代数、根系、Weyl 群和二次 Casimir 元，最高权理论与 Verma 模可以照搬。两处不同：奇根可以是迷向的，\((\beta,\beta)=0\)；Borel 子代数不全共轭（见 [[borel-subalgebras]]）。论文的问题与 Conjecture 8 都在 basic 型里提出。

## Kac 的分类

**定理**（Kac 1977）. 复数域上奇部不为零的有限维单李超代数，恰好是下表中的这些：

| 类 | 记号 | 实现 | 偶部 \(\mathfrak g_{\bar0}\) | 型 | 奇根 |
| --- | --- | --- | --- | --- | --- |
| basic | \(A(m|n)\)，\(m\ne n\)，\(m,n\ge0\) | \(\mathfrak{sl}(m+1|n+1)\) | \(\mathfrak{sl}(m+1)\oplus\mathfrak{sl}(n+1)\oplus\mathbb C\) | I | 全部迷向 |
| basic | \(A(n|n)\)，\(n\ge1\) | \(\mathfrak{psl}(n+1|n+1)\) | \(\mathfrak{sl}(n+1)\oplus\mathfrak{sl}(n+1)\) | I | 全部迷向 |
| basic | \(B(m|n)\)，\(m\ge0\)，\(n\ge1\) | \(\mathfrak{osp}(2m+1|2n)\) | \(\mathfrak{so}(2m+1)\oplus\mathfrak{sp}(2n)\) | II | \(\pm\delta_i\pm\epsilon_j\) 迷向；\(\pm\delta_i\) 非迷向 |
| basic | \(C(n+1)\)，\(n\ge1\) | \(\mathfrak{osp}(2|2n)\) | \(\mathbb C\oplus\mathfrak{sp}(2n)\) | I | 全部迷向 |
| basic | \(D(m|n)\)，\(m\ge2\)，\(n\ge1\) | \(\mathfrak{osp}(2m|2n)\) | \(\mathfrak{so}(2m)\oplus\mathfrak{sp}(2n)\) | II | 全部迷向 |
| basic，例外 | \(D(2,1;\alpha)\)，\(\alpha\ne0,-1\) | 维数 \(9|8\) | \(\mathfrak{sl}(2)\oplus\mathfrak{sl}(2)\oplus\mathfrak{sl}(2)\) | II | \(\pm\epsilon_1\pm\epsilon_2\pm\epsilon_3\)，全部迷向 |
| basic，例外 | \(G(3)\) | 维数 \(17|14\) | \(G_2\oplus\mathfrak{sl}(2)\) | II | \(\pm\epsilon_i\pm\delta\) 迷向；\(\pm\delta\) 非迷向 |
| basic，例外 | \(F(4)\) | 维数 \(24|16\) | \(\mathfrak{so}(7)\oplus\mathfrak{sl}(2)\) | II | \(\tfrac12(\pm\epsilon_1\pm\epsilon_2\pm\epsilon_3\pm\delta)\)，全部迷向 |
| strange | \(P(n)\)，\(n\ge2\) | \(\mathfrak{sl}(n+1|n+1)\) 的子代数 | \(\mathfrak{sl}(n+1)\) | I | 不是 basic |
| strange | \(Q(n)\)，\(n\ge2\) | \(\mathfrak{sl}(n+1|n+1)\) 的子代数模去中心 | \(\mathfrak{sl}(n+1)\) | II | 不是 basic |
| Cartan 型 | \(W(n)\)、\(S(n)\)、\(\tilde S(n)\)、\(H(n)\) | Grassmann 代数的导子代数 \(W(n)\) 与它的子代数 | — | — | 不是 classical |

- \(A(m|n)\cong A(n|m)\)。非迷向的奇根 \(\beta\) 满足 \(2\beta\) 是偶根：\(B(m|n)\) 的 \(2\delta_i\) 是 \(\mathfrak{sp}(2n)\) 的根，\(G(3)\) 的 \(2\delta\) 是 \(\mathfrak{sl}(2)\) 的根。其余各型的奇根都迷向。
- 正的奇根：\(D(2,1;\alpha)\) 有 4 个，\(G(3)\) 有 7 个（6 个迷向，加上 \(\delta\)），\(F(4)\) 有 8 个。
- Cartan 型的下标范围各文献的约定不同（低秩的几个与 classical 的同构），这里不写。
- 表里的事实与 Frappat–Sciarrino–Sorba 1996 的表 II、表 III 以及其中各例外型、strange 型、Cartan 型的条目核对过。

## 例子

- \(\mathfrak{gl}(m|n)\) 不是单的。超迹为零的部分是 \(\mathfrak{sl}(m|n)\)；\(m\ne n\) 时单位矩阵 \(I\) 的超迹 \(m-n\ne0\)，所以 \(\mathfrak{gl}(m|n)=\mathfrak{sl}(m|n)\oplus\mathbb CI\)，\(\mathfrak{sl}(m|n)\) 是表里的 \(A(m-1|n-1)\)。\(m=n\) 时 \(I\in\mathfrak{sl}(n|n)\) 是中心，单的是商 \(\mathfrak{psl}(n|n)=\mathfrak{sl}(n|n)/\mathbb CI\)。论文与本书的 A 型都用 [[gl-mn|\(\mathfrak{gl}(m|n)\)]]：它的超迹型非退化，根系与 \(\rho\) 都很具体。
- [[osp|\(\mathfrak{osp}(M|2n)\)]] 按 \(M\) 落在三个系列里：\(M=2m+1\) 是 \(B(m|n)\)，\(M=2\) 是 \(C(n+1)\)，\(M=2m\ge4\) 是 \(D(m|n)\)。\(\mathfrak{osp}(1|2n)=B(0|n)\) 的奇根全都非迷向。
- \(D(2,1;\alpha)\) 是 \(D(2|1)=\mathfrak{osp}(4|2)\) 的单参数形变，\(\alpha=1\) 时就是它；论文记作 \(D(2|1;\zeta)\)。
- \(G(3)\) 的奇部是 \(G_2\) 的 7 维表示与 \(\mathfrak{sl}(2)\) 的 2 维表示的张量积；\(F(4)\) 的奇部是 \(\mathfrak{so}(7)\) 的 8 维旋量表示与 \(\mathfrak{sl}(2)\) 的 2 维表示的张量积。

## 为什么只看 basic 型

非退化的偶不变型给出 \(\mathfrak h^*\) 上的型 \((\cdot,\cdot)\)、\(\rho\) 与二次 Casimir 元，于是条件 \(2(\lambda+\rho,\beta)=(\beta,\beta)\) 有意义，Casimir 元的标量比较说明它是 \(M(\lambda)\) 里有权 \(\lambda-\beta\) 的奇异向量的必要条件。另外两类没有这套工具：\(P(n)\) 上每个不变双线性型都恒为零；\(Q(n)\) 的 Cartan 子代数有奇的部分；Cartan 型不是 classical。

A 型只以 \(\mathfrak{gl}(m|n)\) 的形式出现；\(\mathfrak{sl}(m|n)\)（\(m\ne n\)）的结论由它限制得到（\(I\) 是中心，根格在 \(\mathfrak h_{\mathfrak{sl}}\) 上的限制是单射）；对标准 Borel 与两块对调的 Borel，这在 Lean 里认证了，对象是 \(U(\mathfrak{gl}(m|n))\) 里由 \(\mathfrak{sl}(m|n)\) 生成的子代数，它就是 \(U(\mathfrak{sl}(m|n))\)（也已认证）。\(\mathfrak{sl}(n|n)\) 上的型退化，\(\mathfrak{psl}(n|n)\) 的单根线性相关，而且这时超迹泛函 \(\sum_s\delta_s-\sum_t\epsilon_t\) 是正根之和、又在 \(\mathfrak h_{\mathfrak{sl}}\) 上为零，\(\mathfrak{gl}\) 的不同权在那里不能区分，问题要重新提；本书不处理这两种。见[各型的现状](#/classification)。

## 在论文中的作用

论文的主角是 A 型（以 \(\mathfrak{gl}(m|n)\) 的形式），§2.4 转到 \(\mathfrak{osp}\)（B、C、D 型），并对一般的 basic 李超代数提出 [[conjecture-8]]；例外型里，论文提到 \(D(2|1;\zeta)\) 的已知结果。各型、各 Borel 现在证明到哪里，列在本书最后的[各型的现状](#/classification)一章。

## 出处

- Kac 1977。
- Frappat–Sciarrino–Sorba 1996（核对分类表用）。
- Cheng–Wang 2012 Ch. 1。
