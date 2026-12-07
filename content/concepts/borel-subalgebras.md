## 定义

设 \(\mathfrak g\) 是 basic 李超代数（见 [[superalgebra-classification]]），\(\mathfrak h\) 是偶部 \(\mathfrak g_{\bar0}\) 的 Cartan 子代数。\(\mathfrak g\) 在 \(\mathfrak h\) 下分解为根空间；落在 \(\mathfrak g_{\bar0}\) 里的根叫**偶根**，落在 \(\mathfrak g_{\bar1}\) 里的叫**奇根**。除 \(A(1|1)\) 外，basic 型的根空间都是一维的。不变型给出 \(\mathfrak h^*\) 上的对称双线性型 \((\cdot,\cdot)\)。

- 奇根 \(\beta\) 叫**迷向**的，如果 \((\beta,\beta)=0\)；否则叫非迷向的，这时 \(2\beta\) 是偶根。本书里非迷向的奇根只有 \(B(m|n)\) 的 \(\pm\delta_i\) 与 \(G(3)\) 的 \(\pm\delta\)。
- 一组**正根** \(\Delta^+\)（\(\Delta=\Delta^+\sqcup(-\Delta^+)\)，由 \(\mathfrak h^*\) 上一个一般的线性泛函取正的那些根）给出 **Borel 子代数** \(\mathfrak b=\mathfrak h\oplus\mathfrak n^+\)，\(\mathfrak n^+\) 由正根的根向量张成。\(\Delta^+\) 里不能写成两个正根之和的叫**单根**。
- \(\rho=\rho_{\bar0}-\rho_{\bar1}\)：偶正根的半和减去奇正根的半和。它依赖于 Borel。

Verma 模 \(M(\lambda)\)、奇异向量、“奇正根”、超平面 \(2(\lambda+\rho,\beta)=(\beta,\beta)\)，都是相对于取定的 Borel 说的。

## 奇反射

单李代数的 Borel 子代数在 Weyl 群下全部共轭。李超代数不是这样：包含同一个偶 Borel 的 Borel 子代数可以有好几个，它们由**奇反射**相连。设 \(\alpha\) 是迷向的奇单根，把 \(\alpha\) 换成 \(-\alpha\)：

\[
\Delta^{+\prime}=\big(\Delta^+\setminus\{\alpha\}\big)\cup\{-\alpha\}
\]

是另一组正根，偶正根不变，\(\rho'=\rho+\alpha\)。单根系与 Dynkin 图随之改变：例如 Frappat–Sciarrino–Sorba 列出 \(G(3)\) 的 4 个单根系、\(F(4)\) 的 6 个。

## 标准 Borel 与分次

恰有一个奇单根 \(\alpha_*\) 的 Borel 里，有一个叫**标准**（distinguished）Borel。按 \(\alpha_*\) 的系数把根分次，得到 \(\mathfrak g=\bigoplus_k\mathfrak g_k\)：\(\mathfrak g_0\) 是偶的，\(\mathfrak g_{\pm1}\) 是奇的。标准 Borel 下，型 I 的分次是 \(\mathfrak g_{-1}\oplus\mathfrak g_0\oplus\mathfrak g_1\)，型 II 的是 \(\mathfrak g_{-2}\oplus\dots\oplus\mathfrak g_2\)，深度至多 2。别的只有一个奇单根的 Borel，分次可以更深：\(F(4)\) 有三个只有一个奇单根的单根系，第三个（\(\mathfrak g_0\) 的半单部分是 \(\mathfrak{sl}(2)\oplus\mathfrak{sl}(3)\)）的分次深度是 4：偶根 \(\epsilon_1+\epsilon_2\) 里 \(\alpha_*\) 的系数是 4。

## 例子

本书用到的 Borel（\(\mathfrak{osp}\) 的记号见 [[osp]]）：

| 型 | Borel | 奇单根的个数 | 在本书中 |
| --- | --- | --- | --- |
| \(\mathfrak{gl}(m|n)\) | 标准 | 1（\(\delta_1-\epsilon_1\)） | 论文的 Theorem 1，Lean |
| \(\mathfrak{gl}(m|n)\) | \(\delta\)、\(\epsilon\) 两块对调 | 1 | 换奇偶的同构归到标准 Borel，Lean |
| \(\mathfrak{gl}(m|n)\) | 其余任意奇偶排法 | 几个 | 二分与显式向量，纸面证明（[第 10 章](#/borels)） |
| \(\mathfrak{osp}(2m+1|2n)\) | \(\delta\) 在前（标准） | 1（\(m\ge1\) 时迷向；\(m=0\) 时是非迷向的 \(\delta_1\)） | Proposition 9、Conjecture 8，Lean |
| \(\mathfrak{osp}(2m+1|2n)\)，\(m\ge1\) | \(\epsilon\) 在前 | 2（一个迷向，一个非迷向） | 支撑是 A 型的根有二分；其余的根在超平面上不为零、一般的 \(\lambda\) 上一维（纸面证明，[第 10 章](#/borels)） |
| \(\mathfrak{osp}(2m|2n)\)，\(m\ge2\) | \(\delta\) 在前（标准） | 1 | Proposition 9、Conjecture 8，Lean |
| \(\mathfrak{osp}(2m|2n)\)，\(m\ge2\) | \(\epsilon\) 在前 | 1 | \(\mathrm{Hom}=\mathbb C\) 与链和公式，Lean |
| \(\mathfrak{osp}(2|2n)=C(n+1)\) | \(\epsilon\) 在前（标准） | 1 | \(\mathrm{Hom}=\mathbb C\) 与链和公式，Lean |
| \(\mathfrak{osp}(2|2n)=C(n+1)\) | \(\delta\) 在前 | 2（\(\delta_1\pm\epsilon_1\)） | Lean |
| \(D(2,1;\alpha)\) | 标准 | 1 | \(\mathrm{Hom}=\mathbb C\) 与显式公式，Lean |
| \(D(2,1;\alpha)\) | 另两个只有一个奇单根的 | 1 | \(\mathrm{Hom}=\mathbb C\) 与显式公式，Lean |
| \(D(2,1;\alpha)\) | 第四个 | 3 | 二分不成立的例子；对每个 \(\lambda\) 的完整答案已在 Lean 里认证：超平面上 \(\lambda=0\)、\(\lambda=\beta\) 处恰好二维，其余处一维（[第 10 章](#/borels)） |
| \(G(3)\) | 标准 | 1 | \(\mathrm{Hom}=\mathbb C\) 与显式公式，Lean |
| \(F(4)\) | 标准 | 1 | \(\mathrm{Hom}=\mathbb C\) 与显式公式，Lean（三个根上为零处由 \(W\) 除以线性型张成，Lean；它是导数的倍数，纸面） |
| \(F(4)\) | 第二个只有一个奇单根的 (ii) | 1 | \(\mathrm{Hom}=\mathbb C\) 与显式公式，Lean |
| \(F(4)\) | 第三个只有一个奇单根的 (iii)，分次深度 4 | 1 | 六个根纸面证明，两个根计算（[第 10 章](#/borels)） |

\(\mathfrak{osp}\) 的“\(\delta\) 在前”指向量表示的基按 \(\delta\) 那一块在前、\(\epsilon\) 那一块在后排序，正根向量是上三角的；“\(\epsilon\) 在前”反过来。\(\mathfrak{gl}(m|n)\) 的根见 [[roots-rho]]。

## 在论文中的作用

论文用 \(\mathfrak{gl}(m|n)\) 的标准 Borel 与 \(\mathfrak{osp}\) 的“\(\delta\) 在前”的 Borel；Conjecture 8 没有说取哪个 Borel。Lean 形式化除了这两种，还有 \(\mathfrak{osp}(2m|2n)\) 的“\(\epsilon\) 在前”的 Borel。对每个型、每个 Borel 分别说现在证明到哪里，是[各型的现状](#/classification)一章的内容。

## 出处

- Frappat–Sciarrino–Sorba 1996（单根系与 Dynkin 图）。
- Cheng–Wang 2012 Ch. 1（奇反射）。
- LLW 2019 §2.4。
