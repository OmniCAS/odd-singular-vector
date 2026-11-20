Liu–Luo–Wang 的这篇九页的论文（arXiv:1903.04683，Bull. Inst. Math. Acad. Sinica 14 (2019)）给出一般线性李超代数 \(\mathfrak{gl}(m|n)\) 的 Verma 模里一个奇异向量的闭公式。这个奇异向量来自一个**奇的** isotropic 根，李代数里没有对应物。本页按论文的顺序梳理记号、公式、证明的结构和证明用到的外部结果；公式以 arXiv v1 的 TeX 源码为准。论文的笔误单列在[勘误](#/errata)，计算核对在[计算](#/computations)，Lean 形式化的状态在[形式化](#/lean)。

## 论文证明了什么

取奇正根 \(\beta=\delta_s-\epsilon_t\) 与 \(\beta\)-atypical 的权 \(\lambda\)，即 \((\lambda+\rho,\beta)=0\)。

1. **Theorem 1.** [[formula-s|公式 (7)]] 给出的 \(S_{-\beta}v_\lambda^+\) 是 \(M(\lambda)\) 里权为 \(\lambda-\beta\) 的[[singular-vector|奇异向量]]，并且在相差标量的意义下唯一。所以 \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\)，即式 (1)。这是 Verma 关于半单李代数的经典定理的超类比；Serganova 1996 已经用间接的方法证明这个 Hom 空间非零。
2. **Corollary 3.** 把公式里的标量 \(c_k\) 换成 \(U(\mathfrak h)\) 里的元素，得到奇 [[shapovalov-element|Šapovalov 元]] \(\theta_\beta\)。
3. **Theorem 5.** 当 \(\lambda\) 与 \(\lambda-\beta\) 都是支配整权时，这个向量下降为 [[kac-module|Kac 模]] \(K(\lambda)\) 里的奇异向量，同样唯一，所以 \(\mathrm{Hom}_{\mathfrak g}(K(\lambda-\beta),K(\lambda))=\mathbb C\)。这是 Serganova 的一个旧结果，这里给出构造性的证明。
4. **§2.4.** 对一般的 basic 李超代数提出 [[conjecture-8|Conjecture 8]]；对 \(\mathfrak{osp}\) 的 \(\delta_s-\epsilon_t\) 型的根，同一个公式成立（Proposition 9）；对 \(\mathfrak{osp}(6|2)\) 的 \(\delta_1+\epsilon_1\) 给出一个 15 项的例子（Example 10）。

## 记号与约定

- **指标。** \(I=\{\bar m<\dots<\bar1<1<\dots<n\}\)，带上划线的为偶，不带的为奇。\(\mathfrak g=\mathfrak{gl}(m|n)\) 以 \(E_{ij}\) 为基，\(E_{ij}\) 的奇偶性是 \(|i|+|j|\)（[[gl-mn]]）。论文没有写出括号，它是标准的：\([E_{ij},E_{kl}]=\delta_{jk}E_{il}-(-1)^{(|i|+|j|)(|k|+|l|)}\delta_{li}E_{kj}\)。
- **分次与三角分解。** \(\mathfrak g=\mathfrak g_{-1}\oplus\mathfrak g_0\oplus\mathfrak g_1\)；\(\mathfrak h\) 是对角阵，\(\mathfrak n^\pm\) 是按 \(I\) 的全序的严格上、下三角阵。
- **根与 \(\rho\)。** \((\delta_i,\delta_j)=\delta_{ij}\)，\((\epsilon_i,\epsilon_j)=-\delta_{ij}\)。单根里只有 \(\delta_1-\epsilon_1\) 是奇的，奇正根 \(\delta_i-\epsilon_p\) 都是 isotropic 的。\(\rho=\sum_i i\delta_i-\sum_j j\epsilon_j-\frac{m+n+1}2\mathbf 1_{m|n}\)（[[roots-rho]]）。
- **权。** \(\lambda=(a_m,\dots,a_1\mid b_1,\dots,b_n)\)，即 \(\lambda(E_{\bar i\bar i})=a_i\)、\(\lambda(E_{jj})=b_j\)（[[weights]]）。\(\lambda\) 对 \(\beta=\delta_s-\epsilon_t\) 是 atypical 的，当且仅当 \(a_s+b_t+s-t=0\)，即式 (2)（[[atypical]]）。
- **模。** Verma 模 \(M(\lambda)=\mathrm{Ind}_{\mathfrak h\oplus\mathfrak n^+}^{\mathfrak g}\mathbb C_\lambda\)，最高权向量 \(v_\lambda^+\)；奇异向量是被 \(\mathfrak n^+\) 零化的非零向量。Kac 模 \(K(\lambda)=\mathrm{Ind}_{\mathfrak g_0\oplus\mathfrak g_1}^{\mathfrak g}L^0(\lambda)\)，\(\lambda\) 支配整。

## 主公式

设 \(\lambda\) 是 \(\beta\)-atypical 的。

- 式 (3)(4)：\(c_{\overline{s-k}}=a_s-a_{s-k}+k-1\)（\(1\le k\le s-1\)），\(c_{t-k}=b_t-b_{t-k}-k\)（\(1\le k\le t-1\)）。
- 式 (5)：\(\mathcal A\) 是 \(\bar s\) 与 \(t\) 之间的指标的全部子集 \(J=\{j_1<\dots<j_p\}\)，共 \(2^{s+t-2}\) 个；\(E_J=E_{t,j_p}E_{j_p,j_{p-1}}\cdots E_{j_1,\bar s}\)。这些 \(E_J\) 是 \(U(\mathfrak n^-)\) 的权 \(-\beta\) 子空间的一组基。
- 式 (6)：\(d_J=\prod_{k\notin J}c_k\)，乘积取遍 \(\bar s\) 与 \(t\) 之间不在 \(J\) 里的指标。
- 式 (7)：\(S_{-\beta}=\sum_{J\in\mathcal A}d_JE_J\)。最长的链（\(J\) 取满）系数为 1。

最简单的例子（Example 2 的第一个）：\(\mathfrak{gl}(2|1)\)，\(\beta=\delta_2-\epsilon_1\)，\(S_{-\beta}=E_{1\bar1}E_{\bar1\bar2}+(a_2-a_1)E_{1\bar2}\)。

## 证明的结构

**Theorem 1 的奇异性。** 只要对单根向量验证。对每个单根向量，把 \(\mathcal A\) 按“两个相邻位置是否在 \(J\) 里”四个一组；每组的贡献是同一个向量乘一个标量，标量是 \(c\) 之间的一个线性恒等式，例如 \(b_{j-1}-b_j+1-c_j+c_{j-1}=0\)。对奇单根向量 \(E_{\bar11}\)，得到的标量正好是 \(a_s+b_t+s-t\)，这是全文唯一用到 atypical 的地方。论文只写出了 \(E_{j-1,j}\) 与 \(E_{\bar11}\) 的情形，偶部另一块“完全类似”，\(s=1\) 或 \(t=1\) 的情形“更简单”。

**Theorem 1 的唯一性。** 设 \(S'=\sum z_JE_J\) 被 \(\mathfrak n^+\) 零化（作用在 \(v_\lambda^+\) 上）。减去 \(S\) 的倍数，使领头系数为零（式 (8)）；再对 \(|J|\) 从大到小归纳：\(J\) 里从 \(t-1\) 往下第一个缺的位置对应一个单根向量，它给出一个方程，其中 \(z_J\) 的系数是 \(\pm1\)，其余的 \(z\) 已经是零。这一步要从向量等式读出系数，默认了 \(M(\lambda)\) 在相邻权空间上的 PBW 基，论文没有明说。

**Theorem 5。** 先用 (10) 把 \(K(\lambda)\) 写成 \(M(\lambda)/I_\lambda\)，并有 \(I_\lambda\subseteq J_\lambda\)；用 Lemma 4(1) 得到同余式 (14)；\(\lambda-\beta\in P^+\) 推出 \(c_{\bar i}>0\)、\(1+c_j<0\)，所以系数非零；Lemma 4(2)（用 PBW）说 \(E_{t,\bar s}v\notin J_\lambda\)。唯一性：作为 \(\mathfrak g_0\)-模 \(K(\lambda)=\Lambda(\mathfrak g_{-1})\otimes L^0(\lambda)\)，其中的 \(\mathfrak g_0\)-奇异向量必形如 \(x\otimes v+\cdots\)（\(x\ne0\)），而 \(\Lambda(\mathfrak g_{-1})\) 的权 \(-\beta\) 子空间是一维的，这给出 (15)。

## 其他 basic 型与 Conjecture 8

§2.4 换到一般的 basic 李超代数：Conjecture 8 说，对 isotropic 奇正根 \(\beta\) 与 \((\lambda+\rho,\beta)=0\)，\(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\)。论文指出，Hom 非零已由 Musson 的 Šapovalov 元给出；猜想对 \(\mathfrak{gl}(m|n)\)（Theorem 1）与 \(D(2|1;\zeta)\)（Cheng–Wang 2017）成立。然后对 [[osp|\(\mathfrak{osp}(M|2n)\)]] 写出根向量表，证明 \(\delta_s-\epsilon_t\) 型有同样的公式（[[proposition-9|Proposition 9]]），并用 [[example-10|Example 10]] 说明 \(\delta_s+\epsilon_t\) 型的系数复杂得多。LeanProver 在小秩的 \(\mathfrak{osp}\) 上做的精确计算见[计算](#/computations)；\(\mathfrak{osp}\) 的 \(\delta_s+\epsilon_t\) 型的一维性后来在 Lean 里证明了（[[conjecture-8]]），奇异向量的显式公式（论文之外的 [[chain-formula]]）也已认证。

## 用到的外部结果

| 结果 | 用在哪里 | 形式化时怎么处理 |
| --- | --- | --- |
| [[super-pbw|超 PBW 定理]] | \(\{E_J\}\) 是基；唯一性证明里读系数；Lemma 4(2)；\(K(\lambda)\cong\Lambda(\mathfrak g_{-1})\otimes L^0(\lambda)\) | Lean 里自己证了需要的部分：“线性无关”一半靠一个具体的模，“张成”一半按行归纳（[[super-pbw]]） |
| Verma 模的泛性质 | 奇异向量与同态一一对应 | 用商的定义，几行就有 |
| (10)：\(K(\lambda)=M(\lambda)/I_\lambda\) | Theorem 5 | 依赖有限维 \(\mathfrak{gl}\)-模的经典理论；计划先把 (10) 当定义 |
| (11) 的向量是奇异向量 | \(I_\lambda\) 是 \(\mathfrak n^-\)-子模 | \(\mathfrak{sl}_2\) 的计算；已算出来核对 |
| Frobenius 互反、\(L^0(\lambda)\) 不可约 | (15) | 可以绕开，直接对奇异向量论证 |

## 编号条目一览

| 条目 | 内容 | 页 |
| --- | --- | --- |
| (1) | \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\) | 1 |
| (2) | atypical 的坐标判据 | 3 |
| (3)–(7) | \(c_k\)、\(\mathcal A\)、\(d_J\)、\(S_{-\beta}\) | 3 |
| Theorem 1 | 奇异向量，相差标量唯一 | 4 |
| (8) | 唯一性证明里的归一化 | 5 |
| Example 2 | \(\delta_2-\epsilon_1\)、\(\delta_3-\epsilon_1\)、\(\delta_2-\epsilon_2\) | 5 |
| Corollary 3 | 奇 Šapovalov 元 | 5 |
| (9)–(12) | Kac 模、\(I_\lambda\)、\(J_\lambda\) | 6 |
| Lemma 4 | \(E_{ij}v\in J_\lambda\)；\(E_{t,\bar s}v\notin J_\lambda\) | 6 |
| Theorem 5 | Kac 模里的奇异向量，(13) | 6 |
| (14)、(15) | Theorem 5 证明里的两个式子 | 7 |
| Remark 6、Remark 7 | 与 Serganova 的关系；\(\lambda-\beta\in P^+\) 不能去掉 | 7 |
| Conjecture 8 | basic 李超代数的情形 | 7 |
| Proposition 9 | \(\mathfrak{osp}\) 的 \(\delta_s-\epsilon_t\) | 8 |
| Example 10 | \(\mathfrak{osp}(6|2)\)，\(\delta_1+\epsilon_1\) | 9 |

页码是 arXiv v1 PDF 的页。在[原文阅读器](#/paper/llw-2019?side=lean)里，右栏逐条列出这些条目在 Lean 里的状态，点编号翻到那一页。

## 阅读顺序

1. 先读 §2.1 的记号，特别是指标的全序与 \(\rho\)；用 \(\mathfrak{gl}(1|1)\) 与 \(\mathfrak{gl}(2|1)\) 手算一遍 [[verma-module]] 一页上的例子。
2. 读 §2.2 的公式 (3)–(7) 与 Example 2，对照 [[formula-checks]] 里 \(\mathfrak{gl}(3|2)\) 的系数表，看出“对缺的位置可乘”的形状。
3. 读 Theorem 1 的证明：奇异性的三段计算可以逐项手算核对；唯一性一段留意它默认的 PBW 基。
4. §2.3 的 Kac 模可以单独读；先看 Remark 7 的例子。
5. §2.4 读 Conjecture 8 时，对照 [[conjecture-8]] 一页：\(\mathfrak{osp}\) 的两类根在 Lean 里都已证，例外型写了 \(D(2,1;\alpha)\) 与 \(G(3)\)；[[osp-elimination]] 与 [[symbol-criterion]] 是之前的计算与唯一性证明的思路。
