LeanProver 逐条校对了论文的公式与证明中的系数。依据是 arXiv:1903.04683v1 的 TeX 源码与 PDF；期刊版没有拿到，下面的笔误在期刊版里可能已经改掉。**论文的主结论没有问题**：公式 (7) 在全部算过的情形里给出唯一的奇异向量（见[计算](#/computations)）。校对列出 9 条；复核时第 6 条不成立（PDF 印的是正确的编号），所以需要更正的是 8 条，其中实质性的是第 2、8、9 条，其余是记号与措辞。

每条注明依据：**手**是手算或逻辑上的论证，**算**是程序的精确计算（算出来的，不是 Lean 证明），**源码**是查 TeX 源码与 PDF。

## 一览

| # | 位置 | 性质 | 依据 |
| --- | --- | --- | --- |
| 1 | §2.1，支配权的定义 | 定义写错，后文不受影响 | 手 |
| 2 | Corollary 3 | “唯一”按字面不成立 | 手、算 |
| 3 | Lemma 4(2) 的证明 | 记号 | 手 |
| 4 | Theorem 5 的证明（两处） | 记号 | 手 |
| 5 | Theorem 5 的证明 | 措辞：“等价”应为“推出” | 手 |
| 6 | Conjecture 8 后一句 | 复核后不成立，不是勘误 | 源码 |
| 7 | §2.4，\(\mathfrak{osp}\) 的嵌入 | 记号不一致 | 手 |
| 8 | §2.4，根向量表 | 符号印错 | 算 |
| 9 | Example 10 | 两个单项式印错 | 算 |

## 1. 支配权的定义

**原文**（§2.1）：\(\lambda\) 是 dominant，如果对一切 \(\alpha\in\Phi_0^+\)，\((\lambda,\alpha)\in\mathbb Z_{\ge0}\)。

**应为**：用余根，\(2(\lambda,\alpha)/(\alpha,\alpha)\in\mathbb Z_{\ge0}\)。

**依据**（手）：\((\epsilon_p,\epsilon_p)=-1\)，所以对 \(\alpha=\epsilon_p-\epsilon_q\)（\(p<q\)），\((\lambda,\alpha)=-b_p+b_q\)，原文的条件给出 \(b_q-b_p\ge0\)，与紧接着的“\(\lambda\) dominant \(\Leftrightarrow b_p-b_q\ge0\)”相反。用余根时 \((\alpha,\alpha)=-2\)，\(2(\lambda,\alpha)/(\alpha,\alpha)=b_p-b_q\)，与坐标条件一致；对 \(\alpha=\delta_i-\delta_j\)，\((\alpha,\alpha)=2\)，两种写法相同。后文用的都是坐标形式 \(a_m\ge\dots\ge a_1\)、\(b_1\ge\dots\ge b_n\)，所以结论不受影响（[[weights]]）。

## 2. Corollary 3 的“唯一”

**原文**：\(\theta_\beta\) “is the unique element in \(U(\mathfrak b^-)_{-\beta}\) which satisfies \(\theta_\beta v_\lambda^+=S_{-\beta}v_\lambda^+\) for any \(\beta\)-atypical \(\lambda\)”。

**应为**：\(\theta_\beta\) 在模去左理想 \(U(\mathfrak b^-)(E_{\bar s\bar s}+E_{tt}+s-t)\) 的意义下唯一。

**依据**（手、算）：令 \(\theta'=\theta_\beta+E_{t,\bar s}(E_{\bar s\bar s}+E_{tt}+s-t)\)。\(E_{\bar s\bar s}+E_{tt}+s-t\) 在 \(v_\lambda^+\) 上的作用是乘 \(a_s+b_t+s-t\)，atypical 时为零，所以在每个 atypical 权上 \(\theta'v_\lambda^+=\theta_\beta v_\lambda^+\)，而 \(\theta'\ne\theta_\beta\)。反过来，由 PBW，\(U(\mathfrak b^-)_{-\beta}=\bigoplus_JE_JU(\mathfrak h)\)；\(\sum_JE_Jf_J\) 在每个 atypical 权上零化 \(v_\lambda^+\)，当且仅当每个 \(f_J\) 在超平面 \(a_s+b_t+s-t=0\) 上为零，即被这个一次式整除。程序核对了 \(\theta'\) 在 atypical 权上与 \(\theta_\beta\) 作用相同、在 typical 的权上不同（[计算](#/computations?at=corollary-3)）。论文随后说它与 Musson 的 Šapovalov 元“由唯一性”相同，也应理解为模去这个左理想相同（[[shapovalov-element]]）。

推论的存在部分（\(\theta_\beta v_\lambda^+=S_{-\beta}v_\lambda^+\)）已在 Lean 里证明（`corollary_3_hwv` {{lean:corollary_3_hwv}}）；更正后的唯一性没有写成 Lean。

## 3. Lemma 4(2) 的证明

**原文**：“\(\mathfrak n^+_{\bar1}=\mathfrak n^+\cap\mathfrak g_{\bar1}\)”。

**应为**：\(\mathfrak n^-_{\bar1}=\mathfrak n^-\cap\mathfrak g_{\bar1}\)。

**依据**（手）：同一句接着写 \(\mathfrak n^-=\mathfrak n^-_{\bar0}\oplus\mathfrak n^-_{\bar1}\)，下文用的是 \(U(\mathfrak n^-)=U(\mathfrak n^-_{\bar1})U(\mathfrak n^-_{\bar0})\)；定义的应是 \(\mathfrak n^-_{\bar1}\)，\(\mathfrak n^+_{\bar1}\) 在证明里没有用到。

## 4. Theorem 5 的证明里的下标

**原文**（两处）：\(E_{t,j_p}E_{j_p-j_{p-1}}\cdots E_{j_1,\bar s}\)。

**应为**：\(E_{t,j_p}E_{j_p,j_{p-1}}\cdots E_{j_1,\bar s}\)。

**依据**（手）：这是 (5) 里的 \(E_J\)，下标之间应是逗号，减号是排版的笔误。

## 5. “由 Frobenius 互反等价”

**原文**：要证 \(\dim\mathrm{Hom}_{\mathfrak g}(K(\lambda-\beta),K(\lambda))\le1\)，“or equivalently, by Frobenius reciprocity,” (15)。

**应为**：(15) 推出所要的不等式（“只需证明 (15)”）。

**依据**（手）：由 Frobenius 互反，\(\mathrm{Hom}_{\mathfrak g}(K(\lambda-\beta),K(\lambda))=\mathrm{Hom}_{\mathfrak g_0\oplus\mathfrak g_1}(L^0(\lambda-\beta),K(\lambda))\)；\(\mathfrak g_1\) 在 \(L^0(\lambda-\beta)\) 上平凡，所以这些同态的像落在 \(K(\lambda)^{\mathfrak g_1}\) 里，而 \(K(\lambda)^{\mathfrak g_1}\subsetneq K(\lambda)\cong\Lambda(\mathfrak g_{-1})\otimes L^0(\lambda)\)。(15) 把目标换成了更大的空间，所以这一步只是“推出”：(15) 蕴含所要的不等式，但不是等价变形。结论不受影响，因为论文接着证明的正是 (15)。

## 6. Conjecture 8 后一句的引用（复核后不成立）

**校对时的记录**：~~这句话“the Hom space in (??)”引用了一个不存在的式子（标签 `eq:1d`），应指 (1)。~~

**复核**（源码）：标签 `eq:1d` 定义在引言的式 (1) 上（TeX 源码第 112 行），Conjecture 8 后一句的 `\eqref{eq:1d}` 解析为 (1)；arXiv v1 的 PDF 第 8 页印的也是“the Hom space in (1) is non-vanishing”。所以这里没有引用错误，**这一条不是勘误**。严格说，(1) 是对 \(\mathfrak{gl}(m|n)\) 写的，这里指的是一般 basic 李超代数的同一个 Hom 空间（Conjecture 8 里的式子没有编号），但读者不会误解。

## 7. 把 osp 看成 gl(2m|2n) 的子代数

**原文**（§2.4）：Regarding \(\mathfrak g\) as a subalgebra of \(\mathfrak{gl}(2m|2n)\)。

**应为**：按论文自己“带上划线的指标在前、为偶”的约定，应是 \(\mathfrak{gl}(2n|2m)\)。

**依据**（手）：随后的根向量表用了 \(2n\) 个带上划线的指标 \(\bar1,\dots,\overline{2n}\)（辛的部分）与 \(2m\) 个不带上划线的指标 \(1,\dots,2m\)（正交的部分）。\(\mathfrak{gl}(2m|2n)\cong\mathfrak{gl}(2n|2m)\)（交换奇偶），所以这只是记号不一致，不影响数学；程序在两种读法下的检验结果相同（[计算](#/computations?at=osp-table)）。

## 8. 根向量表里的一个符号

**原文**（§2.4）：\(e_{\delta_i-\delta_j}=E_{\bar i,\bar j}+E_{\overline{j+n},\overline{i+n}}\)。

**应为**：\(e_{\delta_i-\delta_j}=E_{\bar i,\bar j}-E_{\overline{j+n},\overline{i+n}}\)。

**依据**（算）：按印出来的式子，这张表的张成对括号不封闭：\(\mathfrak{osp}(4|4)\) 有 32 对括号落在张成之外，\(\mathfrak{osp}(6|4)\) 有 44 对，\(\mathfrak{osp}(4|6)\) 有 120 对；改成减号后，三种情形都封闭，维数正确（32、49、51）（[计算](#/computations?at=osp-table)）。这和辛李代数的通常写法一致：保持辛型的分块矩阵 \(\begin{pmatrix}A&B\\C&-A^{T}\end{pmatrix}\) 里，\(A=E_{ij}\) 对应 \(E_{ij}-E_{j+n,i+n}\)。表里 \(e_{\epsilon_k-\epsilon_l}=E_{kl}-E_{l+m,k+m}\) 本来就是减号。Lean 里 \(\mathfrak{osp}\) 的可信定义（`Defs/OSP.lean`）用的是改正后的减号。

## 9. Example 10 的两个单项式

**原文**：第 3 项 \(e_{-\epsilon_3-\epsilon_2}e_{\epsilon_3-\epsilon_2}e_{\epsilon_2-\epsilon_1}e_{\epsilon_1-\delta}\)；第 6 项 \(e_{-\epsilon_3-\epsilon_1}e_{-\epsilon_3-\epsilon_1}e_{\epsilon_1-\delta}\)。

**应为**：\(e_{-\epsilon_3-\epsilon_2}e_{\epsilon_3-\epsilon_1}e_{\epsilon_2-\epsilon_1}e_{\epsilon_1-\delta}\) 与 \(e_{-\epsilon_3-\epsilon_1}e_{\epsilon_3-\epsilon_1}e_{\epsilon_1-\delta}\)。

**依据**（算）：原文两项的权分别是 \(-\delta-\epsilon_2\) 与 \(-\delta-\epsilon_1-2\epsilon_3\)，都不是 \(-\beta=-\delta-\epsilon_1\)。改正后，权空间是 15 维的，这 15 个单项式线性无关，15 个系数与解方程得到的逐个相等，元素是奇异向量（[计算](#/computations?at=example-10)）。15 个系数本身都是对的（[[example-10]]）。

## 拼写

aformentioned（应为 aforementioned）、nutsell（nutshell）、superalgebas（superalgebras）。

## 核对过、没有问题的

- \(\rho\) 的公式与 (2)：\(m,n\le4\)，算。
- (3)(4)(7) 与 Theorem 1：\(m+n\le7\) 的全部 126 种情形，算；Example 2 的三个式子与 (7) 一致，手；它们在 Lean 里也已证明（`example_2_1` 等 {{lean:example_2_1}}）。
- Theorem 1 证明里的三段展开，以及唯一性证明里的两个递推关系：手。
- (11) 的向量是奇异向量：72 个，算；(14)：\(m,n\le3\)，算；\(\lambda-\beta\in P^+\Rightarrow c_{\bar i}>0,\ 1+c_j<0\)：手。
- \(\mathfrak{osp}\) 的 \(\rho\) 与 atypical 条件：手；Proposition 9：\(\mathfrak{osp}(2|2)\) 到 \(\mathfrak{osp}(7|2)\)、\(\mathfrak{osp}(2|4)\) 到 \(\mathfrak{osp}(6|4)\)，算；Example 10 的系数：算；改正后的元素也已在 Lean 里证明（`example_10_primitive` {{lean:example_10_primitive}} 等）。
