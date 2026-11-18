## 内容

按 PBW 次数给 \(M(\lambda)=U(\mathfrak n^-)v\) 做滤过。对单根向量 \(e\) 与 \(d\) 次的单项式，

\[
e\cdot f_1\cdots f_dv=\sum_i\pm f_1\cdots[e,f_i]\cdots f_dv,
\]

其中 \([e,f_i]\in\mathfrak n^-\) 的项次数仍是 \(d\)，\([e,f_i]\in\mathfrak h\) 的项次数降为 \(d-1\)，而 \(\lambda\) 只出现在后一种项里。所以奇异向量的**最高次部分**被与 \(\lambda\) 无关的超导子

\[
D_e:S(\mathfrak n^-)\to S(\mathfrak n^-),\qquad D_e(f)=[e,f]\ \text{在}\ \mathfrak n^-\ \text{里的分量}
\]

零化，这里 \(S(\mathfrak n^-)=\operatorname{gr}U(\mathfrak n^-)\) 是超对称代数。

**判据。** 若在权 \(-\beta\) 上，各 \(D_e\)（\(e\) 取单根向量）的公共核是一维的，并且就是单根向量的那个单项式 \(\prod f_{\alpha_i}^{k_i}\)（\(\beta=\sum k_i\alpha_i\)，它是唯一的最高次单项式），那么对**任意** \(\lambda\)，权 \(\lambda-\beta\) 的奇异向量至多一维，并且非零的奇异向量在这个单项式上的系数非零。理由：两个奇异向量按这个系数相减，差的最高次部分落在公共核里而次数更低，只能是零。这一推导是数学论证，作为一般的判据没有形式化；\(\mathfrak{osp}\) 的 \(\delta_s+\epsilon_t\) 的 Lean 唯一性证明用的是同一个论证（见下）。

## 证据与范围

`explore_symbol.py`：\(\mathfrak{gl}(2|2)\)、\(\mathfrak{gl}(3|3)\)、\(\mathfrak{gl}(4|4)\)，\(\mathfrak{osp}(3|2)\) 到 \(\mathfrak{osp}(9|2)\)，\(\mathfrak{osp}(3|4)\) 到 \(\mathfrak{osp}(6|4)\) 的全部 isotropic 奇正根，共 99 个 (代数, 根)，公共核都恰好是那个单项式；最大的是 \(\mathfrak{osp}(9|2)\) 的 \(\delta_1+\epsilon_1\)，权空间 145 维。只用偶单根的导子，在其中 75 个情形上复核过（\(\mathfrak{gl}(4|4)\)、\(\mathfrak{osp}(9|2)\) 没有重算），判据同样成立。`explore_symbol.py` 没有算完 \(\mathfrak{osp}(10|2)\) 及更大的情形；SageMath 实验在 50 个代数的全部 401 个 \(\delta_s+\epsilon_t\) 上算了判据（最大到 \(\mathfrak{osp}(14|2)\) 的 2625 维），只用偶单根的导子也全部成立（[实验](#/exp/conjecture-8)）。只用偶单根的判据仍没有重算的：\(\mathfrak{gl}(4|4)\)，以及 \(\mathfrak{osp}(9|2)\) 的 \(\delta_s-\epsilon_t\)。

## 命题 U（待证）

设 \(\mathfrak g=\mathfrak g_{-2}\oplus\mathfrak g_{-1}\oplus\mathfrak g_0\oplus\mathfrak g_1\oplus\mathfrak g_2\) 是 distinguished 分次，\(\mathfrak g_0\) 是约化李代数，\(\mathfrak n_0^\pm=\mathfrak n^\pm\cap\mathfrak g_0\)，\(\mathfrak b_0=\mathfrak b\cap\mathfrak g_0\)。\(\beta\) 的次数是 1，所以权 \(-\beta\) 的部分落在 \(S(\mathfrak n_0^-)\otimes\mathfrak g_{-1}\) 里，偶单根的导子就是 \(\mathfrak n_0^+\) 在这里的作用。只用偶单根就够，说明唯一性归结为一个只涉及偶部的命题：

> 对 \(\mathfrak g_1\) 的每个 isotropic 的权 \(\beta\)，\(\big(S(\mathfrak g_0/\mathfrak b_0)\otimes\mathfrak g_{-1}\big)^{\mathfrak n_0^+}\) 的权 \(-\beta\) 部分是一维的。

这是 LeanProver 提出、尚未证明的命题，也还没有查过文献。

对 \(\mathfrak{osp}(2M+1|2N)\)、\(\mathfrak{osp}(2M|2N)\) 与 \(\beta=\delta_s+\epsilon_t\)，Lean 的唯一性证明（[\(\mathfrak{osp}(2M+1|2N)\)](#/lean/item/conj-8-plus-unique-b)、[\(\mathfrak{osp}(2M|2N)\)](#/lean/item/conj-8-plus-unique-d)）走的就是这条路线：在 \(\delta\)-分次的次数 \(-1\) 里取首项符号，只用 \(\mathfrak g_0=\mathfrak{gl}(N)\oplus\mathfrak{so}\) 的正根向量列出符号方程，借 \(\mathfrak n_0^+\) 的一般元消元，证明首项是由权决定的单项式。命题 U 本身没有作为单独的陈述写进 Lean；对一般的 basic 李超代数它仍然待证。

## 在论文中的作用

给出证明 Conjecture 8 中“唯一”一半的一条路线。对 \(\mathfrak{osp}\) 与 \(\beta=\delta_s+\epsilon_t\)，这条路线在 Lean 里对所有的 \(M,N\) 走通了，不是逐个小秩情形验证（[[conjecture-8]]）。对其他 basic 李超代数，它仍然只是一条路线。

## 出处

- LeanProver 计算：`explore_symbol.py`（研究目录，不在本仓库）。
