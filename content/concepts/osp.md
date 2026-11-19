## 定义

\(\mathfrak{osp}(M|2n)\) 是 \(\mathbb C^{M|2n}\) 上保持一个偶的、超对称的非退化双线性型的算子组成的李超代数，偶部是 \(\mathfrak{so}(M)\oplus\mathfrak{sp}(2n)\)。注意记号：在 \(\mathfrak{osp}(2m|2n)\) 与 \(\mathfrak{osp}(2m+1|2n)\) 里，\(m\) 是正交部分的秩（\(\epsilon_1,\dots,\epsilon_m\)），\(n\) 是辛部分的秩（\(\delta_1,\dots,\delta_n\)），与 \(\mathfrak{gl}(m|n)\) 里 \(m,n\) 的含义不同。论文 §2.4 对 \(\mathfrak{osp}(2m|2n)\) 取标准单根

\[
\Pi=\{\delta_{i+1}-\delta_i,\ \delta_1-\epsilon_1,\ \epsilon_j-\epsilon_{j+1},\ \epsilon_{m-1}+\epsilon_m\},
\]

正根为 \(\delta_i\pm\delta_j\ (i>j)\)、\(\delta_i\pm\epsilon_k\)、\(\epsilon_k\pm\epsilon_l\ (k<l)\)、\(2\delta_i\)，并且 \(\rho=(n-m,\dots,2-m,1-m\mid m-1,m-2,\dots,0)\)。奇正根 \(\delta_i\pm\epsilon_k\) 都是 isotropic 的；\(\lambda=(a_n,\dots,a_1\mid b_1,\dots,b_m)\) 是 \((\delta_s\pm\epsilon_t)\)-atypical 的，当且仅当

\[
a_s-m+s=\pm(b_t+m-t).
\]

## 两处记号要改

- 论文说“把 \(\mathfrak g\) 看成 \(\mathfrak{gl}(2m|2n)\) 的子代数”。按它自己“带上划线的指标在前、为偶”的约定，表里有 \(2n\) 个带上划线的指标，应当是 \(\mathfrak{gl}(2n|2m)\)。两者同构，只是记号不一致（[勘误 7](#/errata)）。
- 根向量表里 \(e_{\delta_i-\delta_j}=E_{\bar i\bar j}+E_{\overline{j+n},\overline{i+n}}\) 应为 \(E_{\bar i\bar j}-E_{\overline{j+n},\overline{i+n}}\)。按印出来的式子，这些元素张成的空间对括号不封闭（[勘误 8](#/errata)）。

## 例子

\(\mathfrak{osp}(6|2)\)（\(m=3\)，\(n=1\)）：\(\rho=(-2\mid2,1,0)\)。\(\beta=\delta_1+\epsilon_1\) 的 atypical 条件是 \(a-3+1=b_1+3-1\)，即 \(a=b_1+4\)，与 Example 10 一致。

## 在形式化里

可信定义在 `lean/OddSingularVector/Defs/OSP.lean`，文件头有与论文记号的对照。Lean 里的 \(N,M\) 就是论文 §2.4 的 \(n,m\)；`odd = false` 是 \(\mathfrak{osp}(2M|2N)\)，`odd = true` 是 \(\mathfrak{osp}(2M+1|2N)\)。

- 生成元是论文 §2.4 的根向量与 Cartan 元，写成矩阵：\(T_{a,b}\)（权 \(\epsilon_a-\epsilon_b\)，它们张成一份 \(\mathfrak{gl}(N|M)\)）、\(P_{a,b}\)、\(Q_{a,b}\)（权 \(\pm(\epsilon_a+\epsilon_b)\)），奇数情形再加 \(R^\pm_a\)（权 \(\pm\epsilon_a\)），这里 \(\epsilon_a\) 统一记 \(\delta\) 与 \(\epsilon\)。\(e_{\delta_i-\delta_j}\) 用改正后的减号（勘误 8）；\(\mathfrak{osp}(2m+1|2n)\) 的根向量论文没有印，取与其余生成元保持同一个双线性型的那一组。
- \(U(\mathfrak{osp})\) 是这些符号上的自由代数，模去矩阵之间的线性关系，以及“超交换子等于矩阵的超括号”。结构常数不手写，由矩阵算出，所以读者只需核对那些矩阵。
- Verma 模、被 \(\mathfrak n^+\) 零化、权的定义与 \(\mathfrak{gl}\) 的同样构造；正根向量是 \(T_{a,b}\)（\(a<b\)）、全部 \(P_{a,b}\) 与 \(R^+_a\)。

这些定义由仓库里的 `lean/scripts/check_osp.py` 用计算核对过（[计算](#/computations?at=osp-definitions)，不是证明）。在 Lean 里没有作为一条定理证明的是：这些矩阵的张成对括号封闭。Proposition 9 的证明用到并证了其中九类括号；另外，把 \(\mathfrak{osp}\) 放进 \(\mathfrak{gl}(V)\)，这些矩阵给出 \(U(\mathfrak{osp})\) 在 Fock 空间上的一个表示，Verma 模因此非零（[存在性](#/lean/item/prop-9-singular)）。

## 在论文中的作用

§2.4 用它检验 Conjecture 8：\(\delta_s-\epsilon_t\) 型有与 \(\mathfrak{gl}\) 相同的公式（Proposition 9）；\(\delta_s+\epsilon_t\) 型只有 Example 10 一个例子。这一类根的一维性后来在 Lean 里证明了，用的是同一套定义（[[conjecture-8]]）。论文之外的 [[chain-formula]] 对两类根给出同一个公式，也建立在这套定义上。

## 出处

- LLW 2019 §2.4。
- Cheng–Wang 2012 Ch. 1。
