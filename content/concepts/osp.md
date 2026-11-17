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

## 在论文中的作用

§2.4 用它检验 Conjecture 8：\(\delta_s-\epsilon_t\) 型有与 \(\mathfrak{gl}\) 相同的公式（Proposition 9）；\(\delta_s+\epsilon_t\) 型只有 Example 10 一个例子。

## 出处

- LLW 2019 §2.4。
- Cheng–Wang 2012 Ch. 1。
