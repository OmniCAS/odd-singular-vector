## 陈述

把 (3)(4) 的标量换成 \(\mathbb C+\mathfrak h\subset U(\mathfrak h)\) 里的元素：

\[
C_{\overline{s-k}}=E_{\bar s\bar s}-E_{\overline{s-k},\overline{s-k}}+k-1,\qquad C_{t-k}=E_{tt}-E_{t-k,t-k}-k .
\]

**Corollary 3**（LLW 2019）. 元素

\[
\theta_\beta=\sum_{J\in\mathcal A}E_J\prod_{\bar s<k<t,\ k\notin J}C_k\ \in U(\mathfrak b^-)_{-\beta}
\]

对每个 \(\beta\)-atypical 的 \(\lambda\) 满足 \(\theta_\beta v_\lambda^+=S_{-\beta}v_\lambda^+\)，因而是一个 Šapovalov 元（\(\mathfrak b^-=\mathfrak n^-\oplus\mathfrak h\)）。

## 唯一性要改

论文还说 \(\theta_\beta\) 是满足这一性质的**唯一**元素。按字面这不成立。令

\[
\theta'=\theta_\beta+E_{t,\bar s}\,\big(E_{\bar s\bar s}+E_{tt}+s-t\big).
\]

\(E_{\bar s\bar s}+E_{tt}+s-t\) 在 \(v_\lambda^+\) 上的作用是乘 \(a_s+b_t+s-t\)，atypical 时为零，所以 \(\theta'v_\lambda^+=\theta_\beta v_\lambda^+\)；而 \(\theta'\ne\theta_\beta\)。正确的说法是：\(\theta_\beta\) 在模去左理想 \(U(\mathfrak b^-)(E_{\bar s\bar s}+E_{tt}+s-t)\) 的意义下唯一（[勘误 2](#/errata)）。

理由：由 PBW，\(U(\mathfrak b^-)_{-\beta}=\bigoplus_JE_J\,U(\mathfrak h)\)。元素 \(\sum_JE_Jf_J\) 在每个 atypical 权上零化 \(v_\lambda^+\)，当且仅当每个多项式 \(f_J\) 在超平面 \(a_s+b_t+s-t=0\) 上为零，也就是被这个一次式整除。Musson 对一般的 Šapovalov 元也是这样陈述唯一性的（模去一个左理想）。

## 例子

\(\mathfrak{gl}(2|1)\)，\(\beta=\delta_2-\epsilon_1\)：\(\theta_\beta=E_{1\bar1}E_{\bar1\bar2}+E_{1\bar2}(E_{\bar2\bar2}-E_{\bar1\bar1})\)。

## 在论文中的作用

把公式 (7) 变成与 \(\lambda\) 无关的元素。Musson 用非交换行列式给过奇 Šapovalov 元的另一种表达式（Musson 2017 Theorems 9.1、9.2）；论文说“由唯一性，两者相同”，按上面的更正，应理解为模去这个左理想相同。

## Lean 里的状态

存在部分已证并经 comparator 认证：\(\theta_\beta\)（\(C_k\) 是把 \(c_k\) 里的 \(\lambda(E_{i,i})\) 换成 \(E_{i,i}\)）对每个权满足 \(\theta_\beta v_\lambda^+=S_{-\beta}v_\lambda^+\)（`corollary_3_hwv` {{lean:corollary_3_hwv}}），所以 \(\lambda\) 是 \(\beta\)-atypical 时 \(\theta_\beta v_\lambda^+\) 是权 \(\lambda-\beta\) 的奇异向量（`corollary_3_singular` {{lean:corollary_3_singular}}；[形式化条目](#/lean/item/cor-3)）。“唯一”照原文不成立，更正后的说法没有写成 Lean；反例 \(\theta'\) 经计算核对（[计算](#/computations?at=corollary-3)）。

## 出处

- LLW 2019 Corollary 3。
- Musson 2017（论文引用的 [Mu17]）、Musson 2013。
