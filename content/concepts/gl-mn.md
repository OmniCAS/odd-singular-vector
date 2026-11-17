## 定义

取指标集 \(I=\{\bar m,\overline{m-1},\dots,\bar1,1,2,\dots,n\}\)，全序为

\[
\bar m<\overline{m-1}<\cdots<\bar1<1<2<\cdots<n .
\]

带上划线的指标为偶（\(|\bar i|=0\)），不带的为奇（\(|j|=1\)）。\(\mathfrak g=\mathfrak{gl}(m|n)\) 以矩阵单位 \(E_{ij}\)（\(i,j\in I\)）为基，\(E_{ij}\) 的奇偶性是 \(|i|+|j|\)，括号为

\[
[E_{ij},E_{kl}]=\delta_{jk}E_{il}-(-1)^{(|i|+|j|)(|k|+|l|)}\delta_{li}E_{kj}.
\]

它有 \(\mathbb Z\)-分次 \(\mathfrak g=\mathfrak g_{-1}\oplus\mathfrak g_0\oplus\mathfrak g_1\)：\(\mathfrak g_0\) 是两个对角块（就是偶部），\(\mathfrak g_1\) 是右上块，\(\mathfrak g_{-1}\) 是左下块。\(\mathfrak h\) 是对角阵，\(\mathfrak n^\pm\) 是按 \(I\) 的全序的严格上（下）三角阵。

## 直观理解

把 \(\mathfrak{gl}(m|n)\) 想成 \((m+n)\times(m+n)\) 矩阵，前 \(m\) 行（列）是偶的。论文把偶指标倒着编号（\(\bar m\) 在最前），这样唯一的奇单根就是相邻的 \(\bar1,1\) 之间的 \(\delta_1-\epsilon_1\)，而根 \(\delta_s-\epsilon_t\) 的两端 \(\bar s,t\) 离分界线分别是 \(s\) 步与 \(t\) 步。

## 例子

\(\mathfrak{gl}(2|1)\)：\(I=\{\bar2<\bar1<1\}\)。偶部由 \(E_{\bar2\bar2},E_{\bar2\bar1},E_{\bar1\bar2},E_{\bar1\bar1},E_{11}\) 张成，奇部由 \(E_{\bar21},E_{\bar11},E_{1\bar2},E_{1\bar1}\) 张成。\(\mathfrak n^+\) 由 \(E_{\bar2\bar1},E_{\bar21},E_{\bar11}\) 张成。

## Lean 里的位置记号

Lean 不用 \(I\)，而用位置 \(0,1,\dots,m+n-1\)（`Idx m n = Fin (m + n)`）：位置 \(p<m\) 是 \(\overline{m-p}\)，位置 \(m+j-1\) 是 \(j\)。位置的序就是 \(I\) 的序，前 \(m\) 个位置为偶，\(\mathfrak n^+\) 由 \(E_{pq}\)（\(p<q\)）张成。根 \(\beta=\delta_s-\epsilon_t\) 对应一对位置 \(p=m-s<m\le q=m+t-1\)。完整的对照表见[怎么读 Lean 陈述](#/lean-reading)。

## 在论文中的作用

全文的记号都建立在这个全序上：公式 (5) 的子集 \(J\) 取在 \(\bar s\) 与 \(t\) 之间，(7) 的单项式沿这个序下降。

## 出处

- LLW 2019 §2.1。
- Lean：`lean/OddSingularVector/Defs/GL.lean` 开头的对照说明。
