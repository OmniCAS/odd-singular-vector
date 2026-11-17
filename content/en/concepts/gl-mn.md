## Definition

Take the index set \(I=\{\bar m,\overline{m-1},\dots,\bar1,1,2,\dots,n\}\) with the total order

\[
\bar m<\overline{m-1}<\cdots<\bar1<1<2<\cdots<n .
\]

Barred indices are even (\(|\bar i|=0\)), unbarred ones are odd (\(|j|=1\)). The algebra \(\mathfrak g=\mathfrak{gl}(m|n)\) has the matrix units \(E_{ij}\) (\(i,j\in I\)) as a basis. The parity of \(E_{ij}\) is \(|i|+|j|\), and the bracket is

\[
[E_{ij},E_{kl}]=\delta_{jk}E_{il}-(-1)^{(|i|+|j|)(|k|+|l|)}\delta_{li}E_{kj}.
\]

It has a \(\mathbb Z\)-grading \(\mathfrak g=\mathfrak g_{-1}\oplus\mathfrak g_0\oplus\mathfrak g_1\): \(\mathfrak g_0\) consists of the two diagonal blocks (this is the even part), \(\mathfrak g_1\) is the upper right block, and \(\mathfrak g_{-1}\) is the lower left block. The subalgebra \(\mathfrak h\) consists of the diagonal matrices, and \(\mathfrak n^\pm\) are the strictly upper (lower) triangular matrices with respect to the total order on \(I\).

## Intuition

Think of \(\mathfrak{gl}(m|n)\) as \((m+n)\times(m+n)\) matrices whose first \(m\) rows (columns) are even. The paper numbers the even indices backwards (\(\bar m\) comes first). Then the only odd simple root is \(\delta_1-\epsilon_1\), between the adjacent indices \(\bar1,1\), and the two ends \(\bar s,t\) of a root \(\delta_s-\epsilon_t\) are \(s\) steps and \(t\) steps away from the dividing line.

## Example

\(\mathfrak{gl}(2|1)\): \(I=\{\bar2<\bar1<1\}\). The even part is spanned by \(E_{\bar2\bar2},E_{\bar2\bar1},E_{\bar1\bar2},E_{\bar1\bar1},E_{11}\), and the odd part by \(E_{\bar21},E_{\bar11},E_{1\bar2},E_{1\bar1}\). The subalgebra \(\mathfrak n^+\) is spanned by \(E_{\bar2\bar1},E_{\bar21},E_{\bar11}\).

## Positions in Lean

Lean does not use \(I\). It uses positions \(0,1,\dots,m+n-1\) (`Idx m n = Fin (m + n)`): position \(p<m\) is \(\overline{m-p}\), and position \(m+j-1\) is \(j\). The order of positions is the order of \(I\), the first \(m\) positions are even, and \(\mathfrak n^+\) is spanned by \(E_{pq}\) (\(p<q\)). A root \(\beta=\delta_s-\epsilon_t\) corresponds to a pair of positions \(p=m-s<m\le q=m+t-1\). The full table of correspondences is in [How to read the Lean statements](#/lean-reading).

## Role in the paper

All notation in the paper rests on this total order: the subset \(J\) in formula (5) is taken between \(\bar s\) and \(t\), and the monomials in (7) descend along this order.

## Sources

- LLW 2019 §2.1.
- Lean: the explanatory comment at the start of `lean/OddSingularVector/Defs/GL.lean`.
