## Definition

A Lie superalgebra is a \(\mathbb Z/2\)-graded vector space \(\mathfrak g=\mathfrak g_{\bar0}\oplus\mathfrak g_{\bar1}\) with a bilinear bracket \([\cdot,\cdot]\) satisfying \([\mathfrak g_{\bar a},\mathfrak g_{\bar b}]\subseteq\mathfrak g_{\bar a+\bar b}\), and such that for homogeneous elements \(x,y,z\)

\[
[x,y]=-(-1)^{|x||y|}[y,x],\qquad [x,[y,z]]=[[x,y],z]+(-1)^{|x||y|}[y,[x,z]].
\]

Here \(|x|\in\{0,1\}\) is the parity of \(x\). The space \(\mathfrak g_{\bar0}\) is an ordinary Lie algebra, and \(\mathfrak g_{\bar1}\) is a module over it.

## Intuition

There is only one rule: exchanging two odd elements costs an extra minus sign (the sign rule). So the bracket of two odd elements is symmetric, \([x,y]=[y,x]\), and \([x,x]\) is in general not zero. For matrices the bracket is the supercommutator \(XY-(-1)^{|X||Y|}YX\).

## Examples

- The basic example is [[gl-mn|\(\mathfrak{gl}(m|n)\)]]: block matrices \(\begin{pmatrix}A&B\\C&D\end{pmatrix}\), where the diagonal blocks are even and the off-diagonal blocks are odd.
- \(\mathfrak{gl}(1|1)\): basis \(E_{\bar1\bar1},E_{11}\) (even) and \(E_{\bar11},E_{1\bar1}\) (odd). The bracket of the two odd elements is \([E_{\bar11},E_{1\bar1}]=E_{\bar11}E_{1\bar1}+E_{1\bar1}E_{\bar11}=E_{\bar1\bar1}+E_{11}\), the identity matrix, which is a central element.
- The [[osp|orthosymplectic Lie superalgebra \(\mathfrak{osp}(M|2n)\)]]: the operators preserving an even supersymmetric bilinear form.

## Role in the paper

All computations in the paper take place in \(\mathfrak{gl}(m|n)\) and \(\mathfrak{osp}\). The sign rule determines the sign of every term in the proof of formula (7). Mathlib has no structure for Lie superalgebras. The Lean formalization does not define general Lie superalgebras. It writes down the generators and relations of \(U(\mathfrak{gl}(m|n))\) directly (see [[enveloping-algebra]]).

## Sources

- Cheng–Wang 2012 Ch. 1.
- LLW 2019 §2.1.
