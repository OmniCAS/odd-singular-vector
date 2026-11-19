## Definition

\(\mathfrak{osp}(M|2n)\) is the Lie superalgebra of operators on \(\mathbb C^{M|2n}\) preserving an even, supersymmetric, non-degenerate bilinear form. Its even part is \(\mathfrak{so}(M)\oplus\mathfrak{sp}(2n)\). A point of notation: in \(\mathfrak{osp}(2m|2n)\) and \(\mathfrak{osp}(2m+1|2n)\), \(m\) is the rank of the orthogonal part (\(\epsilon_1,\dots,\epsilon_m\)) and \(n\) the rank of the symplectic part (\(\delta_1,\dots,\delta_n\)); this is not the meaning of \(m,n\) in \(\mathfrak{gl}(m|n)\). In §2.4 the paper takes for \(\mathfrak{osp}(2m|2n)\) the standard simple roots

\[
\Pi=\{\delta_{i+1}-\delta_i,\ \delta_1-\epsilon_1,\ \epsilon_j-\epsilon_{j+1},\ \epsilon_{m-1}+\epsilon_m\},
\]

the positive roots are \(\delta_i\pm\delta_j\ (i>j)\), \(\delta_i\pm\epsilon_k\), \(\epsilon_k\pm\epsilon_l\ (k<l)\), \(2\delta_i\), and \(\rho=(n-m,\dots,2-m,1-m\mid m-1,m-2,\dots,0)\). The odd positive roots \(\delta_i\pm\epsilon_k\) are all isotropic. The weight \(\lambda=(a_n,\dots,a_1\mid b_1,\dots,b_m)\) is \((\delta_s\pm\epsilon_t)\)-atypical if and only if

\[
a_s-m+s=\pm(b_t+m-t).
\]

## Two points of notation to correct

- The paper says "regard \(\mathfrak g\) as a subalgebra of \(\mathfrak{gl}(2m|2n)\)". By its own convention that barred indices come first and are even, the table has \(2n\) barred indices, so it should be \(\mathfrak{gl}(2n|2m)\). The two are isomorphic; only the notation is inconsistent ([Erratum 7](#/errata)).
- In the table of root vectors, \(e_{\delta_i-\delta_j}=E_{\bar i\bar j}+E_{\overline{j+n},\overline{i+n}}\) should be \(E_{\bar i\bar j}-E_{\overline{j+n},\overline{i+n}}\). As printed, the space spanned by these elements is not closed under the bracket ([Erratum 8](#/errata)).

## Example

\(\mathfrak{osp}(6|2)\) (\(m=3\), \(n=1\)): \(\rho=(-2\mid2,1,0)\). The atypicality condition for \(\beta=\delta_1+\epsilon_1\) is \(a-3+1=b_1+3-1\), that is, \(a=b_1+4\), in agreement with Example 10.

## In the formalization

The trusted definitions are in `lean/OddSingularVector/Defs/OSP.lean`; its header has a dictionary with the paper's notation. Lean's \(N,M\) are the \(n,m\) of §2.4 of the paper; `odd = false` is \(\mathfrak{osp}(2M|2N)\) and `odd = true` is \(\mathfrak{osp}(2M+1|2N)\).

- The generators are the root vectors and Cartan elements of §2.4 of the paper, written as matrices: \(T_{a,b}\) (weight \(\epsilon_a-\epsilon_b\); they span a copy of \(\mathfrak{gl}(N|M)\)), \(P_{a,b}\), \(Q_{a,b}\) (weights \(\pm(\epsilon_a+\epsilon_b)\)), and in the odd case also \(R^\pm_a\) (weights \(\pm\epsilon_a\)); here \(\epsilon_a\) stands for both the \(\delta\) and the \(\epsilon\). \(e_{\delta_i-\delta_j}\) has the corrected minus sign (erratum 8); the paper does not print the root vectors of \(\mathfrak{osp}(2m+1|2n)\), and the formalization takes those that preserve the same bilinear form as the other generators.
- \(U(\mathfrak{osp})\) is the free algebra on these symbols modulo the linear relations among the matrices and "the supercommutator equals the super bracket of the matrices". No structure constants are written by hand; they are computed from the matrices, so a reader only has to check those matrices.
- Verma modules, being annihilated by \(\mathfrak n^+\), and weights are defined as for \(\mathfrak{gl}\); the positive root vectors are the \(T_{a,b}\) (\(a<b\)), all \(P_{a,b}\) and the \(R^+_a\).

These definitions are checked by computation with `lean/scripts/check_osp.py` in the repository ([computation](#/computations?at=osp-definitions), not a proof). Not proved in Lean as a single theorem: that the span of these matrices is closed under brackets. The proof of Proposition 9 uses, and proves, brackets of nine kinds among them; moreover, placing \(\mathfrak{osp}\) inside \(\mathfrak{gl}(V)\), these matrices give a representation of \(U(\mathfrak{osp})\) on a Fock space, so the Verma module is non-zero ([existence](#/lean/item/prop-9-singular)).

## Role in the paper

§2.4 uses it to test Conjecture 8: roots of type \(\delta_s-\epsilon_t\) have the same formula as in \(\mathfrak{gl}\) (Proposition 9); for type \(\delta_s+\epsilon_t\) there is only the single example, Example 10. One-dimensionality for these roots was later proved in Lean, with the same definitions ([[conjecture-8]]). The [[chain-formula]], which is not in the paper, gives one formula for both kinds of roots, built on the same definitions.

## Sources

- LLW 2019 §2.4.
- Cheng–Wang 2012 Ch. 1.
