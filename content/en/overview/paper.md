The nine-page paper of Liu–Luo–Wang (arXiv:1903.04683, Bull. Inst. Math. Acad. Sinica 14 (2019)) gives a closed formula for a singular vector in a Verma module of the general linear Lie superalgebra \(\mathfrak{gl}(m|n)\). The vector comes from an **odd** isotropic root, which has no counterpart in a Lie algebra. This page goes through the notation, the formula, the structure of the proofs and the external results the proofs use, in the order of the paper. Formulas follow the TeX source of arXiv v1. The misprints of the paper are listed separately in the [errata](#/errata), the computational checks in [computations](#/computations), and the state of the Lean formalization in [formalization](#/lean).

## What the paper proves

Take an odd positive root \(\beta=\delta_s-\epsilon_t\) and a \(\beta\)-atypical weight \(\lambda\), that is, \((\lambda+\rho,\beta)=0\).

1. **Theorem 1.** The vector \(S_{-\beta}v_\lambda^+\) given by [[formula-s|Eq. (7)]] is a [[singular-vector|singular vector]] of weight \(\lambda-\beta\) in \(M(\lambda)\), and it is unique up to a scalar. Hence \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\), which is Eq. (1). This is a super analogue of Verma's classical theorem for semisimple Lie algebras. Serganova 1996 had already shown by an indirect argument that this Hom space is nonzero.
2. **Corollary 3.** Replacing the scalars \(c_k\) in the formula by elements of \(U(\mathfrak h)\) gives an odd [[shapovalov-element|Šapovalov element]] \(\theta_\beta\).
3. **Theorem 5.** When \(\lambda\) and \(\lambda-\beta\) are both dominant integral weights, the vector descends to a singular vector in the [[kac-module|Kac module]] \(K(\lambda)\), again unique, so \(\mathrm{Hom}_{\mathfrak g}(K(\lambda-\beta),K(\lambda))=\mathbb C\). This is an older result of Serganova; here it gets a constructive proof.
4. **§2.4.** For a general basic Lie superalgebra the paper states [[conjecture-8|Conjecture 8]]. For roots of type \(\delta_s-\epsilon_t\) in \(\mathfrak{osp}\) the same formula holds (Proposition 9). For \(\delta_1+\epsilon_1\) in \(\mathfrak{osp}(6|2)\) it gives an example with 15 terms (Example 10).

## Notation and conventions

- **Indices.** \(I=\{\bar m<\dots<\bar1<1<\dots<n\}\); barred indices are even, unbarred ones are odd. The algebra \(\mathfrak g=\mathfrak{gl}(m|n)\) has basis \(E_{ij}\), and the parity of \(E_{ij}\) is \(|i|+|j|\) ([[gl-mn]]). The paper does not write out the bracket; it is the standard one: \([E_{ij},E_{kl}]=\delta_{jk}E_{il}-(-1)^{(|i|+|j|)(|k|+|l|)}\delta_{li}E_{kj}\).
- **Grading and triangular decomposition.** \(\mathfrak g=\mathfrak g_{-1}\oplus\mathfrak g_0\oplus\mathfrak g_1\). \(\mathfrak h\) is the diagonal matrices, and \(\mathfrak n^\pm\) are the strictly upper and lower triangular matrices for the total order on \(I\).
- **Roots and \(\rho\).** \((\delta_i,\delta_j)=\delta_{ij}\) and \((\epsilon_i,\epsilon_j)=-\delta_{ij}\). Among the simple roots only \(\delta_1-\epsilon_1\) is odd; every odd positive root \(\delta_i-\epsilon_p\) is isotropic. \(\rho=\sum_i i\delta_i-\sum_j j\epsilon_j-\frac{m+n+1}2\mathbf 1_{m|n}\) ([[roots-rho]]).
- **Weights.** \(\lambda=(a_m,\dots,a_1\mid b_1,\dots,b_n)\), that is, \(\lambda(E_{\bar i\bar i})=a_i\) and \(\lambda(E_{jj})=b_j\) ([[weights]]). The weight \(\lambda\) is atypical for \(\beta=\delta_s-\epsilon_t\) if and only if \(a_s+b_t+s-t=0\); this is Eq. (2) ([[atypical]]).
- **Modules.** The Verma module is \(M(\lambda)=\mathrm{Ind}_{\mathfrak h\oplus\mathfrak n^+}^{\mathfrak g}\mathbb C_\lambda\) with highest weight vector \(v_\lambda^+\). A singular vector is a nonzero vector annihilated by \(\mathfrak n^+\). The Kac module is \(K(\lambda)=\mathrm{Ind}_{\mathfrak g_0\oplus\mathfrak g_1}^{\mathfrak g}L^0(\lambda)\) for \(\lambda\) dominant integral.

## The main formula

Let \(\lambda\) be \(\beta\)-atypical.

- Eqs. (3), (4): \(c_{\overline{s-k}}=a_s-a_{s-k}+k-1\) (\(1\le k\le s-1\)) and \(c_{t-k}=b_t-b_{t-k}-k\) (\(1\le k\le t-1\)).
- Eq. (5): \(\mathcal A\) is the set of all subsets \(J=\{j_1<\dots<j_p\}\) of the indices between \(\bar s\) and \(t\); there are \(2^{s+t-2}\) of them. \(E_J=E_{t,j_p}E_{j_p,j_{p-1}}\cdots E_{j_1,\bar s}\). The \(E_J\) form a basis of the weight \(-\beta\) subspace of \(U(\mathfrak n^-)\).
- Eq. (6): \(d_J=\prod_{k\notin J}c_k\), the product over the indices between \(\bar s\) and \(t\) that are not in \(J\).
- Eq. (7): \(S_{-\beta}=\sum_{J\in\mathcal A}d_JE_J\). The longest chain (\(J\) full) has coefficient 1.

The simplest example (the first one in Example 2): \(\mathfrak{gl}(2|1)\), \(\beta=\delta_2-\epsilon_1\), \(S_{-\beta}=E_{1\bar1}E_{\bar1\bar2}+(a_2-a_1)E_{1\bar2}\).

## How the proofs go

**Singularity in Theorem 1.** It is enough to check the simple root vectors. For each simple root vector, group \(\mathcal A\) into fours according to whether two adjacent positions lie in \(J\). The contribution of each group is one vector times a scalar, and the scalar is a linear identity among the \(c\), for example \(b_{j-1}-b_j+1-c_j+c_{j-1}=0\). For the odd simple root vector \(E_{\bar11}\) the scalar is exactly \(a_s+b_t+s-t\); this is the only place in the paper where atypicality is used. The paper writes out only the cases \(E_{j-1,j}\) and \(E_{\bar11}\); the other block of the even part is said to be "completely similar", and the cases \(s=1\) or \(t=1\) "simpler".

**Uniqueness in Theorem 1.** Let \(S'=\sum z_JE_J\) be annihilated by \(\mathfrak n^+\) (acting on \(v_\lambda^+\)). Subtract a multiple of \(S\) so that the leading coefficient is zero (Eq. (8)). Then induct on \(|J|\) downwards: the first position missing from \(J\), counted down from \(t-1\), corresponds to a simple root vector, which gives an equation in which the coefficient of \(z_J\) is \(\pm1\) and all the other \(z\) are already zero. Reading off coefficients from an equality of vectors uses the PBW basis of \(M(\lambda)\) on adjacent weight spaces; the paper does not say so.

**Theorem 5.** First use (10) to write \(K(\lambda)\) as \(M(\lambda)/I_\lambda\), with \(I_\lambda\subseteq J_\lambda\). Lemma 4(1) gives the congruence (14). From \(\lambda-\beta\in P^+\) one gets \(c_{\bar i}>0\) and \(1+c_j<0\), so the coefficients are nonzero. Lemma 4(2), which uses PBW, says \(E_{t,\bar s}v\notin J_\lambda\). Uniqueness: as a \(\mathfrak g_0\)-module \(K(\lambda)=\Lambda(\mathfrak g_{-1})\otimes L^0(\lambda)\), and a \(\mathfrak g_0\)-singular vector in it must have the form \(x\otimes v+\cdots\) with \(x\ne0\). The weight \(-\beta\) subspace of \(\Lambda(\mathfrak g_{-1})\) is one-dimensional, which gives (15).

## Other basic types and Conjecture 8

§2.4 passes to a general basic Lie superalgebra. Conjecture 8 says that for an isotropic odd positive root \(\beta\) and \((\lambda+\rho,\beta)=0\), \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\). The paper notes that Musson's Šapovalov elements already give a nonzero Hom, and that the conjecture holds for \(\mathfrak{gl}(m|n)\) (Theorem 1) and for \(D(2|1;\zeta)\) (Cheng–Wang 2017). Then, for [[osp|\(\mathfrak{osp}(M|2n)\)]], it writes a table of root vectors and proves that roots of type \(\delta_s-\epsilon_t\) have the same formula ([[proposition-9|Proposition 9]]). [[example-10|Example 10]] shows that for type \(\delta_s+\epsilon_t\) the coefficients are much more complicated. The exact computations that LeanProver did for \(\mathfrak{osp}\) of small rank are in [computations](#/computations); one-dimensionality for type \(\delta_s+\epsilon_t\) in \(\mathfrak{osp}\) was later proved in Lean ([[conjecture-8]]), and so was an explicit formula for the singular vector (the [[chain-formula]], not in the paper).

## External results

| Result | Where it is used | How it is handled in the formalization |
| --- | --- | --- |
| [[super-pbw|Super PBW theorem]] | \(\{E_J\}\) is a basis; reading off coefficients in the uniqueness proof; Lemma 4(2); \(K(\lambda)\cong\Lambda(\mathfrak g_{-1})\otimes L^0(\lambda)\) | Lean proves the parts it needs: the "linearly independent" half through a concrete module, the "spanning" half by induction on rows ([[super-pbw]]) |
| Universal property of Verma modules | Singular vectors correspond one to one to homomorphisms | With the quotient definition it takes a few lines |
| (10): \(K(\lambda)=M(\lambda)/I_\lambda\) | Theorem 5 | Depends on the classical theory of finite-dimensional \(\mathfrak{gl}\)-modules; the plan is to take (10) as the definition first |
| The vectors in (11) are singular | \(I_\lambda\) is an \(\mathfrak n^-\)-submodule | An \(\mathfrak{sl}_2\) computation; checked by computation |
| Frobenius reciprocity, irreducibility of \(L^0(\lambda)\) | (15) | Can be avoided by arguing directly with singular vectors |

## The numbered items

| Item | Content | Page |
| --- | --- | --- |
| (1) | \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\) | 1 |
| (2) | Coordinate criterion for atypical | 3 |
| (3)–(7) | \(c_k\), \(\mathcal A\), \(d_J\), \(S_{-\beta}\) | 3 |
| Theorem 1 | Singular vector, unique up to a scalar | 4 |
| (8) | Normalization in the uniqueness proof | 5 |
| Example 2 | \(\delta_2-\epsilon_1\), \(\delta_3-\epsilon_1\), \(\delta_2-\epsilon_2\) | 5 |
| Corollary 3 | Odd Šapovalov element | 5 |
| (9)–(12) | Kac module, \(I_\lambda\), \(J_\lambda\) | 6 |
| Lemma 4 | \(E_{ij}v\in J_\lambda\); \(E_{t,\bar s}v\notin J_\lambda\) | 6 |
| Theorem 5 | Singular vector in the Kac module, (13) | 6 |
| (14), (15) | Two formulas in the proof of Theorem 5 | 7 |
| Remark 6, Remark 7 | Relation to Serganova; \(\lambda-\beta\in P^+\) cannot be dropped | 7 |
| Conjecture 8 | The case of basic Lie superalgebras | 7 |
| Proposition 9 | \(\delta_s-\epsilon_t\) in \(\mathfrak{osp}\) | 8 |
| Example 10 | \(\mathfrak{osp}(6|2)\), \(\delta_1+\epsilon_1\) | 9 |

Page numbers are pages of the arXiv v1 PDF. In the [paper reader](#/paper/llw-2019?side=lean), the right column lists the Lean status of each of these items; click a number to turn to that page.

## Reading order

1. Start with the notation of §2.1, especially the total order on the indices and \(\rho\). Work the examples on the [[verma-module]] page by hand for \(\mathfrak{gl}(1|1)\) and \(\mathfrak{gl}(2|1)\).
2. Read Eqs. (3)–(7) of §2.2 and Example 2. Compare with the coefficient table for \(\mathfrak{gl}(3|2)\) in [[formula-checks]] and see the shape "multiplicative in the missing positions".
3. Read the proof of Theorem 1. The three computations for singularity can be checked term by term by hand. In the uniqueness part, watch the PBW basis it assumes.
4. The Kac module of §2.3 can be read on its own; look at the example in Remark 7 first.
5. When reading Conjecture 8 in §2.4, compare the page [[conjecture-8]]: both kinds of roots of \(\mathfrak{osp}\) are proved in Lean, and so are the three exceptional types with their standard Borel subalgebras; [[osp-elimination]] and [[symbol-criterion]] are the earlier computations and the idea of the uniqueness proof.
