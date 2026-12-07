The theorem of the previous chapter covers the Borel subalgebras with exactly one odd simple root and a grading of depth at most 2. This chapter is about the others: **every** Borel subalgebra of \(\mathfrak{gl}(m|n)\) has the same dichotomy, with an explicit singular vector; the result carries over to the roots of other types whose support is of type A; odd reflections pass part of the conclusion to other Borel subalgebras; but for Borel subalgebras with several odd simple roots the dichotomy **fails** in general, the smallest example being in \(D(2,1;\alpha)\). At the end: the third Borel subalgebra of \(F(4)\), \(\mathfrak{sl}(n|n)\) and \(\mathfrak{psl}(n|n)\), and the final coverage table.

Most results of this chapter are either **proved on paper** (a proof draft by LeanProver, refereed by another model instance, not checked by a human, not formalized) or **computed** (exact computation, valid for the cases computed only), and each is marked. Certified in Lean are: the two Borel subalgebras of \(\mathfrak{gl}(m|n)\) and the two of \(\mathfrak{sl}(m|n)\), \(m\ne n\) (the distinguished one and the one with the blocks exchanged, [the previous chapter](#/classification)); and the lower bound in the counterexample below: for the Borel subalgebra of \(D(2,1;\alpha)\) whose simple roots are all odd, the singular vectors at \(\lambda=0\) have dimension at least two ([registry](#/lean/item/d21-mixed)). Notation and question as in the previous chapter: \(V_\beta(\lambda)\) is the space of vectors of \(M(\lambda)\) of weight \(\lambda-\beta\) annihilated by \(\mathfrak n^+\), the hyperplane is \(H_\beta=\{\lambda:2(\lambda+\rho,\beta)=(\beta,\beta)\}\), and “the dichotomy holds” means that for every \(\lambda\): \(V_\beta(\lambda)=0\) if \(\lambda\notin H_\beta\), and \(\dim V_\beta(\lambda)=1\) if \(\lambda\in H_\beta\). The half off the hyperplane holds for every basic type, every Borel subalgebra and every positive root (the Casimir argument, which does not use a grading).

## The setting: any Borel subalgebra of gl(m|n)

Take a homogeneous basis \(z_1,\dots,z_N\) of a superspace \(V\), with arbitrary parities \(|1|,\dots,|N|\), and put \(\sigma_i=(-1)^{|i|}\). The matrix units \(E_{ij}\) of \(\mathfrak g=\mathfrak{gl}(V)\) have parity \(|i|+|j|\), and

\[
[E_{ij},E_{kl}]=\delta_{jk}E_{il}-(-1)^{(|i|+|j|)(|k|+|l|)}\delta_{li}E_{kj}.
\]

\(\mathfrak h\) is the diagonal matrices, \(\mathfrak b\) the upper triangular ones, and the simple root vectors are \(e_a=E_{a,a+1}\). Write \(\varepsilon_i\) for the weight of \(z_i\), whatever its parity (elsewhere in this book the even ones are written \(\delta\) and the odd ones \(\epsilon\); this chapter does not make that distinction), take the supertrace form \((\varepsilon_i,\varepsilon_j)=\sigma_i\delta_{ij}\), and write weights as \(\lambda=(\lambda_1,\dots,\lambda_N)\). Every Borel subalgebra containing the diagonal matrices corresponds to exactly one order of the basis, so this setting covers all Borel subalgebras of \(\mathfrak{gl}(m|n)\); “all even first” and “all odd first” are the two of the previous chapter, and the others have several odd simple roots (one for each place where the parity changes between neighbours).

For \(1\le i<j\le N\) let \(\beta_{ij}=\varepsilon_i-\varepsilon_j\) (a positive root of parity \(|i|+|j|\)), put

\[
L_{ij}(\lambda)=(\lambda+\rho,\beta_{ij})-\tfrac12(\beta_{ij},\beta_{ij})=\sigma_i\lambda_i-\sigma_j\lambda_j+\sum_{i<a<j}\sigma_a,
\]

and sum over all chains \(j=i_0>i_1>\dots>i_s=i\) from \(j\) down to \(i\):

\[
w_{ij}(\lambda)=\sum_{j=i_0>i_1>\dots>i_s=i}\Big(\prod_{i<r<j,\ r\notin\{i_1,\dots,i_{s-1}\}}\sigma_r\,L_{ir}(\lambda)\Big)\,E_{i_0i_1}E_{i_1i_2}\cdots E_{i_{s-1}i_s}\,v_\lambda,\qquad w_{ii}(\lambda)=v_\lambda.
\]

The coefficient is the product of the linear forms at the positions \(r\) the chain does not visit. The chain through all positions, \(E_{j,j-1}\cdots E_{i+1,i}v_\lambda\), has coefficient \(1\), and these products are monomials for a PBW order, so \(w_{ij}(\lambda)\ne0\) for every \(\lambda\).

## The theorem

**Theorem.** Let \(\mathfrak b\) be any Borel subalgebra of \(\mathfrak{gl}(m|n)\) containing the diagonal matrices (notation as above), \(\beta=\beta_{ij}\) any positive root (even or odd) and \(\lambda\in\mathfrak h^*\). Then

(a) the vectors of weight \(\lambda-\beta\) annihilated by all \(e_a\) with \(a\ne j-1\) form the line \(\mathbb C\,w_{ij}(\lambda)\);

(b) \(e_{j-1}w_{ij}(\lambda)=\sigma_{j-1}L_{ij}(\lambda)\,w_{i,j-1}(\lambda)\);

(c) \(V_\beta(\lambda)=\mathbb C\,w_{ij}(\lambda)\) if \(2(\lambda+\rho,\beta)=(\beta,\beta)\), and \(V_\beta(\lambda)=0\) otherwise.

So for every Borel subalgebra of \(\mathfrak{gl}(m|n)\) and every odd positive root the dichotomy holds, and on the hyperplane the singular vectors are spanned by the explicit vector \(w_{ij}(\lambda)\).

**Status**: proved on paper. Also computed (not a proof): for all 63 words of parities with different first and last letters and \(N\le7\), with \(\lambda\) symbolic, elimination with constant pivots leaves one unknown, and the remaining equation is a constant times \(L\); for all 252 words with \(N\le7\), the vector \(w\) of the formula satisfies \(e_aw=0\) (\(a\le N-2\)) and (b), identically in \(\lambda\). The distinguished Borel subalgebra and the one with the blocks exchanged are certified in Lean ([the second Borel subalgebra of \(\mathfrak{gl}(m|n)\)](#/lean/item/gl-second)).

For the distinguished Borel subalgebra and odd \(\beta\), (c) on the hyperplane is [[theorem-1]] (whose vector \(S_{-\beta}v_\lambda^+\) is therefore a multiple of \(w_{ij}(\lambda)\); the two formulas have not been compared term by term), and off the hyperplane it is the certified result of the previous chapter. For even \(\beta\) and \(\mathfrak{gl}(N)\), \(w_{ij}\) is the classical lowering-operator formula: the singular vector of weight \(s_\beta\cdot\lambda\) when \((\lambda+\rho,\beta^\vee)=1\). For an arbitrary Borel subalgebra of \(\mathfrak{gl}(m|n)\) (every order of the parities) and an odd root positive for it and for the distinguished one, such an explicit expression is known: a Šapovalov element given by a sum over descending chains whose coefficients are products of linear factors; see “Sources”. That work has no statement on the dimension or on uniqueness, and none on zero off the hyperplane. What is added here is, for every \(\lambda\), the line of (a) and the recursion (b), and the dichotomy that follows from them: exactly a line at every point of the hyperplane, and zero off it. \(w_{ij}\) has the same shape as the known expression; the two have not been compared term by term, and on the hyperplane they are proportional by (c).

## An example: gl(2|2)

Take \(\mathfrak{gl}(2|2)\) with the parities of the basis even, odd, even, odd (three odd simple roots) and \(\beta=\varepsilon_1-\varepsilon_4\). Then \(L_{12}=\lambda_1+\lambda_2\), \(L_{13}=\lambda_1-\lambda_3-1\), \(L_{14}=\lambda_1+\lambda_4\), and the four chains give

\[
w=\big(E_{43}E_{32}E_{21}+(\lambda_1-\lambda_3-1)E_{42}E_{21}-(\lambda_1+\lambda_2)E_{43}E_{31}-(\lambda_1+\lambda_2)(\lambda_1-\lambda_3-1)E_{41}\big)v_\lambda,
\]

which is a singular vector exactly when \(\lambda_1+\lambda_4=0\).

## How the proof goes

The full proof is in the paper of this repository (see “Sources”); here is its outline. By the reduction to the support below we may assume \(i=1\) and \(j=N\). Write \(\beta_k=\varepsilon_1-\varepsilon_k\), \(L_k=L_{1k}\), and \(X_k(\lambda)\) for the vectors of weight \(\lambda-\beta_k\) annihilated by the \(e_a\) with \(a\le k-2\).

1. **A bijection \(X_N\to X_{N-1}\).** The \(E_{N,k}\) (\(k<N\)) span an ideal of \(\mathfrak n^-\) with zero bracket, and a vector of weight \(\lambda-\beta_N\) is uniquely \(\sum_kE_{N,k}y_k\) with \(y_k\) of weight \(\lambda-\beta_k\). It is annihilated by the \(e_a\) (\(a\le N-2\)) if and only if \(y_k\in X_k(\lambda)\) and \(y_{k-1}=\sigma_{k-1}\sigma_k\,e_{k-1}y_k\). So \(w\mapsto y_{N-1}\) is a linear bijection, and by induction \(\dim X_N(\lambda)=1\) for every \(\lambda\).
2. **The recursion \(\varphi_k=\sigma_{k-1}L_k\).** With \(\tilde w_k\) a generator of \(X_k\), \(e_{k-1}\tilde w_k=\varphi_k(\lambda)\tilde w_{k-1}\). Comparing the components at \(E_{k-1,k-2}\) gives \(\varphi_k=(\lambda-\beta_{k-1})(h_{k-1})+\sigma_{k-2}\sigma_{k-1}\varphi_{k-1}\), with \(h_{k-1}=E_{k-1,k-1}-\sigma_{k-1}\sigma_kE_{kk}\); by induction \(\varphi_k=\sigma_{k-1}L_k\).
3. **Unrolling.** Unrolling the decomposition of \(\tilde w_k\) gives the sum over chains \(w_{1k}\); this is (a) and (b). To be annihilated by \(\mathfrak n^+\) a vector must also be annihilated by \(e_{N-1}\), which multiplies \(w_{1N}\) by \(\sigma_{N-1}L_N\) and sends it to the non-zero \(w_{1,N-1}\); and \(2L_N=2(\lambda+\rho,\beta)-(\beta,\beta)\). This is (c).

## Reduction to the support; roots with support of type A

**Reduction to the support** (proved on paper). The support \(S\) of a positive root \(\beta=\sum n_\alpha\alpha\) is the set of simple roots with \(n_\alpha\ne0\). The subalgebra \(\mathfrak l_S\) spanned by \(\mathfrak h\) and the root spaces of the roots in \(\mathbb ZS\) has the simple roots \(S\), its own Borel subalgebra and Verma module \(M_{\mathfrak l}(\lambda)\). Every vector of weight \(\lambda-\beta\) lies in \(M_{\mathfrak l}(\lambda)\); it is annihilated by \(\mathfrak n^+\) if and only if it is annihilated by the positive part of \(\mathfrak l_S\); and the two hyperplanes coincide (every simple root \(\alpha\) of every Borel subalgebra satisfies \((\rho,\alpha)=(\alpha,\alpha)/2\), a standard fact). So \(V_\beta(\lambda)\) depends only on the support.

**Roots with support of type A** (proved on paper). If the roots in \(\mathbb ZS\) are exactly the \(\pm(\alpha_a+\dots+\alpha_c)\) for \(S\) suitably ordered, then \([\mathfrak l_S,\mathfrak l_S]\cong\mathfrak{sl}(p|q)\), the question reduces to the theorem above, and the dichotomy holds. This step needs the root spaces of \(\mathfrak g\) to be one-dimensional, so \(\mathfrak{psl}(2|2)\) is not included. Hence:

- \(\mathfrak{sl}(m|n)\), \(m\ne n\): the dichotomy holds for **every** Borel subalgebra, with the same vectors (the distinguished one and the one with the blocks exchanged are certified in Lean, [registry](#/lean/item/sl-second));
- \(\mathfrak{osp}(\ell|2n)\) with the Borel subalgebra given by an order \(z_1>\dots>z_k\) of the letters: every positive root \(z_a-z_c\), and \(z_a+z_k\) when \(\ell\) is even and \(z_k\) is an \(\epsilon\);
- every odd simple root of \(D(2,1;\alpha)\) and \(F(4)\), every isotropic odd simple root of \(G(3)\), and every root whose support is a chain of this kind. Some Borel subalgebras of \(G(3)\) have the non-isotropic odd simple root \(\delta\); then \(2\delta\) is a root, and the support is not of type A.

## What odd reflections carry over

Let \(\alpha\) be an isotropic odd simple root of \(\mathfrak b\) and \(\mathfrak b'\) the Borel subalgebra obtained by replacing \(\alpha\) by \(-\alpha\). For a root \(\beta\ne\alpha\) positive for \(\mathfrak b\), multiplication by \(f_\alpha\) sends \(\mathfrak b\)-singular vectors to \(\mathfrak b'\)-singular vectors and multiplication by \(e_\alpha\) sends them back, the composition being multiplication by a number depending on \(\lambda\); off two hyperplanes this is an isomorphism, and the hyperplanes \(H_\beta\) correspond (proved on paper).

**Proposition** (proved on paper). Let \(\mathfrak b\), \(\mathfrak b_0\) have the same even part, let the odd root \(\beta\) be positive for both, and let the dichotomy hold for \(\mathfrak b_0\). Then for \(\mathfrak b\):

- for **every** \(\lambda\), \(V_\beta(\lambda)\ne0\) if and only if \(\lambda\in H_\beta\);
- for generic \(\lambda\in H_\beta\) (outside finitely many hyperplanes not containing \(H_\beta\)), \(\dim V_\beta(\lambda)=1\).

Proof: go from \(\mathfrak b_0\) to \(\mathfrak b\) by a chain of odd reflections whose simple roots are never proportional to \(\beta\); the dimensions agree at generic \(\lambda\); the upper semicontinuity of the dimension then gives non-vanishing on the whole hyperplane, and the Casimir argument gives zero off it.

So the first statement (every \(\lambda\)) and the second (generic \(\lambda\)) hold for every Borel subalgebra of \(\mathfrak{osp}(\ell|2n)\) and every odd positive root, for \(\varepsilon_1+\varepsilon_2+\varepsilon_3\) and the fourth Borel subalgebra of \(D(2,1;\alpha)\), and for the two roots of degree 3 of the third Borel subalgebra of \(F(4)\). The next section shows that “generic \(\lambda\)” cannot be replaced by “every \(\lambda\)”.

## Where the dichotomy fails: D(2,1;α)

**Proposition** (dimension at least two: **certified**; exactly two: proved on paper; also computed with two programs). Let \(\mathfrak g=D(2,1;\alpha)\), \(\alpha\ne0,-1\), let \(\mathfrak b\) be the Borel subalgebra whose simple roots

\[
\alpha_1=-\varepsilon_1+\varepsilon_2+\varepsilon_3,\quad \alpha_2=\varepsilon_1-\varepsilon_2+\varepsilon_3,\quad \alpha_3=\varepsilon_1+\varepsilon_2-\varepsilon_3
\]

are all odd, \(\beta=\alpha_1+\alpha_2+\alpha_3=\varepsilon_1+\varepsilon_2+\varepsilon_3\) (an isotropic odd positive root) and \(\lambda=0\). Then \(0\in H_\beta\), and \(\dim V_\beta(0)=2\): \(\mathrm{Hom}_{\mathfrak g}(M(-\beta),M(0))\) is two-dimensional.

Put \(c_k=(\alpha_i,\alpha_j)\) for \(\{i,j,k\}=\{1,2,3\}\); then \(c_1+c_2+c_3=0\) and every \(c_k\ne0\). All three simple roots are isotropic, so \(\rho=0\) and \(H_\beta=\{(\lambda,\beta)=0\}\) contains \(0\). In \(M(0)\) let

\[
w_3=(c_2f_1f_2-c_1f_2f_1)f_3v,
\]

and \(w_1\), \(w_2\) by cyclic permutation. \(e_3\) anticommutes with \(f_1,f_2\) and \(e_3f_3v=0\), so \(e_3w_3=0\); a direct computation with \(c_1+c_2+c_3=0\) gives \(e_1w_3=0\) and \(e_2w_3=0\). So \(w_1,w_2,w_3\in V_\beta(0)\). In the PBW basis, \(w_1\) has the coefficient \(-c_2\ne0\) at \(g_1f_1v\) (\(g_1=[f_2,f_3]\)) while \(w_3\) has none there, so \(w_1\) and \(w_3\) are linearly independent. On the other hand, the equations of \(e_1,e_2,e_3\) on the six products \(f_{\pi(1)}f_{\pi(2)}f_{\pi(3)}v\) have rank 3 and the six products satisfy one linear relation, so the dimension is exactly \(6-3-1=2\).

**Certified in Lean** ([registry](#/lean/item/d21-mixed)): for \(\alpha\ne0,-1\), \(\lambda=0\) lies on the hyperplane; \(M(0)\) has two linearly independent singular vectors of weight \(-\beta\); and there are two linearly independent homomorphisms \(M(-\beta)\to M(0)\). So “at least two” is certified; “exactly two” is the proof on paper above, and “more than a line only at \(\lambda\in\{0,\beta\}\)” is the computation below. In the Lean proof, linear independence uses an odd reflection: a map into the existing Fock model sends one of the two vectors to zero and the other to a non-zero vector.

**Why.** At \(\lambda=0\) each \(f_iv\) is a singular vector, and \(M(-\alpha_i)\) has a singular vector for the even root \(\alpha_j+\alpha_k\); this gives three homomorphisms \(M(-\beta)\to M(0)\) with only one linear relation between them. In type A, two of the three odd simple roots of such a configuration are orthogonal, the corresponding \(f\)'s anticommute and the compositions coincide (the theorem above); here the three simple roots are pairwise non-orthogonal.

**Computed** (exact, \(\lambda\) symbolic): \(D(2,1;\alpha)\) for \(\alpha=2,3,\tfrac12,\tfrac57,1,-\tfrac32,-4\), with the brackets transcribed from the trusted Lean definitions: for \(\beta=\varepsilon_1+\varepsilon_2+\varepsilon_3\), the set of \(\lambda\) with \(\dim V_\beta(\lambda)\ge2\) is exactly the two points \(\lambda=0\) and \(\lambda=\beta\), where the dimension is 2; the three odd simple roots each satisfy the dichotomy.

**How to read Conjecture 8.** The paper poses [[conjecture-8]] for Verma modules “with respect to a triangular decomposition”. Read for an arbitrary Borel subalgebra, its conclusion fails in this case. It holds for the distinguished Borel subalgebras (previous chapter) and for every Borel subalgebra of \(\mathfrak{gl}(m|n)\) (the theorem of this chapter).

## Computations for osp

Everything in this section is **computed** (exact, \(\lambda\) symbolic, elimination and Gröbner bases), not proved. Computed: all Borel subalgebras (every interleaving of the \(\delta\)'s and \(\epsilon\)'s) and all odd positive roots of \(\mathfrak{osp}(3|2)\), \(\mathfrak{osp}(4|2)\), \(\mathfrak{osp}(5|2)\), \(\mathfrak{osp}(6|2)\), \(\mathfrak{osp}(7|2)\), \(\mathfrak{osp}(2|4)\), \(\mathfrak{osp}(3|4)\), \(\mathfrak{osp}(4|4)\), \(\mathfrak{osp}(5|4)\), \(\mathfrak{osp}(6|4)\), \(\mathfrak{osp}(2|6)\), \(\mathfrak{osp}(3|6)\), \(\mathfrak{osp}(2|8)\), 443 pairs \((\mathfrak b,\beta)\) in all:

- 405 pairs: the dichotomy holds for every \(\lambda\);
- 34 pairs: it fails, all with \(\beta=\delta_s+\epsilon_t\); the failure set is a proper closed subset of \(H_\beta\) of codimension at least 2 in \(H_\beta\), in agreement with the proposition of the previous section;
- 4 pairs: undecided (too many minors for the Gröbner step), all roots \(\delta_s+\epsilon_t\) of \(\mathfrak{osp}(6|4)\) or \(\mathfrak{osp}(3|6)\).

There is no failure in \(\mathfrak{osp}(2|2n)\) (\(n=2,3,4\)) or in \(\mathfrak{osp}(2m+1|2)\) (\(m\le3\)). The smallest failing cases (letters in decreasing order):

| Algebra | Letters | Odd simple roots | \(\beta\) | \(\lambda\) with \(\dim\ge2\) |
| --- | --- | --- | --- | --- |
| \(\mathfrak{osp}(4|2)\) | \(\epsilon_1\,\delta_1\,\epsilon_2\) | 3 | \(\delta_1+\epsilon_1\) | two points (this is \(D(2,1;1)\)) |
| \(\mathfrak{osp}(3|4)\) | \(\delta_2\,\epsilon_1\,\delta_1\) | 3 | \(\delta_2+\epsilon_1\) | two points |
| \(\mathfrak{osp}(6|2)\) | \(\epsilon_1\,\delta_1\,\epsilon_2\,\epsilon_3\) | **2** | \(\delta_1+\epsilon_1\) | four lines |
| \(\mathfrak{osp}(6|2)\) | \(\epsilon_1\,\epsilon_2\,\delta_1\,\epsilon_3\) | 3 | \(\delta_1+\epsilon_1\), \(\delta_1+\epsilon_2\) | two lines each |
| \(\mathfrak{osp}(4|4)\) | \(\delta_2\,\epsilon_1\,\delta_1\,\epsilon_2\) | 4 | \(\delta_1+\epsilon_1\); \(\delta_2+\epsilon_1\) (dimension 3 at \(\lambda=0\)) | two lines; see the log |
| \(\mathfrak{osp}(4|4)\) | \(\epsilon_1\,\delta_2\,\delta_1\,\epsilon_2\) | 3 | \(\delta_1+\epsilon_1\), \(\delta_2+\epsilon_1\) | two lines each |
| \(\mathfrak{osp}(4|4)\) | \(\epsilon_1\,\delta_2\,\epsilon_2\,\delta_1\) | 3 | \(\delta_2+\epsilon_1\) | two lines |

The other failures are in \(\mathfrak{osp}(5|4)\) (5 pairs), \(\mathfrak{osp}(3|6)\) (3) and \(\mathfrak{osp}(6|4)\) (16). So the dichotomy already fails for a Borel subalgebra with only two odd simple roots (\(\mathfrak{osp}(6|2)\), computed).

## F(4), the third Borel subalgebra

Simple roots \(\tfrac12(-\varepsilon_1+\varepsilon_2+\varepsilon_3-\delta),\ \delta,\ \varepsilon_1-\varepsilon_2,\ \varepsilon_2-\varepsilon_3\): a single odd simple root, but a grading of depth 4, outside the theorem of the previous chapter.

- **The six odd positive roots of degree 1** (those \(\tfrac12(\pm\varepsilon_1\pm\varepsilon_2\pm\varepsilon_3\pm\delta)\) with exactly one minus sign among the \(\varepsilon\)'s): proved on paper. The paper's argument for a root of degree 1 uses only that the odd simple root occurs once in \(\beta\), not the depth condition; here \([\mathfrak g_0,\mathfrak g_0]=\mathfrak{sl}(2)\oplus\mathfrak{sl}(3)\), \(\mathfrak g_{-1}\cong\mathbb C^2\boxtimes\mathbb C^3\), and the conditions it needs hold. The dichotomy holds for every \(\lambda\).
- **The two odd positive roots of degree 3**, \(\tfrac12(\varepsilon_1+\varepsilon_2+\varepsilon_3\pm\delta)\): they are positive for the Borel subalgebra (ii), which has the same even part, so by odd reflections: for every \(\lambda\), \(V_\beta(\lambda)\ne0\) if and only if \(\lambda\in H_\beta\), and the dimension is 1 for generic \(\lambda\in H_\beta\) (proved on paper); dimension 1 at every point of the hyperplane is **computed** (minors generating the unit ideal, Gröbner bases).

## sl(n|n) and psl(n|n)

Let \(n\ge2\), \(\mathfrak g=\mathfrak{gl}(n|n)\) with any Borel subalgebra, \(\mathfrak g'=\mathfrak{sl}(n|n)\) and \(\mathfrak h'=\mathfrak h\cap\mathfrak g'\). Write \(\tau\) for the supertrace as a linear form on \(\mathfrak h\): it vanishes on \(\mathfrak h'\), lies in the root lattice and is orthogonal to every root.

- **The statement graded by the root lattice** (proved on paper). \(M(\lambda)\) restricted to \(\mathfrak{sl}(n|n)\) is its Verma module \(M'(\lambda')\). Grading \(M'(\lambda')\) by the root lattice of \(\mathfrak{gl}(n|n)\), the dichotomy holds for every Borel subalgebra: the singular vectors of degree \(-\beta\) form a line if \((\lambda'+\rho,\beta)=(\beta,\beta)/2\) and are zero otherwise. The same holds for \(\mathfrak{psl}(n|n)\) (weights vanishing on the identity matrix).
- **The statement for weights** (the reduction is proved on paper). The part of \(M'(\lambda')\) of weight \((\lambda-\beta)|_{\mathfrak h'}\) is \(\bigoplus_kM(\lambda)_{\lambda-\beta-k\tau}\), so the dichotomy for weights holds if and only if \(V_{\beta+k\tau}(\lambda)=0\) for all \(k\ne0\) and all \(\lambda\). For the distinguished Borel subalgebra only \(0\le k\le n-1\) occur.
- **Computed**: for \(\mathfrak{gl}(2|2)\) and \(\mathfrak{gl}(3|3)\) with the distinguished Borel subalgebra, every odd positive root \(\beta\) and \(1\le k\le n-1\), the equations on the weight space \(\lambda-\beta-k\tau\) (of dimension up to 185) have only the zero solution, for every \(\lambda\). So the dichotomy for weights holds for \(\mathfrak{sl}(2|2)\), \(\mathfrak{sl}(3|3)\), \(\mathfrak{psl}(2|2)\), \(\mathfrak{psl}(3|3)\) with their distinguished Borel subalgebras. For general \(n\) this is open. The Casimir element alone does not exclude these weights: it gives the condition \((\lambda+\rho,\beta)+k\lambda(I)=0\).
- For \(\mathfrak{sl}(1|1)\) the statement for weights fails trivially: \(\beta=\tau\) restricts to zero on \(\mathfrak h'\).

## The final coverage table

“Certified” = a Lean proof accepted by comparator; “on paper” = a complete proof in prose, not in Lean, not checked by a human; “computed” = an exact computation, valid for the cases computed only. The cell-by-cell details are in [the previous chapter](#/classification).

| Case | \(V_\beta(\lambda)\ne0\Leftrightarrow\lambda\in H_\beta\) | Exactly a line everywhere on \(H_\beta\) | Explicit vector |
| --- | --- | --- | --- |
| \(\mathfrak{gl}(m|n)\), the distinguished Borel and the one with the blocks exchanged | certified | certified | certified |
| \(\mathfrak{gl}(m|n)\), every other Borel subalgebra | on paper | on paper | on paper (\(w_{ij}\)) |
| \(\mathfrak{sl}(m|n)\), \(m\ne n\), the distinguished Borel and the one with the blocks exchanged | certified | certified | certified |
| \(\mathfrak{sl}(m|n)\), \(m\ne n\), every other Borel subalgebra | on paper | on paper | on paper |
| \(\mathfrak{sl}(n|n)\), \(\mathfrak{psl}(n|n)\), graded by the root lattice | on paper | on paper | on paper |
| \(\mathfrak{sl}(n|n)\), \(\mathfrak{psl}(n|n)\), weights, \(n=2,3\), distinguished | computed | computed | — |
| \(\mathfrak{osp}\), “\(\delta\) first” and “\(\epsilon\) first” | certified | certified | certified |
| \(\mathfrak{osp}\), other Borel subalgebras, roots \(z-z'\) with support of type A | on paper | on paper | on paper |
| \(\mathfrak{osp}\), other Borel subalgebras, other odd roots | on paper | generic \(\lambda\): on paper; every \(\lambda\): **fails in general** (34 of 443 computed pairs fail, all \(\delta_s+\epsilon_t\)), holds in the other computed pairs | — |
| \(D(2,1;\alpha)\), the three Borel subalgebras with one odd simple root | certified | certified | certified |
| \(D(2,1;\alpha)\), fourth Borel subalgebra, the three odd simple roots | on paper | on paper | on paper (\(f_\alpha v\)) |
| \(D(2,1;\alpha)\), fourth Borel subalgebra, \(\beta=\varepsilon_1+\varepsilon_2+\varepsilon_3\) | on paper | **fails**: dimension at least 2 at \(\lambda=0\) (certified); exactly 2 (on paper); exactly at \(\lambda\in\{0,\beta\}\) (computed) | — |
| \(G(3)\), distinguished; \(F(4)\), (i) and (ii) | certified | certified | certified |
| \(F(4)\), third Borel subalgebra, the six roots of degree 1 | on paper | on paper | — |
| \(F(4)\), third Borel subalgebra, the two roots of degree 3 | on paper | computed (generic \(\lambda\): on paper) | — |
| \(G(3)\), \(F(4)\), other Borel subalgebras | zero off the hyperplane; existence where odd reflections apply | open (except roots with support of type A) | — |

Still not treated: Kac modules; the uniqueness in LLW's Corollary 3 (false as printed, see [the errata](#/errata)); the strange and Cartan types. This work closed on 2026-12-06, and these are not pursued further.

## The question now

The conjecture of the previous chapter (the dichotomy for every basic type, every Borel subalgebra and every odd positive root) now has an answer: it holds for every Borel subalgebra of \(\mathfrak{gl}(m|n)\) and of \(\mathfrak{sl}(m|n)\), \(m\ne n\); it holds for roots with support of type A; where odd reflections apply, “non-zero exactly on the hyperplane” holds for every \(\lambda\) and “exactly a line” for generic \(\lambda\); and for Borel subalgebras with several odd simple roots, “exactly a line” fails in general (\(D(2,1;\alpha)\): dimension at least two certified, exactly two proved on paper; \(\mathfrak{osp}\): computed).

What remains is this: for a Borel subalgebra with several odd simple roots outside type A, describe the set of \(\lambda\in H_\beta\) with \(\dim V_\beta(\lambda)\ge2\). In the computed examples it is where several simple root vectors \(f_\alpha v_\lambda\), or vectors built from them, are singular at the same time. Further: the other Borel subalgebras of \(G(3)\) and \(F(4)\); the statement for weights of \(\mathfrak{sl}(n|n)\) for general \(n\); and a human check of the proofs on paper.

## Sources

- LLW 2019: Theorem 1, Conjecture 8, Corollary 3.
- The explicit expression of the Šapovalov elements of \(\mathfrak{gl}(m|n)\) for an arbitrary Borel subalgebra: Musson 2022, Theorem 3.7 (arXiv:2203.02813); the expressions of the same shape for the even roots of \(\mathfrak{gl}(m)\) and for the distinguished Borel subalgebra: Musson 2022, Theorems 2.3 and 2.6. That paper has no statement on the dimension, on uniqueness or on zero off the hyperplane.
- Every simple root of every Borel subalgebra satisfies \((\rho,\alpha)=(\alpha,\alpha)/2\): the book of Cheng–Wang (Prop. 1.33); the book of Musson (Cor. 8.5.4).
- The distinguished Borel subalgebra of \(D(2|1;\zeta)\): Cheng–Wang 2017, Lemma 2.3 gives singular vectors for its four odd positive roots, and uniqueness is stated in the remark after it without proof (as read in the arXiv HTML version); this does not contradict the example above, which concerns another Borel subalgebra.
- The proofs of this chapter: Section 9 of the paper of this repository (proof drafts by LeanProver, not checked by a human); the scripts and logs of the computations are in the project directory (not on this site).
