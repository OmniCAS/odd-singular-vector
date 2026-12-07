The theorem of the previous chapter covers the Borel subalgebras with exactly one odd simple root and a grading of depth at most 2. This chapter is about the others: **every** Borel subalgebra of \(\mathfrak{gl}(m|n)\) has the same dichotomy, with an explicit singular vector; the result carries over to the roots of other types whose support is of type A; odd reflections pass part of the conclusion to other Borel subalgebras; but for Borel subalgebras with several odd simple roots the dichotomy **fails** in general: the smallest example is in \(D(2,1;\alpha)\), where the answer for every \(\lambda\) is certified; the cause is two “branches” that do not meet, which gives infinitely many examples in \(\mathfrak{osp}(2m|2n)\). Then come the computations for all Borel subalgebras of \(\mathfrak{osp}\), \(G(3)\) and \(F(4)\), the third Borel subalgebra of \(F(4)\), \(\mathfrak{sl}(n|n)\) and \(\mathfrak{psl}(n|n)\), and the final coverage table.

Most results of this chapter are either **proved on paper** (a proof draft by LeanProver, refereed by another model instance, not checked by a human, not formalized) or **computed** (exact computation, valid for the cases computed only), and each is marked. Certified in Lean are: the two Borel subalgebras of \(\mathfrak{gl}(m|n)\) and the two of \(\mathfrak{sl}(m|n)\), \(m\ne n\) (the distinguished one and the one with the blocks exchanged, [the previous chapter](#/classification)); and the counterexample below: for the Borel subalgebra of \(D(2,1;\alpha)\) whose simple roots are all odd, the complete answer for every \(\lambda\) ([registry](#/lean/item/d21-mixed), [registry](#/lean/item/d21-mixed-all)). Notation and question as in the previous chapter: \(V_\beta(\lambda)\) is the space of vectors of \(M(\lambda)\) of weight \(\lambda-\beta\) annihilated by \(\mathfrak n^+\), the hyperplane is \(H_\beta=\{\lambda:2(\lambda+\rho,\beta)=(\beta,\beta)\}\), and “the dichotomy holds” means that for every \(\lambda\): \(V_\beta(\lambda)=0\) if \(\lambda\notin H_\beta\), and \(\dim V_\beta(\lambda)=1\) if \(\lambda\in H_\beta\). The half off the hyperplane holds for every basic type, every Borel subalgebra and every positive root (the Casimir argument, which does not use a grading).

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

**Theorem** (**certified**). Let \(\mathfrak g=D(2,1;\alpha)\), \(\alpha\ne0,-1\), \(\mathfrak b\) the Borel subalgebra whose simple roots

\[
\alpha_1=-\varepsilon_1+\varepsilon_2+\varepsilon_3,\quad \alpha_2=\varepsilon_1-\varepsilon_2+\varepsilon_3,\quad \alpha_3=\varepsilon_1+\varepsilon_2-\varepsilon_3
\]

are all odd, and \(\beta=\alpha_1+\alpha_2+\alpha_3=\varepsilon_1+\varepsilon_2+\varepsilon_3\) (an isotropic odd positive root). Then for every \(\lambda\):

\[
\dim V_\beta(\lambda)=\begin{cases}2, & \lambda=0\ \text{or}\ \lambda=\beta,\\ 1, & \lambda\in H_\beta,\ \lambda\ne0,\beta,\\ 0, & \lambda\notin H_\beta,\end{cases}
\]

and \(\dim\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))\) is the same. The three odd simple roots each satisfy the dichotomy (proved on paper). Together with the three Borel subalgebras with a single odd simple root (certified), all four Borel subalgebras of \(D(2,1;\alpha)\), all odd positive roots and all weights have a certified answer.

**Proof.** Put \(c_k=(\alpha_i,\alpha_j)\) for \(\{i,j,k\}=\{1,2,3\}\); then \(c_1+c_2+c_3=0\), every \(c_k\ne0\), and \((\beta,\alpha_i)=-c_i\). All three simple roots are isotropic, so \(\rho=0\) and \(H_\beta=\{(\lambda,\beta)=0\}\). Write \(\lambda_i=(\lambda,\alpha_i)\).

1. Zero off the hyperplane: the Casimir element.
2. The odd reflection at \(\alpha_i\) gives a Borel subalgebra with a single odd simple root (the one with \(\varepsilon_i\) first), for which the dichotomy for \(\beta\) is certified. For \(\lambda_i\ne0\) and \(\lambda_i\ne-c_i\) this reflection gives an isomorphism (previous section), so \(\dim V_\beta(\lambda)=1\) as soon as one \(i\) satisfies both conditions.
3. What remains is \(\lambda_i\in\{0,-c_i\}\) for every \(i\). Put \(T=\{i:\lambda_i=-c_i\}\); then \(0=(\lambda,\beta)=\sum_i\lambda_i=-\sum_{i\in T}c_i\). Since \(c_1+c_2+c_3=0\) and every \(c_k\ne0\), this forces \(T=\varnothing\) or \(T=\{1,2,3\}\), that is \(\lambda=0\) or \(\lambda=\beta\).
4. At these two points, solve the equations. Every vector of weight \(\lambda-\beta\) is \(w=\sum_\pi a_\pi f_{\pi(1)}f_{\pi(2)}f_{\pi(3)}v\) (sum over the six permutations); the six products span the weight space, of dimension 5, so they satisfy exactly one linear relation. With \(e_if_j=-f_je_i+\delta_{ij}h_i\), \(e_1w=0\) is the pair of equations
\(
(\lambda_1+c_1)a_{123}-(\lambda_1-c_2)a_{213}+\lambda_1a_{231}=0,\qquad (\lambda_1+c_1)a_{132}-(\lambda_1-c_3)a_{312}+\lambda_1a_{321}=0,
\)
and \(e_2w=0\), \(e_3w=0\) follow by the cyclic permutation \(1\to2\to3\to1\). At \(\lambda=0\) the six equations reduce to the three independent equations \(c_1a_{123}+c_2a_{213}=0\), \(c_1a_{132}+c_3a_{312}=0\), \(c_2a_{231}+c_3a_{321}=0\); at \(\lambda=\beta\) three remain as well. In both cases the solutions form a space of dimension 3 that contains the relation, so \(\dim V_\beta=3-1=2\). ∎

The two vectors at \(\lambda=0\) can be written down. In \(M(0)\) let

\[
w_3=(c_2f_1f_2-c_1f_2f_1)f_3v,
\]

and \(w_1\), \(w_2\) by cyclic permutation. \(e_3\) anticommutes with \(f_1,f_2\) and \(e_3f_3v=0\), so \(e_3w_3=0\); a direct computation with \(c_1+c_2+c_3=0\) gives \(e_1w_3=0\) and \(e_2w_3=0\). In the PBW basis, \(w_1\) has the coefficient \(-c_2\ne0\) at \(g_1f_1v\) (\(g_1=[f_2,f_3]\)) while \(w_3\) has none there, so \(w_1\) and \(w_3\) are linearly independent.

**Certified in Lean**: for \(\alpha\ne0,-1\), \(\lambda=0\) lies on the hyperplane and \(M(0)\) has two linearly independent singular vectors of weight \(-\beta\) ([registry](#/lean/item/d21-mixed)); and all of the theorem above: \(\beta\) lies on the hyperplane \(\{(\lambda,\beta)=0\}\), zero off the hyperplane, a line on it for \(\lambda\ne0,\beta\), exactly two-dimensional at \(\lambda=0\) and \(\lambda=\beta\), each of the three also stated for \(\mathrm{Hom}\): seven statements ([registry](#/lean/item/d21-mixed-all)). The Lean proof follows the route above: odd reflections where one applies, the six equations otherwise.

**Why.** At \(\lambda=0\) each \(f_iv\) is a singular vector, and \(M(-\alpha_i)\) has a singular vector for the even root \(\alpha_j+\alpha_k\); this gives three homomorphisms \(M(-\beta)\to M(0)\) with only one linear relation between them. In type A, two of the three odd simple roots of such a configuration are orthogonal, the corresponding \(f\)'s anticommute and the compositions coincide (the theorem above); here the three simple roots are pairwise non-orthogonal. \(\lambda=\beta\) is the symmetric other side. The next section states this mechanism in general.

**Computed** (exact, \(\lambda\) symbolic): \(D(2,1;\alpha)\) for \(\alpha=2,3,\tfrac12,\tfrac57,1,-\tfrac32,-4,\tfrac73,-\tfrac29\), with the brackets transcribed from the trusted Lean definitions: among all odd positive roots of the four Borel subalgebras, only \(\beta\) of this Borel subalgebra fails; the set of \(\lambda\) with \(\dim V_\beta(\lambda)\ge2\) is exactly \(\{0,\beta\}\), where the dimension is 2.

**How to read Conjecture 8.** The paper poses [[conjecture-8]] for Verma modules “with respect to a triangular decomposition”. Read for an arbitrary Borel subalgebra, its conclusion fails in this case. It holds for the distinguished Borel subalgebras (previous chapter) and for every Borel subalgebra of \(\mathfrak{gl}(m|n)\) (the theorem of this chapter).

## Two branches

Behind the example above there is a general mechanism (proved on paper; details in [[two-branches]]). Write \(\Lambda=\lambda+\rho\) and \(\kappa=\Lambda-\beta\). Let \(\alpha\) be an isotropic odd simple root of \(\mathfrak b\); then \((\rho,\alpha)=0\), so \((\lambda,\alpha)=(\Lambda,\alpha)\).

1. **One branch.** If \((\lambda,\alpha)=0\), then \(f_\alpha v_\lambda\) is a singular vector and gives a homomorphism \(\varphi_\alpha:M(\lambda-\alpha)\to M(\lambda)\) with image \(N_\alpha(\lambda)=U(\mathfrak n^-)f_\alpha v_\lambda\). A singular vector of \(M(\lambda-\alpha)\) outside the kernel of \(\varphi_\alpha\) is sent to a non-zero singular vector of \(M(\lambda)\). On the other side: if \(y\) is a singular vector of \(M(\lambda)\) of weight \(\lambda-\beta+\alpha\) and \((\kappa,\alpha)=0\), then \(f_\alpha y\) is a singular vector.
2. **Two branches do not meet.** If \(\alpha\ne\alpha'\) are isotropic odd simple roots with \((\alpha,\alpha')\ne0\), then
\(
U(\mathfrak n^-)f_\alpha\cap U(\mathfrak n^-)f_{\alpha'}=0,\qquad f_\alpha U(\mathfrak n^-)\cap f_{\alpha'}U(\mathfrak n^-)=0 .
\)
The point: \(g=[f_\alpha,f_{\alpha'}]\) is not zero (\([e_\alpha,g]=-(\alpha,\alpha')f_{\alpha'}\)) and commutes with \(f_\alpha\) and \(f_{\alpha'}\); compare bases in the enveloping algebra of the subalgebra spanned by \(f_\alpha,f_{\alpha'},g\), then use PBW. If \((\alpha,\alpha')=0\), the intersection is \(U(\mathfrak n^-)f_{\alpha'}f_\alpha\ne0\). In type A the two odd simple roots at the ends of the support of an odd root are orthogonal: this is the difference between the theorem above, where the dichotomy holds, and the failures here.
3. **Two branches give two dimensions.** Let \(\alpha_1\ne\alpha_2\) be as above, \((\Lambda,\alpha_1)=(\Lambda,\alpha_2)=0\), and suppose each \(M(\lambda-\alpha_i)\) has a singular vector \(z_i\) of weight \(\lambda-\beta\) outside the kernel of \(\varphi_{\alpha_i}\). Then \(\varphi_{\alpha_1}(z_1)\) and \(\varphi_{\alpha_2}(z_2)\) are linearly independent, and \(\dim V_\beta(\lambda)\ge2\). The \(\kappa\) side is symmetric: \((\kappa,\alpha_i)=0\), with \(f_{\alpha_i}y_i\).
4. **A criterion.** Suppose \(\alpha_1,\alpha_2\) have coefficient 1 in \(\beta\), and \(\gamma_i=\beta-\alpha_i\) is a positive root (necessarily even and non-isotropic) whose support is of type A. Then \(\dim V_\beta(\lambda)\ge2\) on the two affine subspaces of codimension 2 in the hyperplane
\(
Z^+=\{(\Lambda,\alpha_1)=(\Lambda,\alpha_2)=(\Lambda,\beta)=0\},\qquad Z^-=\{(\kappa,\alpha_1)=(\kappa,\alpha_2)=(\kappa,\beta)=0\}.
\)
Proof: on \(Z^+\), \(\lambda-\alpha_i\) lies on the hyperplane of \(\gamma_i\), and even roots with support of type A have the dichotomy, so \(z_i\) exists; its weight shows that it is not in the kernel of \(\varphi_{\alpha_i}\). The same on \(Z^-\).

In \(D(2,1;\alpha)\), \(\gamma_i=\alpha_j+\alpha_k\), \(Z^+=\{0\}\) and \(Z^-=\{\beta\}\).

**Transport** (proved on paper). Along a chain of odd reflections whose simple roots \(\alpha_i\) all satisfy \((\Lambda,\alpha_i)\ne0\ne(\kappa,\alpha_i)\), the dimension does not change. So the components of a failure set not contained in these hyperplanes carry over; and if the dichotomy holds for the Borel subalgebra at the end, the failure set of the one at the start lies in the union of the hyperplanes \((\Lambda,\alpha_i)=0\), \((\kappa,\alpha_i)=0\).

## A family of failures in osp(2m|2n)

**Proposition** (proved on paper). Let \(\mathfrak g=\mathfrak{osp}(2m|2n)\), \(m\ge2\), \(n\ge1\), with a Borel subalgebra whose sequence of letters ends with \(\dots\delta\,\epsilon\) (\(\delta=\delta_1\) the last \(\delta\), \(\epsilon=\epsilon_m\) the last \(\epsilon\)). For every \(\epsilon_i\) that comes before \(\delta\), \(\beta=\epsilon_i+\delta\) is an isotropic odd positive root, and \(\dim V_\beta(\lambda)\ge2\) on the two affine subspaces of codimension 2 in the hyperplane

\[
Z^+=\{(\Lambda,\epsilon_i)=(\Lambda,\delta)=(\Lambda,\epsilon)=0\},\qquad Z^-=\beta+Z^+ .
\]

Proof: the last two simple roots \(\delta-\epsilon\) and \(\delta+\epsilon\) are odd, isotropic and not orthogonal (\((\delta-\epsilon,\delta+\epsilon)=(\delta,\delta)-(\epsilon,\epsilon)\ne0\)), and both have coefficient 1 in \(\beta\); \(\gamma_1=\epsilon_i+\epsilon\) and \(\gamma_2=\epsilon_i-\epsilon\) are even positive roots with support of type A (the support of \(\gamma_1\) is the chain of the letters \(\epsilon_i,\dots,\delta,-\epsilon\), since \(\delta+\epsilon=\delta-(-\epsilon)\)). Apply the criterion of the previous section; \(\Lambda\perp\delta-\epsilon,\delta+\epsilon,\beta\) is \(\Lambda\perp\epsilon_i,\delta,\epsilon\).

\(\mathfrak{osp}(4|2)\) with the letters \(\epsilon_1\,\delta_1\,\epsilon_2\) is \(D(2,1;1)\), which gives the example of the previous section again. Odd reflections carry the failure further: the odd reflection of \(\mathfrak{osp}(6|2)\) with the letters \(\epsilon_1\,\epsilon_2\,\delta_1\,\epsilon_3\) at \(\epsilon_2-\delta_1\) gives \(\epsilon_1\,\delta_1\,\epsilon_2\,\epsilon_3\), which has only **two** odd simple roots; for \(\beta=\epsilon_1+\delta_1\) and generic points of \(Z^\pm\) this reflection is typical for \(\Lambda\) and \(\kappa\), so the failure for that Borel subalgebra is proved on paper, not only computed.

## osp computations: Borel subalgebras with several odd simple roots

Everything below is **computed**, not proved. The method: with \(\lambda\) symbolic, eliminate on the hyperplane \(H_\beta\), using a pivot only where it cannot vanish; when there is none, a linear factor of an entry splits \(H_\beta\) into cases. The cases partition \(H_\beta\) and the rank is constant on each, so the result is \(\dim V_\beta(\lambda)\) for **every** \(\lambda\), valid for the algebras computed.

**\(\mathfrak{osp}\).** The 13 algebras \(\mathfrak{osp}(3|2)\), \(\mathfrak{osp}(4|2)\), \(\mathfrak{osp}(5|2)\), \(\mathfrak{osp}(6|2)\), \(\mathfrak{osp}(7|2)\), \(\mathfrak{osp}(2|4)\), \(\mathfrak{osp}(3|4)\), \(\mathfrak{osp}(4|4)\), \(\mathfrak{osp}(5|4)\), \(\mathfrak{osp}(6|4)\), \(\mathfrak{osp}(2|6)\), \(\mathfrak{osp}(3|6)\), \(\mathfrak{osp}(2|8)\), all Borel subalgebras with the fixed even part (every interleaving of the \(\delta\)'s and \(\epsilon\)'s; for type D also those obtained by changing the sign of the last \(\epsilon\)) and all odd positive roots: 583 pairs \((\mathfrak b,\beta)\).

- 542 pairs: the dichotomy holds for every \(\lambda\);
- 41 pairs: it fails, all with \(\beta=\delta_s+\epsilon_t\);
- none undecided. An earlier round, which did not restrict to the hyperplane first, covered the 443 pairs with positive letters and left 4 undecided; of these, 1 holds and 3 fail.

There is no failure in \(\mathfrak{osp}(2|2n)\) (\(n=2,3,4\)) or in \(\mathfrak{osp}(2m+1|2)\) (\(m\le3\)). The smallest failures (letters in decreasing order):

| algebra | letters | odd simple roots | \(\beta\) | \(\lambda\) with \(\dim\ge2\) |
| --- | --- | --- | --- | --- |
| \(\mathfrak{osp}(4|2)\) | \(\epsilon_1\,\delta_1\,\epsilon_2\) | 3 | \(\delta_1+\epsilon_1\) | two points (this is \(D(2,1;1)\)) |
| \(\mathfrak{osp}(3|4)\) | \(\delta_2\,\epsilon_1\,\delta_1\) | 3 | \(\delta_2+\epsilon_1\) | two points |
| \(\mathfrak{osp}(6|2)\) | \(\epsilon_1\,\delta_1\,\epsilon_2\,\epsilon_3\) | **2** | \(\delta_1+\epsilon_1\) | four lines |
| \(\mathfrak{osp}(6|2)\) | \(\epsilon_1\,\epsilon_2\,\delta_1\,\epsilon_3\) | 3 | \(\delta_1+\epsilon_1\), \(\delta_1+\epsilon_2\) | two lines each |
| \(\mathfrak{osp}(4|4)\) | \(\delta_2\,\epsilon_1\,\delta_1\,\epsilon_2\) | 4 | \(\delta_1+\epsilon_1\); \(\delta_2+\epsilon_1\) | two lines; two points (\(\Lambda=0\) and \(\kappa=0\), dimension 3) |
| \(\mathfrak{osp}(4|4)\) | \(\epsilon_1\,\delta_2\,\delta_1\,\epsilon_2\) | 3 | \(\delta_1+\epsilon_1\), \(\delta_2+\epsilon_1\) | two lines each |
| \(\mathfrak{osp}(4|4)\) | \(\epsilon_1\,\delta_2\,\epsilon_2\,\delta_1\) | 3 | \(\delta_2+\epsilon_1\) | two lines |

Among the Borel subalgebras with positive letters, the other failures are in \(\mathfrak{osp}(5|4)\) (5 pairs), \(\mathfrak{osp}(3|6)\) (3 pairs) and \(\mathfrak{osp}(6|4)\) (19 pairs); the Borel subalgebras with a sign change add 1 pair in \(\mathfrak{osp}(4|4)\) and 3 in \(\mathfrak{osp}(6|4)\).

**The shape of the failure sets** ([[failure-set]]). The failure sets of the 41 pairs have 116 components (100 of \(\{\dim\ge2\}\), 16 of \(\{\dim\ge3\}\)). All are affine subspaces, each of the form \(\{\Lambda\perp x_1,\dots,x_r\}\) or \(\{\kappa\perp x_1,\dots,x_r\}\) with \(x_1,\dots,x_r\) three or four letters, and they come in pairs exchanged by \(\Lambda\mapsto\beta-\Lambda\). (This symmetry is what a duality for homomorphisms between Verma modules would give; we have not proved that duality in the super case and do not use it.) At the generic point of a component the dimension is 2 on 86 of them and 3 on 14 (three branches in one Borel subalgebra); at two points it is 5: \(\mathfrak{osp}(6|4)\), letters \(\epsilon_1\,\delta_2\,\epsilon_2\,\delta_1\,\epsilon_3\), \(\beta=\delta_2+\epsilon_1\), at \(\Lambda=0\) and at \(\kappa=0\).

**How this relates to two branches.**

- The criterion above applies to exactly 22 two-branch sets, which are all the instances of the \(\mathfrak{osp}(2m|2n)\) family in \(\mathfrak{osp}(4|2)\), \(\mathfrak{osp}(4|4)\), \(\mathfrak{osp}(6|2)\), \(\mathfrak{osp}(6|4)\); the dimension there is 2. There are 70 two-branch sets of dimension 2; the other 48 do not satisfy the conditions of the criterion (\(\beta-\alpha\) is \(2\delta_j\), or not a root, or \(\alpha\) has coefficient 2 in \(\beta\)), and for them the failure is computed only.
- “Every failure comes from two branches in one Borel subalgebra” is false: of the 100 components of \(\{\dim\ge2\}\), 82 do and 18 do not (two Borel subalgebras of \(\mathfrak{osp}(3|6)\), and a class of seven Borel subalgebras of \(\mathfrak{osp}(6|4)\)). There the two branches belong to two different Borel subalgebras of the class: the two non-orthogonal roots are each simple in one of them, but never simple together.
- Class by class, the data support the following (**Conjecture Q′**, computed only): suppose all odd simple roots are isotropic. For \(\lambda\in H_\beta\), take all Borel subalgebras reached from \(\mathfrak b\) by odd reflections that are typical for \(\Lambda\) and \(\kappa\) (the class of \(\mathfrak b\)), and carry their branch vectors back to \(M_{\mathfrak b}(\lambda)\) by the isomorphisms of the odd reflections; they span \(V_\beta(\lambda)\). This holds on the 116 components of \(\mathfrak{osp}\), the 20 lines of \(F(4)\) and for \(D(2,1;\alpha)\); there is no proof in general.
- An algebraic lemma (proved on paper, the lemma on adjacent Borel subalgebras in [[two-branches]]): \(U(\mathfrak n^-)f_\alpha f_\eta\cap U(\mathfrak n^-)f_{\alpha'}=0\). It does not show, for the two Borel subalgebras of \(\mathfrak{osp}(3|6)\) above, that the branch of the adjacent Borel subalgebra is linearly independent of the branch of the given one (the branch submodule of the adjacent Borel subalgebra is larger); there both the independence and the existence of the branch vectors are computed only.

## The other Borel subalgebras of G(3) and F(4)

Same method, **computed**. With the even part fixed, \(G(3)\) has 4 Borel subalgebras (the distinguished one with a single odd simple root, three with two) and \(F(4)\) has 6 ((i), (ii) and the third one with a single odd simple root; two with two; one with three).

| algebra | Borel subalgebras | pairs (Borel, odd positive root) | hold | fail |
| --- | --- | --- | --- | --- |
| \(G(3)\) | 4 | 28 | 27 | 1 |
| \(F(4)\) | 6 | 48 | 42 | 6 |

- Everything holds for the Borel subalgebras with a single odd simple root; all failures are for Borel subalgebras with more than one.
- The one failure in \(G(3)\): the Borel subalgebra with simple roots \(\epsilon_1-\epsilon_2\), \(\epsilon_2-\delta\), \(\delta\) (\(\delta\) is a non-isotropic odd simple root), \(\beta=-\epsilon_3+\delta\); the dimension is 2 exactly at two isolated weights, exchanged by \(\Lambda\mapsto\beta-\Lambda\). There \(2(\Lambda,\delta)=(\delta,\delta)\) and the singular vectors all lie in \(U(\mathfrak n^-)f_\delta v\): the failure comes from the non-isotropic simple root \(\delta\), not from two isotropic branches. The non-isotropic odd root \(\delta\) itself holds for all four Borel subalgebras.
- The 6 pairs of \(F(4)\): the failure sets are unions of lines (20 in all, dimension 2 on them), all of \(\Lambda\)- or \(\kappa\)-type, all given by two isotropic branches (16 in one Borel subalgebra, 4 class by class).

So for \(D(2,1;\alpha)\) (certified), \(G(3)\) and \(F(4)\) (computed), whether the dichotomy holds is decided for every Borel subalgebra with the fixed even part, every odd positive root and every weight.

**An aside: even roots fail too.** This project is about odd roots. Computed in passing: for Borel subalgebras with several odd simple roots, the singular vectors for an even positive root \(\gamma\) on the hyperplane \(2(\Lambda,\gamma)=(\gamma,\gamma)\) can also have dimension more than one. \(G(3)\): of 28 pairs (Borel subalgebra, even positive root), 17 hold, 7 have dimension 2 at isolated points (for two Borel subalgebras only), and the 4 pairs with \(\gamma=2\delta\) are zero on the whole hyperplane (\(2\delta\) is twice the odd root \(\delta\)); \(D(2,1;\alpha)\) (\(\alpha=2,\tfrac57\)): all 24 pairs hold; \(F(4)\), the Borel subalgebra with three odd simple roots: of 10 even positive roots, 7 hold and 3 fail. These are only recorded, not studied.

## F(4), the third Borel subalgebra

Simple roots \(\tfrac12(-\varepsilon_1+\varepsilon_2+\varepsilon_3-\delta),\ \delta,\ \varepsilon_1-\varepsilon_2,\ \varepsilon_2-\varepsilon_3\): a single odd simple root, but a grading of depth 4, outside the theorem of the previous chapter.

- **The six odd positive roots of degree 1** (those \(\tfrac12(\pm\varepsilon_1\pm\varepsilon_2\pm\varepsilon_3\pm\delta)\) with exactly one minus sign among the \(\varepsilon\)'s): proved on paper. The paper's argument for a root of degree 1 uses only that the odd simple root occurs once in \(\beta\), not the depth condition; here \([\mathfrak g_0,\mathfrak g_0]=\mathfrak{sl}(2)\oplus\mathfrak{sl}(3)\), \(\mathfrak g_{-1}\cong\mathbb C^2\boxtimes\mathbb C^3\), and the conditions it needs hold. The dichotomy holds for every \(\lambda\).
- **The two odd positive roots of degree 3**, \(\tfrac12(\varepsilon_1+\varepsilon_2+\varepsilon_3\pm\delta)\): they are positive for the Borel subalgebra (ii), which has the same even part, so by odd reflections: for every \(\lambda\), \(V_\beta(\lambda)\ne0\) if and only if \(\lambda\in H_\beta\), and the dimension is 1 for generic \(\lambda\in H_\beta\) (proved on paper); dimension 1 at every point of the hyperplane is **computed** (minors generating the unit ideal, Gröbner bases; recomputed on 2026-12-07 with the stratification above, with the same result). The present methods (odd reflections, two branches) give no proof at every point.


## sl(n|n) and psl(n|n)

Let \(n\ge2\), \(\mathfrak g=\mathfrak{gl}(n|n)\) with any Borel subalgebra, \(\mathfrak g'=\mathfrak{sl}(n|n)\) and \(\mathfrak h'=\mathfrak h\cap\mathfrak g'\). Write \(\tau\) for the supertrace as a linear form on \(\mathfrak h\): it vanishes on \(\mathfrak h'\), lies in the root lattice and is orthogonal to every root.

- **The statement graded by the root lattice** (proved on paper). \(M(\lambda)\) restricted to \(\mathfrak{sl}(n|n)\) is its Verma module \(M'(\lambda')\). Grading \(M'(\lambda')\) by the root lattice of \(\mathfrak{gl}(n|n)\), the dichotomy holds for every Borel subalgebra: the singular vectors of degree \(-\beta\) form a line if \((\lambda'+\rho,\beta)=(\beta,\beta)/2\) and are zero otherwise. The same holds for \(\mathfrak{psl}(n|n)\) (weights vanishing on the identity matrix).
- **The statement for weights** (the reduction is proved on paper). The part of \(M'(\lambda')\) of weight \((\lambda-\beta)|_{\mathfrak h'}\) is \(\bigoplus_kM(\lambda)_{\lambda-\beta-k\tau}\), so the dichotomy for weights holds if and only if \(V_{\beta+k\tau}(\lambda)=0\) for all \(k\ne0\) and all \(\lambda\). For the distinguished Borel subalgebra only \(0\le k\le n-1\) occur. The Casimir element alone does not exclude these weights: it gives the condition \((\lambda+\rho,\beta)+k\lambda(I)=0\).

**Where the exceptional weights can be** (proved on paper, distinguished Borel subalgebra). Let \(\beta=\delta_a-\epsilon_b\), \(k\ge1\), \(a_i=(\Lambda,\delta_i)\), \(c_j=(\Lambda,\epsilon_j)\), and let \(A=\{a_i\}\), \(C=\{c_j\}\) be the multisets, of \(n\) elements each. If \(V_{\beta+k\tau}(\lambda)\ne0\), one of the following holds:

1. \(a_a=c_b\) and \(A=C\) (\(\Lambda\) is atypical of degree \(n\));
2. \(k=1\), \(a_a\ne c_b\), and \(A\sqcup\{a_a-1\}=C\sqcup\{c_b-1\}\): \(A\) and \(C\) have \(n-1\) common elements, the remaining ones being \(c_b-1\in A\) and \(a_a-1\in C\);
3. \(k\ge2\), \(c_b-a_a=mk\) with a non-zero integer \(m\), \(|m|\le n-1\): for \(m>0\), \(a_a,a_a+k,\dots,a_a+(m-1)k\in A\) and \(a_a-1,a_a-1+k,\dots,a_a-1+(m-1)k\in C\); for \(m<0\), \(a_a-1-jk\in A\) and \(a_a-jk\in C\) (\(1\le j\le|m|\)); the other elements of \(A\) and \(C\) coincide.

Proof: \(\lambda\) and \(\lambda-\beta-k\tau\) must have the same central character, and the centre of \(U(\mathfrak{gl}(n|n))\) is given by the supersymmetric polynomials, so the formal sum \(D=\sum_i[a_i]-\sum_j[c_j]\) is the same for the two weights. This is a difference equation \(D(x)-D(x+k)=E(x)\) with \(E\) of four terms; solving it gives the three cases. So outside a finite union of affine subspaces (of codimension at least \(n-1\), on which \(\Lambda\) is atypical) the statement for weights of \(\mathfrak{sl}(n|n)\) and \(\mathfrak{psl}(n|n)\) holds.

- **Computed**: for \(\mathfrak{gl}(2|2)\), \(\mathfrak{gl}(3|3)\) and \(\mathfrak{gl}(4|4)\) with the distinguished Borel subalgebra, every odd positive root \(\beta\) and \(1\le k\le n-1\), the equations on the weight space \(\lambda-\beta-k\tau\) have only the zero solution, for every \(\lambda\) (\(n=4\): 48 systems with up to 48964 unknowns, eliminated with non-zero constant pivots only, so the three kinds of sets above need no separate treatment). So for \(n=2,3,4\) the dichotomy for weights holds for \(\mathfrak{sl}(n|n)\) and \(\mathfrak{psl}(n|n)\) with the distinguished Borel subalgebra. For \(n\ge5\) it is open on the three kinds of sets.
- **Other Borel subalgebras** (proved on paper, trivial). All of the above is for the distinguished Borel subalgebra, where \(\tau\) is a sum of positive roots. For another Borel subalgebra two positive odd roots can differ by \(\tau\); a difference of two roots has at most four non-zero coordinates, so this needs \(n=2\). In \(\mathfrak{gl}(2|2)\) with the parities of the basis even, odd, odd, even, the simple roots \(\varepsilon_1-\varepsilon_2\) and \(\varepsilon_3-\varepsilon_4\) differ by \(\tau\); with even, odd, even, odd, \(\varepsilon_1-\varepsilon_4\) and \(\varepsilon_2-\varepsilon_3\) do; the same for the two orders with the parities exchanged. For such a pair \(\beta_1-\beta_2=\tau\), the singular vectors of \(M'\) of the common restricted weight contain \(V_{\beta_1}(\lambda)\oplus V_{\beta_2}(\lambda)\), so they have dimension at least 2 on \(H_{\beta_1}\cap H_{\beta_2}\) (exactly 2 is not proved: for some orders \(\beta_1+\tau\) is also a sum of positive roots): a set of codimension 2 for \(\mathfrak{sl}(2|2)\), the whole hyperplane for \(\mathfrak{psl}(2|2)\). So for the four Borel subalgebras of \(\mathfrak{sl}(2|2)\) and \(\mathfrak{psl}(2|2)\) that are neither distinguished nor anti-distinguished the statement for weights **fails** (two root vectors of the same weight); it holds for the other two (computed). One case for \(\mathfrak{psl}(2|2)\) is already in the literature (see “Sources”). For \(n\ge3\) and a Borel subalgebra that is not distinguished, \(\beta+k\tau\) (\(k\ne0\)) is never a root, and nothing is known beyond the transport by odd reflections.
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
| \(\mathfrak{sl}(n|n)\), \(\mathfrak{psl}(n|n)\), weights, distinguished | computed (\(n=2,3,4\)) | computed (\(n=2,3,4\)); exceptions only on three explicit kinds of sets: on paper; \(n\ge5\) open | — |
| \(\mathfrak{sl}(2|2)\), \(\mathfrak{psl}(2|2)\), weights, the four other Borel subalgebras | — | **fails** (on paper, trivial) | — |
| \(\mathfrak{osp}\), “\(\delta\) first” and “\(\epsilon\) first” | certified | certified | certified |
| \(\mathfrak{osp}\), other Borel subalgebras, roots \(z-z'\) with support of type A | on paper | on paper | on paper |
| \(\mathfrak{osp}\), other Borel subalgebras, other odd roots | on paper | generic \(\lambda\): on paper; every \(\lambda\): **fails in general**: the family of letters ending with \(\delta\,\epsilon\) (on paper); 41 of the 583 pairs up to \(\mathfrak{osp}(6|4)\) fail, all \(\delta_s+\epsilon_t\), the others hold (computed) | — |
| \(D(2,1;\alpha)\), the three Borel subalgebras with one odd simple root | certified | certified | certified |
| \(D(2,1;\alpha)\), fourth Borel subalgebra, the three odd simple roots | on paper | on paper | on paper (\(f_\alpha v\)) |
| \(D(2,1;\alpha)\), fourth Borel subalgebra, \(\beta=\varepsilon_1+\varepsilon_2+\varepsilon_3\) | certified | **fails**: exactly 2 at \(\lambda=0\) and \(\lambda=\beta\), a line at the other points of the hyperplane (certified) | — |
| \(G(3)\), distinguished; \(F(4)\), (i) and (ii) | certified | certified | certified |
| \(F(4)\), third Borel subalgebra, the six roots of degree 1 | on paper | on paper | — |
| \(F(4)\), third Borel subalgebra, the two roots of degree 3 | on paper | computed (generic \(\lambda\): on paper) | — |
| \(G(3)\), \(F(4)\), other Borel subalgebras | zero off the hyperplane; existence where odd reflections apply (on paper); every \(\lambda\): computed | decided for every \(\lambda\) (computed): 1 of the 28 pairs of \(G(3)\) and 6 of the 48 pairs of \(F(4)\) fail, the others hold; roots with support of type A: on paper | — |

**Kac modules** (outside the question of this table). For \(\mathfrak{gl}(m|n)\) and \(\mathfrak{osp}(2|2n)\) with the distinguished Borel subalgebra and \(\lambda\in P^+\): the singular vectors of weight \(\lambda-\beta\) in the Kac module \(K(\lambda)\) form a line if \((\lambda+\rho,\beta)=0\) and \(\lambda-\beta\in P^+\), and are zero otherwise (proved on paper; a classical argument, not a new result; with a computed check). See [[theorem-5]] and [[kac-dominance]].

## The question now

The conjecture of the previous chapter (the dichotomy for every basic type, every Borel subalgebra and every odd positive root) now has this answer: it holds for every Borel subalgebra of \(\mathfrak{gl}(m|n)\) and of \(\mathfrak{sl}(m|n)\), \(m\ne n\); it holds for roots with support of type A; where odd reflections apply, “non-zero exactly on the hyperplane” holds for every \(\lambda\) and “exactly a line” for generic \(\lambda\); and for Borel subalgebras with several odd simple roots, “exactly a line” fails in general. For \(D(2,1;\alpha)\) the answer for every \(\lambda\) is certified; \(\mathfrak{osp}(2m|2n)\) has an infinite family of failures (proved on paper), and the mechanism is two branches (proved on paper); for every Borel subalgebra of \(\mathfrak{osp}\) up to \(\mathfrak{osp}(6|4)\), of \(G(3)\) and of \(F(4)\), every weight is decided (computed).

What remains:

- A proof of Conjecture Q′; a general description of the failure sets: which subspaces \(\{\Lambda\perp\dots\}\) occur, and when the dimension is 3 or 5.
- Existence of the branch vectors when \(\beta-\alpha\) is a multiple of an even root or \(\alpha\) has coefficient 2 in \(\beta\) (48 of the 70 two-branch sets of dimension 2).
- Proofs for the two roots of degree 3 of the third Borel subalgebra of \(F(4)\), and for the results on the other Borel subalgebras of \(G(3)\) and \(F(4)\).
- The statement for weights of \(\mathfrak{sl}(n|n)\) and \(\mathfrak{psl}(n|n)\): the distinguished Borel subalgebra for \(n\ge5\), on the three kinds of sets; the other Borel subalgebras for \(n\ge3\).
- That \(S_{-\beta}v\) is non-zero in \(K(\lambda)\) in Theorem 5: not written in Lean. Failures for even roots: not studied.
- The proofs on paper have not been checked by a human; the literature search is limited.

Still not treated: the uniqueness in LLW's Corollary 3 (false as printed, see [the errata](#/errata)); the strange and Cartan types; the section on Kac modules is not written in Lean.

This work closed on 2026-12-06; on 2026-12-07 it was reopened for one round on the open problems listed then (in this chapter: the complete answer for \(D(2,1;\alpha)\), two branches, the \(\mathfrak{osp}(2m|2n)\) family, the computations for Borel subalgebras with several odd simple roots, the exceptional sets of \(\mathfrak{sl}(n|n)\); and the dimension statement for Kac modules), and it is closed again; the problems above are not pursued further.

## Sources

- LLW 2019: Theorem 1, Conjecture 8, Corollary 3.
- The explicit expression of the Šapovalov elements of \(\mathfrak{gl}(m|n)\) for an arbitrary Borel subalgebra: Musson 2022, Theorem 3.7 (arXiv:2203.02813); the expressions of the same shape for the even roots of \(\mathfrak{gl}(m)\) and for the distinguished Borel subalgebra: Musson 2022, Theorems 2.3 and 2.6. That paper has no statement on the dimension, on uniqueness or on zero off the hyperplane.
- Every simple root of every Borel subalgebra satisfies \((\rho,\alpha)=(\alpha,\alpha)/2\): the book of Cheng–Wang (Prop. 1.33); the book of Musson (Cor. 8.5.4).
- The distinguished Borel subalgebra of \(D(2|1;\zeta)\): Cheng–Wang 2017, Lemma 2.3 gives singular vectors for its four odd positive roots, and uniqueness is stated in the remark after it without proof (as read in the arXiv HTML version); this does not contradict the example above, which concerns another Borel subalgebra.
- Two branches: the submodule generated by \(f_\alpha v\) (item 1) and “two branches do not meet” (item 2) are Hirota 2025, Proposition 3.24 and Lemma 5.14 (arXiv:2502.14274); this chapter uses the algebraic form \(U(\mathfrak n^-)f_\alpha\cap U(\mathfrak n^-)f_{\alpha'}\), so the proof is given again. That paper does not state a case where \(\mathrm{Hom}\) between two Verma modules of the same Borel subalgebra has dimension at least two.
- Whether the \(\mathrm{Hom}\) spaces between Verma modules have dimension at most one in general is stated as not known: Musson 2017 (arXiv:1710.10528), §2.
- The \(\mathrm{Hom}\) space of dimension two found in the literature: a Borel subalgebra of \(\mathfrak{psl}(2|2)\), caused by a two-dimensional root space (two root vectors of the same weight): Musson 2026, end of §4.9 (arXiv:2607.29155); it is one of the cases of the four other Borel subalgebras of \(\mathfrak{sl}(2|2)\), \(\mathfrak{psl}(2|2)\) above. For algebras whose root spaces are all one-dimensional (\(D(2,1;\alpha)\), \(\mathfrak{osp}\), \(G(3)\), \(F(4)\)), we did not find examples like those of this chapter in the literature we checked; the search was limited.
- Central characters and supersymmetric polynomials: standard.
- The proofs of this chapter: proof drafts by LeanProver (the paper of this repository, not checked by a human); the scripts of the computations are in `computations/borels/` and `computations/open/` of the repository, with scale and results in [the computational checks](#/computations).
