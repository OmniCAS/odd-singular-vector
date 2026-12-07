## Statement

Let \(\mathfrak g\) be a basic Lie superalgebra, \(\mathfrak b=\mathfrak h\oplus\mathfrak n^+\) a Borel subalgebra, \(M(\lambda)\) its Verma module and \(v=v_\lambda\). Let \(\beta\) be an odd positive root, \(\Lambda=\lambda+\rho\) and \(\kappa=\Lambda-\beta\). For an isotropic odd simple root \(\alpha\) take \(e_\alpha,f_\alpha\) with \([e_\alpha,f_\alpha]=h_\alpha\), \(f_\alpha^2=0\); then \((\rho,\alpha)=0\).

**Lemma 1 (one branch).** Let \(\mathfrak n'^-\) be the sum of the root spaces of \(\mathfrak n^-\) other than \(\mathfrak g_{-\alpha}\), and \(U'=U(\mathfrak n'^-)\).

(a) \(\mathfrak n'^-\) is a subalgebra and \(U(\mathfrak n^-)=U'\oplus U'f_\alpha=U'\oplus f_\alpha U'\); right multiplication by \(f_\alpha\) has kernel \(U(\mathfrak n^-)f_\alpha\), left multiplication by \(f_\alpha\) has kernel \(f_\alpha U(\mathfrak n^-)\).

(b) If \((\lambda,\alpha)=0\), then \(f_\alpha v\) is a singular vector, and the homomorphism \(\varphi_\alpha:M(\lambda-\alpha)\to M(\lambda)\), \(v_{\lambda-\alpha}\mapsto f_\alpha v\), has image \(N_\alpha(\lambda)=U(\mathfrak n^-)f_\alpha v\) and kernel \(N_\alpha(\lambda-\alpha)\). More generally, if \(y\) is a singular vector of weight \(\mu\) in any module and \((\mu,\alpha)=0\), then \(f_\alpha y\) is a singular vector.

**Lemma 2 (two branches do not meet).** Let \(\alpha\ne\alpha'\) be isotropic odd simple roots with \((\alpha,\alpha')\ne0\). Then

\[
U(\mathfrak n^-)f_\alpha\cap U(\mathfrak n^-)f_{\alpha'}=0,\qquad f_\alpha U(\mathfrak n^-)\cap f_{\alpha'}U(\mathfrak n^-)=0 .
\]

**Proposition 3 (two branches give two dimensions).** Let \(\alpha_1,\alpha_2\) be as in Lemma 2.

- (\(\Lambda\) side) If \((\lambda,\alpha_i)=0\) and \(M(\lambda-\alpha_i)\) has a singular vector \(z_i\notin N_{\alpha_i}(\lambda-\alpha_i)\) of weight \(\mu\) (\(i=1,2\)), then \(\varphi_{\alpha_1}(z_1)\) and \(\varphi_{\alpha_2}(z_2)\) are linearly independent singular vectors of weight \(\mu\) in \(M(\lambda)\), and \(\dim\mathrm{Hom}(M(\mu),M(\lambda))\ge2\).
- (\(\kappa\) side) If \((\mu,\alpha_i)=0\) and \(M(\lambda)\) has a singular vector \(y_i\notin f_{\alpha_i}M(\lambda)\) of weight \(\mu+\alpha_i\) (\(i=1,2\)), then \(f_{\alpha_1}y_1\) and \(f_{\alpha_2}y_2\) are linearly independent singular vectors of weight \(\mu\).

**Corollary 4 (a criterion).** Let \(\alpha_1,\alpha_2\) be as in Lemma 2, both with coefficient 1 in \(\beta\), such that \(\gamma_i=\beta-\alpha_i\) is a positive root (necessarily even and non-isotropic) and, for every \(\nu\) with \(2(\nu+\rho,\gamma_i)=(\gamma_i,\gamma_i)\), \(M(\nu)\) has a non-zero singular vector of weight \(\nu-\gamma_i\) (this holds when the support of \(\gamma_i\) is of type A). Then the singular vectors of weight \(\lambda-\beta\) have dimension at least two on

\[
Z^+=\{(\Lambda,\alpha_1)=(\Lambda,\alpha_2)=(\Lambda,\beta)=0\},\qquad Z^-=\{(\kappa,\alpha_1)=(\kappa,\alpha_2)=(\kappa,\beta)=0\}.
\]

**Lemma 5 (two adjacent Borel subalgebras).** Let \(\eta,\alpha'\) be isotropic odd simple roots of \(\mathfrak b\) with \((\eta,\alpha')\ne0\), and \(\alpha\) an isotropic odd positive root with \((\alpha,\alpha')\ne0\) such that \(\alpha+\eta\), \(\alpha-\alpha'\) and \(\alpha+\alpha'+\eta\) are not roots. Then \(U(\mathfrak n^-)f_\alpha f_\eta\cap U(\mathfrak n^-)f_{\alpha'}=0\). This is an algebraic lemma only: if \((\Lambda,\eta)\ne0\) and \(\alpha\) is simple in \(r_\eta(\mathfrak b)\), the branch of \(r_\eta(\mathfrak b)\) is \(U(\mathfrak n^-_{r_\eta(\mathfrak b)})f_\alpha f_\eta v\), which is larger than \(U(\mathfrak n^-)f_\alpha f_\eta v\), so Lemma 5 does not show that it is linearly independent of a branch of \(\mathfrak b\); the independence in the example below is computed.

Status: Lemmas 1–5, Proposition 3 and Corollary 4 are **proved on paper** (not checked by a human, not written in Lean). The dimension two at the two points that Corollary 4 gives in \(D(2,1;\alpha)\) is certified in Lean (the Lean proof there solves the equations directly; it does not use this corollary).

## Proof

**Lemma 1.** A sum of two positive roots is not the simple root \(\alpha\), so \(\mathfrak n'^-\) is a subalgebra. Take an ordered basis of \(\mathfrak n^-\) with \(f_\alpha\) last (or first); by PBW, the monomials \(m\) and \(mf_\alpha\) (or \(f_\alpha m\)) form a basis, \(m\) running over the PBW monomials of \(\mathfrak n'^-\); \(f_\alpha^2=\tfrac12[f_\alpha,f_\alpha]=0\). So \((u_0+u_1f_\alpha)f_\alpha=u_0f_\alpha\) vanishes only if \(u_0=0\). (b): \(e_\alpha f_\alpha y=h_\alpha y-f_\alpha e_\alpha y=(\mu,\alpha)y=0\); for another simple root \(\alpha''\), \(e_{\alpha''}f_\alpha y=\pm f_\alpha e_{\alpha''}y+[e_{\alpha''},f_\alpha]y=0\) because \(\alpha''-\alpha\) is not a root. \(\varphi_\alpha(uv_{\lambda-\alpha})=uf_\alpha v\) vanishes if and only if \(uf_\alpha=0\), that is \(u\in U(\mathfrak n^-)f_\alpha\).

**Lemma 2.** Put \(g=[f_\alpha,f_{\alpha'}]=f_\alpha f_{\alpha'}+f_{\alpha'}f_\alpha\in\mathfrak g_{-\alpha-\alpha'}\). It is not zero: \([e_\alpha,g]=[h_\alpha,f_{\alpha'}]-[f_\alpha,[e_\alpha,f_{\alpha'}]]=-(\alpha,\alpha')f_{\alpha'}\ne0\). It commutes with \(f_\alpha\) and \(f_{\alpha'}\): for odd \(x\) with \([x,x]=0\), \([x,[x,y]]=\tfrac12[[x,x],y]=0\). So \(\mathfrak a=\mathbb Cf_\alpha\oplus\mathbb Cf_{\alpha'}\oplus\mathbb Cg\) is a subalgebra with \(g\) even and central, and \(U(\mathfrak a)\) has the basis \(g^k,\ g^kf_\alpha,\ g^kf_{\alpha'},\ g^kf_{\alpha'}f_\alpha\) (\(k\ge0\)). In \(U(\mathfrak a)\)

\[
U(\mathfrak a)f_\alpha=\operatorname{span}\{g^kf_\alpha,\ g^kf_{\alpha'}f_\alpha\},\qquad U(\mathfrak a)f_{\alpha'}=\operatorname{span}\{g^kf_{\alpha'},\ g^kf_\alpha f_{\alpha'}=g^{k+1}-g^kf_{\alpha'}f_\alpha\}.
\]

Comparing the coefficients of \(g^{k+1}\), \(g^kf_\alpha\), \(g^kf_{\alpha'}\), \(g^kf_{\alpha'}f_\alpha\), the two meet in zero. By PBW with a basis of \(\mathfrak a\) last, \(U(\mathfrak n^-)=\bigoplus_m m\,U(\mathfrak a)\), so \(U(\mathfrak n^-)f_\alpha\cap U(\mathfrak n^-)f_{\alpha'}=0\). The statement on the left is the mirror image. If \((\alpha,\alpha')=0\) the two root vectors anticommute and the intersection is \(U(\mathfrak n^-)f_{\alpha'}f_\alpha\ne0\).

**Proposition 3.** \(\varphi_{\alpha_i}(z_i)\) is singular, non-zero by Lemma 1(b), and lies in \(N_{\alpha_i}(\lambda)\); by Lemma 2 the two are linearly independent. The \(\kappa\) side: \((\mu+\alpha_i,\alpha_i)=(\mu,\alpha_i)=0\), so \(f_{\alpha_i}y_i\) is singular, non-zero by Lemma 1(a), and lies in \(f_{\alpha_i}M(\lambda)\); use Lemma 2.

**Corollary 4.** \((\gamma_i,\gamma_i)=-2(\alpha_i,\beta)\). On \(Z^+\) take \(\nu=\lambda-\alpha_i\): \(2(\nu+\rho,\gamma_i)=2(\Lambda,\beta)-2(\Lambda,\alpha_i)-2(\alpha_i,\beta)=(\gamma_i,\gamma_i)\), so \(M(\lambda-\alpha_i)\) has a singular vector \(z_i\ne0\) of weight \(\lambda-\beta\). The weights of \(N_{\alpha_i}(\lambda-\alpha_i)\) are \(\le\lambda-2\alpha_i\), and \(\beta-2\alpha_i\) has the coefficient \(-1\) at \(\alpha_i\), so \(z_i\notin N_{\alpha_i}\). On \(Z^-\), \((\Lambda,\alpha_i)=(\beta,\alpha_i)\) and \((\Lambda,\beta)=0\) give \(2(\Lambda,\gamma_i)=(\gamma_i,\gamma_i)\), so \(M(\lambda)\) has a singular vector \(y_i\) of weight \(\lambda-\gamma_i=(\lambda-\beta)+\alpha_i\); the weights of \(f_{\alpha_i}M(\lambda)\) are \(\le\lambda-\alpha_i\), so \(y_i\notin f_{\alpha_i}M(\lambda)\). Apply Proposition 3.

**Lemma 5.** \(g_1=[f_\alpha,f_{\alpha'}]\) and \(g_2=[f_\eta,f_{\alpha'}]\) are non-zero and of different weights, and \([f_\alpha,f_\eta]=0\); \([g_1,f_\eta]\) has weight \(-(\alpha+\alpha'+\eta)\), so it is zero, and \([g_1,g_2]=0\) by the Jacobi identity. So \(\operatorname{span}\{f_\alpha,f_\eta,f_{\alpha'},g_1,g_2\}\) is a subalgebra with \(g_1,g_2\) central; its enveloping algebra is free over \(\mathbb C[g_1,g_2]\) on the eight ordered products of \(f_\alpha,f_\eta,f_{\alpha'}\); compare bases as in Lemma 2, then use PBW.

## Intuition

When \(\Lambda\perp\alpha\), one can go from \(M(\lambda)\) down to \(M(\lambda-\beta)\) by “taking \(\alpha\) first”: first to \(M(\lambda-\alpha)\) (the homomorphism \(\varphi_\alpha\)), then the rest \(\gamma=\beta-\alpha\). Two non-orthogonal simple roots give two such paths, and Lemma 2 says that their images do not meet, so the two homomorphisms are linearly independent. In type A the two odd simple roots at the ends of the support of an odd root are always orthogonal, and the two paths reach the same vector: this is why the dichotomy still holds for every Borel subalgebra of \(\mathfrak{gl}(m|n)\).

## Examples

- \(D(2,1;\alpha)\), the Borel subalgebra whose simple roots are all odd, \(\beta=\alpha_1+\alpha_2+\alpha_3\): the three simple roots are pairwise non-orthogonal, \(\gamma_i=\alpha_j+\alpha_k\), \(Z^+=\{0\}\) and \(Z^-=\{\beta\}\), which are exactly the two points where the dichotomy fails (with dimension exactly two).
- \(\mathfrak{osp}(2m|2n)\), a Borel subalgebra whose letters end with \(\delta\,\epsilon\), \(\alpha_{1,2}=\delta\mp\epsilon\), \(\beta=\epsilon_i+\delta\): \(Z^+=\{\Lambda\perp\epsilon_i,\delta,\epsilon\}\); see [every Borel subalgebra](#/borels).
- An example for Lemma 5: \(\mathfrak{osp}(3|6)\), letters \(\delta_3\,\delta_2\,\epsilon_1\,\delta_1\), \(\eta=\delta_2-\epsilon_1\), \(\alpha'=\epsilon_1-\delta_1\), \(\alpha=\delta_3-\epsilon_1\) (simple in \(\delta_3\,\epsilon_1\,\delta_2\,\delta_1\)).

## Role in the paper

Beyond the paper. It explains why the conclusion of [[conjecture-8]], read for an arbitrary Borel subalgebra, can fail, and gives an infinite family of counterexamples in \(\mathfrak{osp}(2m|2n)\). The computed failure sets are in [[failure-set]].

## Common pitfalls

- Corollary 4 gives a lower bound (at least two), not the whole failure set: of the 70 computed two-branch sets of dimension 2, 48 do not satisfy the conditions of Corollary 4 (\(\beta-\alpha\) is a multiple of an even root, or not a root, or \(\alpha\) has coefficient 2 in \(\beta\)); there the failure is computed only.
- The two branches need not lie in one Borel subalgebra: see Conjecture Q′ in [[failure-set]].
- These examples are not the first \(\mathrm{Hom}\) spaces of dimension two in the literature: there is one in \(\mathfrak{psl}(2|2)\), where a root space is two-dimensional (see “Sources”).

## Sources

- Lemma 1(b) and Lemma 2: Hirota 2025 (arXiv:2502.14274), Proposition 3.24 and Lemma 5.14; proved again here in the algebraic form \(U(\mathfrak n^-)f_\alpha\cap U(\mathfrak n^-)f_{\alpha'}\).
- The two-dimensional \(\mathrm{Hom}\) for \(\mathfrak{psl}(2|2)\): Musson 2026 (arXiv:2607.29155), end of §4.9.
- Proposition 3, Corollary 4, Lemma 5 and their consequences for \(D(2,1;\alpha)\) and \(\mathfrak{osp}(2m|2n)\): LeanProver (the paper of this repository, not checked by a human). Not found in the literature we checked.
