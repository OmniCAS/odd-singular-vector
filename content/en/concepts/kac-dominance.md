## Statement

**Proposition** (proved on paper; a classical argument, not a new result). Let \(\mathfrak g=\mathfrak{gl}(m|n)\) or \(\mathfrak{osp}(2|2n)\) with the distinguished Borel subalgebra, \(\mathfrak g=\mathfrak g_{-1}\oplus\mathfrak g_0\oplus\mathfrak g_1\) the \(\mathbb Z\)-grading, \(P^+\) the weights that are dominant integral for \(\mathfrak g_0\), \(L^0(\lambda)\) the simple \(\mathfrak g_0\)-module, \(K(\lambda)=U(\mathfrak g)\otimes_{U(\mathfrak g_0\oplus\mathfrak g_1)}L^0(\lambda)\) (\(\mathfrak g_1L^0(\lambda)=0\)), \(\lambda\in P^+\). For every odd positive root \(\beta\) (a weight of \(\mathfrak g_1\)), the singular vectors of weight \(\lambda-\beta\) in \(K(\lambda)\) have

\[
\dim=\begin{cases}1, & (\lambda+\rho,\beta)=0\ \text{and}\ \lambda-\beta\in P^+,\\ 0, & \text{otherwise}.\end{cases}
\]

So for \(\lambda-\beta\in P^+\), \(\dim\mathrm{Hom}_{\mathfrak g}(K(\lambda-\beta),K(\lambda))\) is 1 if \((\lambda+\rho,\beta)=0\) and 0 otherwise. For \(\mathfrak{gl}(m|n)\), the case \((\lambda+\rho,\beta)=0\), \(\lambda-\beta\in P^+\) is (13) of [[theorem-5]]; that there is no singular vector of this weight when \(\lambda-\beta\notin P^+\) was recorded on this site as a computed observation, and it is now a theorem (trivially).

## Proof

As a \(\mathfrak g_0\)-module, \(K(\lambda)=\Lambda(\mathfrak g_{-1})\otimes L^0(\lambda)\); the grading element of the centre of \(\mathfrak g_0\) shows that the vectors of weight \(\lambda-\beta\) lie in \(\mathfrak g_{-1}\otimes L^0(\lambda)\). Such a vector is singular if and only if it is annihilated by \(\mathfrak n_0^+\) and by \(\mathfrak g_1\). For \(x\in\mathfrak g_1\), \(y\in\mathfrak g_{-1}\), \(u\in L^0(\lambda)\): \(x(y\otimes u)=[x,y]u\). Take dual bases \(x_i\), \(y_i\) of \(\mathfrak g_1\), \(\mathfrak g_{-1}\), and dual bases \(h_a\), \(h^a\) of \(\mathfrak g_0\) (the invariant form is non-degenerate on \(\mathfrak g_0\)), and put \(\Phi(w)=\sum_iy_i\otimes x_iw\); \(w\) is annihilated by \(\mathfrak g_1\) if and only if \(\Phi(w)=0\). By invariance,

\[
\Phi(y\otimes u)=\sum_iy_i\otimes[x_i,y]u=-\sum_a[h^a,y]\otimes h_au=-\Omega_0(y\otimes u),
\]

with \(\Omega_0=\sum_ah^a\otimes h_a=\tfrac12\big(\Delta(C_0)-C_0\otimes1-1\otimes C_0\big)\), \(C_0\) the Casimir element of \(\mathfrak g_0\), which acts on a highest weight module of highest weight \(\nu\) by \((\nu,\nu+2\rho_0)\). \(\mathfrak g_{-1}\) is the simple \(\mathfrak g_0\)-module of highest weight \(-\alpha_s\) (\(\alpha_s\) the odd simple root). A vector of weight \(\lambda-\beta\) annihilated by \(\mathfrak n_0^+\) generates a \(\mathfrak g_0\)-module of highest weight \(\lambda-\beta\), on which

\[
\Omega_0=\tfrac12\big[(\lambda-\beta,\lambda-\beta+2\rho_0)-(\lambda,\lambda+2\rho_0)-(\alpha_s,\alpha_s-2\rho_0)\big]=-(\lambda+\rho,\beta)
\]

(using \(\rho=\rho_0-\rho_1\), where \(\rho_1\) is orthogonal to the even roots, so \((\rho_1,\beta)=(\rho_1,\alpha_s)\); and \((\rho,\alpha_s)=0\)). So the singular vectors of weight \(\lambda-\beta\) are all \(\mathfrak n_0^+\)-invariants of this weight in \(\mathfrak g_{-1}\otimes L^0(\lambda)\) if \((\lambda+\rho,\beta)=0\), and there are none otherwise. These invariants form \(\mathrm{Hom}_{\mathfrak g_0}(L^0(\lambda-\beta),\mathfrak g_{-1}\otimes L^0(\lambda))\) (zero if \(\lambda-\beta\notin P^+\)). For \(\mathfrak{gl}(m|n)\), \(\mathfrak g_{-1}\) is the tensor product of the dual of the natural module of \(\mathfrak{gl}(m)\) and the natural module of \(\mathfrak{gl}(n)\); for \(\mathfrak{osp}(2|2n)\) it is the natural module of \(\mathfrak{sp}(2n)\) times a character of the centre. Both are minuscule, so \(\mathfrak g_{-1}\otimes L^0(\lambda)=\bigoplus L^0(\lambda-\beta')\) over the weights \(\beta'\) of \(\mathfrak g_1\) with \(\lambda-\beta'\in P^+\), each once. Finally, for \(\mu\in P^+\), \(\mathrm{Hom}_{\mathfrak g}(K(\mu),K(\lambda))\) is the space of singular vectors of weight \(\mu\) in \(K(\lambda)\). ∎

## Evidence and scope

Computed checks (agreeing with the proposition, no disagreement):

- 2026-12-07: \(\mathfrak{osp}(2|2)\), \(\mathfrak{osp}(2|4)\), \(\mathfrak{osp}(2|6)\) and \(\mathfrak{gl}(1|1)\), \(\mathfrak{gl}(2|1)\), \(\mathfrak{gl}(1|2)\), \(\mathfrak{gl}(2|2)\), \(\mathfrak{gl}(3|1)\), all odd positive roots, weights in a box, on and off the hyperplane: 4917 pairs \((\beta,\lambda)\) ([computation](#/computations?at=open-kac)).
- Earlier: dominant integral atypical weights of \(\mathfrak{gl}(2|1)\), \(\mathfrak{gl}(1|2)\), \(\mathfrak{gl}(2|2)\), \(\mathfrak{gl}(3|1)\), \(\mathfrak{gl}(1|3)\), \(\mathfrak{gl}(3|2)\), \(\mathfrak{gl}(2|3)\): when \(\lambda-\beta\) is dominant, exactly one dimension and \(S_{-\beta}v\notin I_\lambda\); when it is not, \(S_{-\beta}v\in I_\lambda\) and there is no singular vector of this weight ([computation](#/computations?at=kac-modules)).

## Common pitfalls

- The argument does not use the formula \(S_{-\beta}\), so it does not give the other half of Theorem 5: that the image of \(S_{-\beta}v_\lambda\) in \(K(\lambda)\) is non-zero when \(\lambda-\beta\in P^+\) (the paper's (14)). That half stays “paper plus computation”. When \(\lambda-\beta\notin P^+\), the image is zero by the proposition.
- The computations take \(K(\lambda)=M(\lambda)/I_\lambda\), the paper's (10); the proposition uses the induced module, the definition (9).
- Not written in Lean: it needs the finite-dimensional representation theory of \(\mathfrak g_0\) (eigenvalues of the Casimir element, tensor products with a minuscule module), which the formalization does not have.

## Role in the paper

It supplements Theorem 5 and Remark 7: Remark 7 shows with one example in \(\mathfrak{gl}(2|1)\) that the condition \(\lambda-\beta\in P^+\) cannot be dropped; the proposition shows that it is necessary and sufficient, and extends the dimension statement to \(\mathfrak{osp}(2|2n)\).

## Sources

- The argument: the classical degree-one computation behind Kac's typicality criterion; (13) for \(\mathfrak{gl}(m|n)\) is a result of Serganova 1996. This write-up: LeanProver (the paper of this repository, not checked by a human).
- Computations: `computations/open/taskE.py` (this repository); the earlier `check_paper_details.py` (research directory, not in this repository).
