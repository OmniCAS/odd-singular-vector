## Statement

**Conjecture 8** (LLW 2019). Let \(\mathfrak g\) be a basic Lie superalgebra, \(\beta\) an isotropic odd positive root, and \(\lambda\) a weight with \((\lambda+\rho,\beta)=0\). Then

\[
\mathrm{Hom}_{\mathfrak g}\big(M(\lambda-\beta),M(\lambda)\big)=\mathbb C .
\]

Equivalently: the vectors in \(M(\lambda)\) of weight \(\lambda-\beta\) that are annihilated by \(\mathfrak n^+\) form a one-dimensional space.

## What is known

- **Hom is non-zero**: the paper points out that Musson has already proved this using Šapovalov elements (Musson 2017). The main theorem of Musson 2013 gives the existence of a Šapovalov element \(\theta_\gamma=\sum_\pi e_{-\pi}H_\pi\), whose definition requires \(H_{\pi^0}=1\) (\(\pi^0\) is the partition that writes \(\gamma\) as a sum of simple roots), so \(\theta_\gamma v_\lambda^+\) is non-zero at every weight on the hyperplane. The hypothesis of the theorem is that the Borel subalgebra is distinguished or anti-distinguished, and that \(\gamma\) is obtained from a simple root by an element of the even Weyl group. The same theorem also says that \(\theta_\gamma\) is unique modulo a left ideal.
- **Uniqueness** (for every \(\lambda\) on the hyperplane, including degenerate ones): \(\mathfrak{gl}(m|n)\) (Theorem 1; in Lean `theorem_1_unique` {{lean:theorem_1_unique}}), \(\mathfrak{osp}\) with \(\delta_s-\epsilon_t\) (Proposition 9; in Lean `prop_9_hom` {{lean:prop_9_hom}}), \(D(2|1;\zeta)\) (Cheng–Wang 2017 Lemma 2.3). In the remaining cases it was posed as a conjecture by LLW in 2019. LeanProver ran two literature searches and found no later paper solving it; the searches were not exhaustive, so one cannot conclude from them that it is still open.

## Common pitfalls

For semisimple Lie algebras, \(\dim\mathrm{Hom}(M(\mu),M(\lambda))\le1\) holds for all \(\mu,\lambda\) (Dixmier's book 7.6.6), and the proof uses that \(U(\mathfrak n^-)\) has no zero divisors. In the super case \(U(\mathfrak n^-)\) has zero divisors (for example \(E_{1\bar1}^2=0\)), so this proof does not carry over, and Conjecture 8 is not a direct consequence of the classical result.

## Computational evidence

- SageMath experiments: every \(\delta_s+\epsilon_t\) of 50 algebras (up to \(\mathfrak{osp}(14|2)\), \(\mathfrak{osp}(10|8)\), \(\mathfrak{osp}(6|12)\)), 401 pairs (algebra, root), the largest weight space of dimension 2625: for **every** \(\lambda\), the singular vectors of weight \(\lambda-\beta\) form a one-dimensional space if \((\lambda+\rho,\beta)=0\) and zero otherwise ([experiment](#/exp/conjecture-8), computed). The singular vectors of 28 cases are written out term by term among the [cases](#/cases).
- 13 algebras \(\mathfrak{osp}(M|2n)\), 80 pairs (algebra, root): each weight on the hyperplane has exactly a one-dimensional space of singular vectors ([[osp-elimination]], computed).
- Uniqueness can be reduced to a criterion independent of \(\lambda\) and involving only the even part, which holds in 99 cases ([[symbol-criterion]], computed).
- The script `lean/scripts/check_osp.py`, which transcribes the Lean definitions, recomputes \(\beta=\delta_s+\epsilon_t\) at 10 random atypical points, with exactly one dimension at each ([computation](#/computations?at=osp-definitions), computed).

## State in Lean

For \(\mathfrak{osp}\) the two kinds of isotropic odd positive roots are in different states:

- \(\beta=\delta_s-\epsilon_t\): `prop_9_hom` {{lean:prop_9_hom}} says that \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\); it is proved and certified, and follows from the uniqueness in [[proposition-9]].
- \(\beta=\delta_s+\epsilon_t\): `conjecture_8_plus` {{lean:conjecture_8_plus}} is the same statement. It is a conjecture, stated only; there is no known formula for these roots ([[example-10]]).

For \(\delta_s+\epsilon_t\), one-dimensionality has computational evidence only (previous section: 50 algebras, 401 cases; computed, not a proof). The exceptional types (\(D(2|1;\zeta)\), \(G(3)\), \(F(4)\)) are not written in Lean and have not been computed on this site; for \(D(2|1;\zeta)\) uniqueness is a known result of Cheng–Wang.

## Role in the paper

The question posed at the end of the paper, placing Theorem 1 in the framework of general basic Lie superalgebras. Related recent work includes Musson 2026 (coefficients of Šapovalov elements for Kac–Moody Lie superalgebras; this site has not read it closely).

## Sources

- LLW 2019 Conjecture 8.
- Musson 2017, Musson 2013, Musson 2026.
- Cheng–Wang 2017 Lemma 2.3.
