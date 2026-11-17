## Statement

Let \(\mathfrak g\) be a Lie superalgebra, \(x_1,\dots,x_a\) a basis of \(\mathfrak g_{\bar0}\), and \(y_1,\dots,y_b\) a basis of \(\mathfrak g_{\bar1}\). Then the monomials

\[
x_1^{k_1}\cdots x_a^{k_a}\,y_1^{\varepsilon_1}\cdots y_b^{\varepsilon_b}\qquad(k_i\ge0,\ \varepsilon_j\in\{0,1\})
\]

form a basis of \(U(\mathfrak g)\). The order of the basis elements may be fixed arbitrarily, and the exponent of an odd element is at most 1.

## Intuition

As in the PBW theorem for Lie algebras: any word can be rearranged into an ordered monomial using the commutation relations, and the result is unique. The difference is that odd elements satisfy \(y^2=\tfrac12[y,y]\), so the exponent of an odd variable is only 0 or 1, and \(U(\mathfrak g)\) has the same "size" as \(S(\mathfrak g_{\bar0})\otimes\Lambda(\mathfrak g_{\bar1})\).

## Examples

- \(\mathfrak{gl}(1|1)\): \(\mathfrak n^-=\mathbb CE_{1\bar1}\) is odd, so \(U(\mathfrak n^-)\) has only two basis elements, \(1\) and \(E_{1\bar1}\).
- \(\mathfrak{gl}(m|n)\), \(\beta=\delta_s-\epsilon_t\): the paper asserts that the weight \(-\beta\) subspace of \(U(\mathfrak n^-)\) has basis \(\{E_J\}_{J\in\mathcal A}\), of dimension \(2^{s+t-2}\). This has been computed in all cases with \(m+n\le7\) ([[formula-checks]]).

## Role in the paper

The paper uses it by default in several places: after (5) it asserts that \(\{E_J\}\) is a basis of the weight space; the uniqueness proof of Theorem 1 reads off coefficients from a vector identity; Lemma 4(2) uses \(U(\mathfrak n^-)=U(\mathfrak n^-_{\bar1})\oplus U(\mathfrak n^-)\mathfrak n^-_{\bar0}\); the proof of Theorem 5 uses \(K(\lambda)\cong\Lambda(\mathfrak g_{-1})\otimes L^0(\lambda)\).

## In the formalization

Mathlib has only the definition and universal property of the universal enveloping algebra of a Lie algebra, and no PBW theorem. Tau Ceti has the non-super PBW theorem, the triangular decomposition and Verma modules, but no super version. The paper uses two halves of PBW, and the formalization has to treat them separately:

- **Linear independence**: the ordered monomials acting on \(v_\lambda^+\) are linearly independent. This gives non-vanishing: one only has to build a concrete \(U\)-module, map \(M(\lambda)\) into it, and compute there. The corresponding statements are `hwv_ne_zero` {{lean:hwv_ne_zero}} and `theorem_1_singular` {{lean:theorem_1_singular}}.
- **Spanning**: \(M(\lambda)\) is spanned by the ordered monomials acting on \(v_\lambda^+\). It is needed to read off coefficients from a vector identity. The corresponding statements are `theorem_1_unique` {{lean:theorem_1_unique}} and `theorem_1_hom` {{lean:theorem_1_hom}}.

In the formalization, the "linearly independent" half comes from the [model of the Verma module](#/lean/item/model): a representation built row by row on a super Fock space, into which \(M(\lambda)\) maps and where coefficients can be extracted. The "spanning" half is [spanning and weights](#/lean/item/span): an induction on rows shows that ordered monomials span, and the independence of weight spaces shows that a vector of weight \(\lambda-\beta\) is a combination of chains. The full PBW theorem (the model is isomorphic to \(M(\lambda)\)) is not written as a theorem of its own; uniqueness only uses the linear independence of the chains.

## Sources

- Cheng–Wang 2012 Ch. 1.
- LLW 2019 §2.2, LLW 2019 Lemma 4, LLW 2019 Theorem 5 (used in the proofs).
