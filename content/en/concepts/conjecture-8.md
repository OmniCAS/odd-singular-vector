## Statement

**Conjecture 8** (LLW 2019). Let \(\mathfrak g\) be a basic Lie superalgebra, \(\beta\) an isotropic odd positive root, and \(\lambda\) a weight with \((\lambda+\rho,\beta)=0\). Then

\[
\mathrm{Hom}_{\mathfrak g}\big(M(\lambda-\beta),M(\lambda)\big)=\mathbb C .
\]

Equivalently: the vectors in \(M(\lambda)\) of weight \(\lambda-\beta\) that are annihilated by \(\mathfrak n^+\) form a one-dimensional space.

## What is known

- **Hom is non-zero**: the paper points out that Musson has already proved this using Šapovalov elements (Musson 2017). The main theorem of Musson 2013 gives the existence of a Šapovalov element \(\theta_\gamma=\sum_\pi e_{-\pi}H_\pi\), whose definition requires \(H_{\pi^0}=1\) (\(\pi^0\) is the partition that writes \(\gamma\) as a sum of simple roots), so \(\theta_\gamma v_\lambda^+\) is non-zero at every weight on the hyperplane. The hypothesis of the theorem is that the Borel subalgebra is distinguished or anti-distinguished, and that \(\gamma\) is obtained from a simple root by an element of the even Weyl group. The same theorem also says that \(\theta_\gamma\) is unique modulo a left ideal.
- **Uniqueness** (for every \(\lambda\) on the hyperplane, including degenerate ones): \(\mathfrak{gl}(m|n)\) (Theorem 1; in Lean `theorem_1_unique` {{lean:theorem_1_unique}}), \(\mathfrak{osp}\) with \(\delta_s-\epsilon_t\) (Proposition 9; in Lean `prop_9_hom` {{lean:prop_9_hom}}), \(D(2|1;\zeta)\) (Cheng–Wang 2017 Lemma 2.3; also proved in Lean in this repository, `d21_hom` {{lean:d21_hom}}). In the remaining cases it was posed as a conjecture by LLW in 2019. LeanProver ran two literature searches and found no later paper solving it; the searches were not exhaustive, so one cannot conclude from them that it is still open.
- **The Lean proof in this repository**: for \(\delta_s+\epsilon_t\) in \(\mathfrak{osp}(2M+1|2N)\) and \(\mathfrak{osp}(2M|2N)\) (standard Borel subalgebra), existence and uniqueness are both proved and certified by comparator (`conjecture_8_plus` {{lean:conjecture_8_plus}}, see “State in Lean” below). The singular vector also has an explicit formula, certified as well: [[chain-formula]]. The exceptional type \(D(2,1;\alpha)\) (standard Borel subalgebra, the four odd positive roots \(\epsilon_1\pm\epsilon_2\pm\epsilon_3\)) is proved and certified too: the singular vector is given by shifted Casimir elements of \(\mathfrak{sl}(2)\) applied to \(f_\beta v_\lambda^+\), is never zero and spans on the hyperplane (`d21_hom` {{lean:d21_hom}}, [the registry](#/lean/item/d21)). The exceptional type \(G(3)\) (standard Borel subalgebra, the seven odd positive roots \(\delta+\mu\), including the non-isotropic \(\delta\)) is proved and certified too: on the hyperplane the singular vectors form exactly a line and \(\mathrm{Hom}=\mathbb C\), and off it they are zero (`g3_hom` {{lean:g3_hom}}, [the registry](#/lean/item/g3)); its explicit vector (a product of shifted Casimir elements of \(G_2\) applied to \(f_\beta v_\lambda\)) is certified too: nowhere zero, and spanning on the hyperplane (`g3W_spans` {{lean:g3W_spans}}, [the registry](#/lean/item/g3-formula)). The exceptional type \(F(4)\) (standard Borel subalgebra, the eight odd positive roots \(\tfrac12(\delta\pm\epsilon_1\pm\epsilon_2\pm\epsilon_3)\), all isotropic) is proved and certified in the same way (`f4_hom` {{lean:f4_hom}}, [the registry](#/lean/item/f4)), and its explicit vector (a product of shifted Casimir elements of \(\mathfrak{so}(7)\)) is certified too: nowhere zero for five roots, zero exactly on \((\lambda+\rho_{\mathfrak{so}(7)},\bar\beta)=0\) for the other three, and spanning wherever it is non-zero (`f4W_spans` {{lean:f4W_spans}}, [the registry](#/lean/item/f4-formula)); for those three roots \(W\) is a linear form times a nowhere-zero \(v(\lambda)\), which spans where the linear form vanishes, also certified (`f4W_div` {{lean:f4W_div}}); that \(v(\lambda)\) is a multiple of the derivative along \(\beta\) has a proof on paper only. So with the standard Borel subalgebra, Conjecture 8 is proved in Lean and certified for every basic type.

## Common pitfalls

For semisimple Lie algebras, \(\dim\mathrm{Hom}(M(\mu),M(\lambda))\le1\) holds for all \(\mu,\lambda\) (Dixmier's book 7.6.6), and the proof uses that \(U(\mathfrak n^-)\) has no zero divisors. In the super case \(U(\mathfrak n^-)\) has zero divisors (for example \(E_{1\bar1}^2=0\)), so this proof does not carry over, and Conjecture 8 is not a direct consequence of the classical result.

With the standard Borel subalgebra, Conjecture 8 is proved in Lean for every basic type, but this is not all of the paper's Conjecture 8: the paper does not restrict the Borel subalgebra, and there are no results for Borel subalgebras with several odd simple roots (except “\(\delta\) first” for \(\mathfrak{osp}(2|2n)\)).

## Computational evidence

All the computations below were done before the Lean proof. For \(\delta_s+\epsilon_t\) in \(\mathfrak{osp}\) they are now a cross-check by another implementation, no longer the only evidence.

- SageMath experiments: every \(\delta_s+\epsilon_t\) of 50 algebras (up to \(\mathfrak{osp}(14|2)\), \(\mathfrak{osp}(10|8)\), \(\mathfrak{osp}(6|12)\)), 401 pairs (algebra, root), the largest weight space of dimension 2625: for **every** \(\lambda\), the singular vectors of weight \(\lambda-\beta\) form a one-dimensional space if \((\lambda+\rho,\beta)=0\) and zero otherwise ([experiment](#/exp/conjecture-8), computed). The singular vectors of 28 cases are written out term by term among the [cases](#/cases).
- 13 algebras \(\mathfrak{osp}(M|2n)\), 80 pairs (algebra, root): each weight on the hyperplane has exactly a one-dimensional space of singular vectors ([[osp-elimination]], computed).
- Uniqueness can be reduced to a criterion independent of \(\lambda\) and involving only the even part, which holds in 99 cases ([[symbol-criterion]], computed).
- The script `lean/scripts/check_osp.py`, which transcribes the Lean definitions, recomputes \(\beta=\delta_s+\epsilon_t\) at 10 random atypical points, with exactly one dimension at each ([computation](#/computations?at=osp-definitions), computed).

## State in Lean

For \(\mathfrak{osp}\) (standard Borel subalgebra), both kinds of isotropic odd positive roots are proved and certified:

- \(\beta=\delta_s-\epsilon_t\): `prop_9_hom` {{lean:prop_9_hom}} says that \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\); it follows from the uniqueness in [[proposition-9]].
- \(\beta=\delta_s+\epsilon_t\): `conjecture_8_plus` {{lean:conjecture_8_plus}} is the same statement, with \(\mathfrak{osp}(2M+1|2N)\) and \(\mathfrak{osp}(2M|2N)\) in one statement. It is obtained by combining [existence](#/lean/item/conj-8-plus-exists) with uniqueness for the two series ([\(\mathfrak{osp}(2M+1|2N)\)](#/lean/item/conj-8-plus-unique-b), [\(\mathfrak{osp}(2M|2N)\)](#/lean/item/conj-8-plus-unique-d)); uniqueness holds at every weight, atypical or not.

The ideas of the two halves:

- **Uniqueness**: grade by \(\delta\)-degree, so that the vectors of weight \(\lambda-\beta\) lie in degree \(-1\); take leading symbols and write the symbol equations for the positive root vectors of \(\mathfrak g_0=\mathfrak{gl}(N)\oplus\mathfrak{so}\) only; eliminate with the generic element of \(\mathfrak n_0^+\), which shows that the leading term is a monomial determined by the weight, so two singular vectors are proportional. This is the idea of the [[symbol-criterion]], carried out for this kind of root for all \(M,N\). For \(\mathfrak{osp}(2M|2N)\) the fork of the Dynkin diagram needs one more equation.
- **Existence**: the Casimir operator of \(\mathfrak{osp}\) shows that it suffices to be annihilated by the positive part of \(\mathfrak g_0\); such a vector is built as a product of Casimir operators of \(\mathfrak{gl}(N)\) and of \(\mathfrak{so}\); where the construction degenerates to zero, a limit is taken along the line \(\lambda+\tau\beta\). Expanding this product gives [[chain-formula]].

Scope and limits:

- What is certified is the Lean statement; its correspondence with the paper rests on the definitions of [[osp]] (the root vector matrices, the Verma modules, the atypicality condition), the same as for Proposition 9.
- The existence of the homomorphism was already known (Musson's Šapovalov elements, see “What is known”); the Lean proof of existence does not go that way.
- **The singular vector has an explicit formula, and it is certified**: [[chain-formula]] (`chain_plus_weight` {{lean:chain_plus_weight}}, `chain_plus_primitive` {{lean:chain_plus_primitive}}, and others). For \(\mathfrak{osp}(2M+1|2N)\) it never vanishes and is the unique singular vector (`chain_plus_ne_zero_odd` {{lean:chain_plus_ne_zero_odd}}). For \(\mathfrak{osp}(2M|2N)\) it is the unique singular vector where \(l_t\ne0\), and it vanishes exactly on \(l_t=0\) (`chain_plus_eq_zero_iff_even` {{lean:chain_plus_eq_zero_iff_even}}); where it is non-zero it spans all singular vectors (`chain_plus_unique` {{lean:chain_plus_unique}}); on \(l_t=0\) the derivative of the chain sum along \(\beta\) gives the singular vector and spans (`dchain_plus_singular` {{lean:dchain_plus_singular}}, `dchain_plus_unique` {{lean:dchain_plus_unique}}). So every atypical weight has a certified explicit spanning vector. The theorem `conjecture_8_plus` itself was proved before the formula, with existence obtained by a limit, so its proof alone does not show the formula.
- The chain-sum formula is written as products of root vectors along chains, not in PBW monomials; the coefficients of the PBW monomials, term by term, are still known only from the paper's [[example-10]] and the [cases](#/cases) written out with SageMath. The term \(f_\beta\) of [guess C1](#/exp/fbeta-coefficient) has a derivation on paper from the chain-sum formula, not written in Lean.
- The case \(\mathfrak{gl}(m|n)\) is Theorem 1. Among the exceptional types, \(D(2|1;\zeta)\) (that is, \(D(2,1;\alpha)\)) with its standard Borel subalgebra is proved in Lean and certified (`d21_hom` {{lean:d21_hom}}), and its uniqueness is a known result of Cheng–Wang; \(G(3)\) and \(F(4)\) with their standard Borel subalgebras are proved and certified too (`g3_hom` {{lean:g3_hom}}, `f4_hom` {{lean:f4_hom}}), and so are their explicit vectors (`g3W_spans` {{lean:g3W_spans}}, `f4W_spans` {{lean:f4W_spans}}); together with the \(v(\lambda)\) used where the vector vanishes at three roots of \(F(4)\) (`f4W_div` {{lean:f4W_div}}); only the sentence that \(v(\lambda)\) is a multiple of the derivative has a proof on paper only (a proof draft by LeanProver, refereed by another model instance, not checked by a human). Beyond the standard Borel subalgebra: there are no results for Borel subalgebras with several odd simple roots (except “\(\delta\) first” for \(\mathfrak{osp}(2|2n)\)), the other two Borel subalgebras of \(D(2,1;\alpha)\) with one odd simple root and the second one of \(F(4)\) are certified too (`d21k_hom` {{lean:d21k_hom}}, `f4ii_hom` {{lean:f4ii_hom}}), and the third one of \(F(4)\) has computations only (with \(\lambda\) symbolic, for every \(\lambda\); not a proof). The types are listed one by one in [the classification and the state of each type](#/classification). So the paper's Conjecture 8 cannot be called fully proved, and it is not formalized in full.

## Role in the paper

The question posed at the end of the paper, placing Theorem 1 in the framework of general basic Lie superalgebras. Related recent work includes Musson 2026 (coefficients of Šapovalov elements for Kac–Moody Lie superalgebras; this site has not read it closely).

## Sources

- LLW 2019 Conjecture 8.
- Musson 2017, Musson 2013, Musson 2026.
- Cheng–Wang 2017 Lemma 2.3.
