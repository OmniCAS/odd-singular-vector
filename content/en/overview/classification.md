This chapter gathers the results of the earlier chapters along the classification of Lie superalgebras: which types and which Borel subalgebras have results, how far those results are verified, what can be stated as a theorem, and what remains as a conjecture. For the classification and the Borel subalgebras see [Chapter 1](#/book/lie-superalgebras) ([[superalgebra-classification]], [[borel-subalgebras]]).

## The question

Let \(\mathfrak g\) be a basic Lie superalgebra (type A in the form \(\mathfrak{gl}(m|n)\)) with a fixed Borel subalgebra \(\mathfrak b=\mathfrak h\oplus\mathfrak n^+\), \(\beta\) an odd positive root and \(\lambda\) a weight. Write

\[
V_\beta(\lambda)=\{v\in M(\lambda)_{\lambda-\beta}:\ \mathfrak n^+v=0\};
\]

its non-zero elements are the singular vectors of \(M(\lambda)\) of weight \(\lambda-\beta\). A homomorphism \(M(\lambda-\beta)\to M(\lambda)\) is determined by the image of the highest weight vector, which can be any element of \(V_\beta(\lambda)\), so \(\dim V_\beta(\lambda)=\dim\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))\). The expected answer is a dichotomy:

\[
\dim V_\beta(\lambda)=\begin{cases}1, & 2(\lambda+\rho,\beta)=(\beta,\beta),\\ 0, & \text{otherwise}.\end{cases}
\]

For isotropic \(\beta\) the condition reads \((\lambda+\rho,\beta)=0\), and the half on the hyperplane is LLW's [[conjecture-8]]. The half off the hyperplane is classical: if \(V_\beta(\lambda)\ne0\), the quadratic Casimir element acts by the same scalar on \(M(\lambda)\) and on a singular vector of weight \(\lambda-\beta\), that is \((\lambda+\rho,\lambda+\rho)=(\lambda-\beta+\rho,\lambda-\beta+\rho)\), which is \(2(\lambda+\rho,\beta)=(\beta,\beta)\). The argument works for every basic type and every Borel subalgebra (with the \(\rho\) of that Borel subalgebra).

## Theorem

**Theorem.** Let \((\mathfrak g,\mathfrak b)\) be one of:

1. \(\mathfrak{gl}(m|n)\) with the distinguished Borel subalgebra;
2. \(\mathfrak{osp}(M|2n)\), \(M\ge1\), with the Borel subalgebra “\(\delta\) first” (the distinguished one when \(M\) is odd or \(M\ge4\); for \(M=2\) it has two odd simple roots);
3. \(\mathfrak{osp}(2m|2n)\), \(m\ge1\), with the Borel subalgebra “\(\epsilon\) first” (for \(m=1\) the distinguished Borel subalgebra of \(C(n+1)\));
4. \(D(2,1;\alpha)\), \(G(3)\), \(F(4)\) with the distinguished Borel subalgebra, \(D(2,1;\alpha)\) with its other two Borel subalgebras with a single odd simple root (obtained by permuting \(\epsilon_1,\epsilon_2,\epsilon_3\) cyclically), and \(F(4)\) with its second Borel subalgebra with a single odd simple root.

Then for every odd positive root \(\beta\) of \(\mathfrak g\) and every weight \(\lambda\) the dichotomy above holds; and on the hyperplane \(V_\beta(\lambda)\) is spanned by an explicitly written vector.

The parts are verified to different degrees (for the meaning of the states see the section “The four states” below):

| Case | Zero off the hyperplane | A line on the hyperplane | An explicit spanning vector |
| --- | --- | --- | --- |
| 1. \(\mathfrak{gl}(m|n)\) | classical argument, not in Lean | **certified** (Theorem 1) | **certified** (formula (7)) |
| 2. \(\mathfrak{osp}(M|2n)\), “\(\delta\) first” | **certified** | **certified** | **certified** (chain sum; on \(l_t=0\) its derivative) |
| 3. \(\mathfrak{osp}(2m|2n)\), “\(\epsilon\) first” | **certified** | **certified** | **certified** (chain sum, nowhere zero) |
| 4. \(D(2,1;\alpha)\), distinguished Borel subalgebra | **certified** | **certified** | **certified** (product of shifted Casimir elements of \(\mathfrak{sl}(2)\), nowhere zero) |
| 4. \(D(2,1;\alpha)\), the other two Borel subalgebras with one odd simple root | **on paper**, **computed** | **on paper**, **computed** | **on paper**, **computed** (product of shifted Casimir elements of \(\mathfrak{sl}(2)\), nowhere zero) |
| 4. \(G(3)\) | **certified** | **certified** | **on paper**, **computed** (product of shifted Casimir elements of \(G_2\), nowhere zero) |
| 4. \(F(4)\), distinguished Borel subalgebra | **certified** | **certified** | **on paper**, **computed** (product of shifted Casimir elements of \(\mathfrak{so}(7)\); for three roots it vanishes on a hyperplane, and there the derivative along \(\beta\) is used) |
| 4. \(F(4)\), the second Borel subalgebra with one odd simple root | **on paper**, **computed** | **on paper**, **computed** | **on paper**, **computed** (product of shifted Casimir elements, nowhere zero) |

What is “certified” is in the \(\mathfrak{gl}\), \(\mathfrak{osp}\) and exceptional groups of [the formalization](#/lean); what is “on paper” are proof drafts by LeanProver, refereed by another model instance and not checked by a human. For the exceptional types, “computed” is an exact computation with \(\lambda\) symbolic, valid for every \(\lambda\): the dichotomy itself; and where there is a formula, the product of shifted Casimir elements equals the chain sum and is \(c\) times the singular vector \(v\) solved for directly, with \(c\) a non-zero constant, except for three roots of the distinguished Borel subalgebra of \(F(4)\), where \(c=K\,(\lambda+\rho_{\mathfrak{so}(7)},\bar\beta)\) (with \(\bar\beta\) the restriction of \(\beta\) to the Cartan subalgebra of \(\mathfrak{so}(7)\)) and on \(c=0\) the derivative along \(\beta\) spans. The step-by-step working and the table of all 43 roots are in [the worked examples](#/worked).

**Corollary.** For every basic type (type A in the form \(\mathfrak{gl}(m|n)\)) with its distinguished Borel subalgebra and every odd positive root, the dichotomy holds, with an explicit spanning vector on the hyperplane. Both halves are certified for \(B(m|n)\) (including \(B(0|n)=\mathfrak{osp}(1|2n)\)), \(C(n+1)\) and \(D(m|n)\); for type A the half on the hyperplane is certified and the other half is the classical argument; both halves are certified for the exceptional types \(D(2,1;\alpha)\), \(G(3)\), \(F(4)\), where the explicit spanning vectors of \(G(3)\) and \(F(4)\) have proofs on paper and computations only. So with the distinguished Borel subalgebra, the half on the hyperplane (for isotropic \(\beta\) this is the paper's Conjecture 8) is certified for every basic type.

This is because the distinguished Borel subalgebra of every basic type is among the cases of the theorem: type A is case 1, types \(B\) and \(D\) case 2, type \(C\) case 3, and the exceptional types case 4.

## Conjecture

**Conjecture.** For every basic Lie superalgebra \(\mathfrak g\) (type A in the form \(\mathfrak{gl}(m|n)\)), every Borel subalgebra, every odd positive root \(\beta\) and every weight \(\lambda\), the dichotomy holds.

- The half off the hyperplane is classical for every Borel subalgebra, so the content of the conjecture is that there is exactly a line on the hyperplane. For isotropic \(\beta\) this is LLW's Conjecture 8 (the paper does not restrict the Borel subalgebra); including the non-isotropic odd roots (\(\delta_s\) of \(B(m|n)\), \(\delta\) of \(G(3)\)) is this site's extension.
- What supports it: all the cases of the theorem, among them \(\mathfrak{osp}(2|2n)\) “\(\delta\) first”, a Borel subalgebra with two odd simple roots, which is certified; the third Borel subalgebra of \(F(4)\) with a single odd simple root (a grading of depth 4, where the method of proof does not apply): an exact computation with \(\lambda\) symbolic gives, for all eight odd positive roots and every \(\lambda\), exactly a line on the hyperplane and zero off it; for the two roots that lie in \(\mathfrak g_3\) the symbol criterion is not available, and minors generating the unit ideal (Gröbner bases) decide instead. Earlier, 2923 pairs (root, weight) were also computed one by one, all in agreement. These are computations, not proofs. No counterexample was found.
- No search of the literature was made to see whether the conjecture has been proved or disproved.

To turn the conjecture into a theorem one still needs:

- Borel subalgebras with several odd simple roots: apart from \(\mathfrak{osp}(2|2n)\) “\(\delta\) first” there is no result; the present proofs rest on a grading given by one odd simple root, of depth at most 2, which these do not have.
- The Borel subalgebra of depth 4 of \(F(4)\): computed only (symbolically, for every \(\lambda\)), with no proof.
- A human check of the proofs on paper; and, in Lean, the second Borel subalgebra of \(F(4)\) with one odd simple root, the other two Borel subalgebras of \(D(2,1;\alpha)\) with one odd simple root, the explicit spanning vectors of \(G(3)\) and \(F(4)\), and the half of \(\mathfrak{gl}(m|n)\) off the hyperplane.

Outside the conjecture: \(\mathfrak{sl}(n|n)\) and \(\mathfrak{psl}(n|n)\) (a degenerate form, or linearly dependent simple roots), and the strange and Cartan types (no non-degenerate even invariant form, so the question is not posed).

## The four states

In the table below, every cell consists of one or more labels; each label is one of the four states, and there is an extra mark “in the literature”:

{{classification:legend}}

The four states are kept apart and never merged. A cell may carry several labels, each for its own part: for example a proof “on paper” together with “computed” checks, or a proof “on paper” for an exceptional type together with the mark “in the literature”.

## Cell by cell

The rows are grouped by type; each row is one Borel subalgebra with one kind of odd positive root. The three columns ask: on the hyperplane, do the singular vectors form exactly a line; is there an explicit formula; where does the formula vanish, and what replaces it there. A certified label links to the section of this book, and “◆ Lean” to the item of the formalization registry. Zero off the hyperplane has no column of its own: it is certified for \(\mathfrak{osp}\) with “\(\delta\) first” and with “\(\epsilon\) first” and for the distinguished Borel subalgebras of \(D(2,1;\alpha)\), \(G(3)\) and \(F(4)\) (the registry items [no singular vector off the hyperplane](#/lean/item/off-hyperplane), [the Borel subalgebra with \(\epsilon\) first](#/lean/item/eps-borel), [\(D(2,1;\alpha)\)](#/lean/item/d21), [\(G(3)\)](#/lean/item/g3) and [\(F(4)\)](#/lean/item/f4)), and is the classical argument elsewhere.

{{classification:status}}

## How to read the table

- **What is certified**: \(\mathfrak{gl}(m|n)\) with its distinguished Borel subalgebra; \(\mathfrak{osp}\) with the Borel subalgebra “\(\delta\) first”; \(\mathfrak{osp}(2m|2n)\) with the Borel subalgebra “\(\epsilon\) first” (including the distinguished Borel subalgebra of \(C(n+1)\)). The Lean statements for \(\mathfrak{osp}\) hold for general \(M\), \(N\) (\(\mathfrak{osp}(2M|2N)\) and \(\mathfrak{osp}(2M+1|2N)\)), not for small ranks only; their match with the paper rests on the trusted definitions of [[osp]] (“\(\epsilon\) first” has its own set of trusted definitions, see [the registry](#/lean/item/def-osp-eps)). For \(D(2,1;\alpha)\) what is certified is the distinguished Borel subalgebra with all four of its odd positive roots \(\epsilon_1\pm\epsilon_2\pm\epsilon_3\): the Lean statements hold for every \(\alpha\); for \(\alpha\ne0,-1\) the algebra is \(D(2,1;\alpha)\), and for \(\alpha=0,-1\) it is not simple, a side case; for the trusted definitions see [the registry](#/lean/item/def-d21). For \(G(3)\) what is certified is the distinguished Borel subalgebra (simple roots \(\delta+\epsilon_3,\ \epsilon_1,\ \epsilon_2-\epsilon_1\)) with all seven odd positive roots \(\delta+\mu\) (\(\mu\in\{0,\pm\epsilon_i\}\)), including the non-isotropic \(\delta\): exactly a line on the hyperplane, \(\mathrm{Hom}=\mathbb C\), and zero off the hyperplane; the Lean statements speak only of the dimension and contain no explicit formula; for the trusted definitions see [the registry](#/lean/item/def-g3). For \(F(4)\) what is certified is the distinguished Borel subalgebra (simple roots \(\tfrac12(\delta-\epsilon_1-\epsilon_2-\epsilon_3),\ \epsilon_1-\epsilon_2,\ \epsilon_2-\epsilon_3,\ \epsilon_3\)) with all eight odd positive roots \(\tfrac12(\delta\pm\epsilon_1\pm\epsilon_2\pm\epsilon_3)\): exactly a line on the hyperplane, \(\mathrm{Hom}=\mathbb C\), and zero off the hyperplane; again only the dimension, with no explicit formula; for the trusted definitions see [the registry](#/lean/item/def-f4).
- **What is on paper**: the second Borel subalgebra of \(F(4)\) with one odd simple root (grading of depth 2); the explicit spanning vectors for the distinguished Borel subalgebras of \(G(3)\) and \(F(4)\) (products of shifted Casimir elements) and where they vanish; the other two Borel subalgebras of \(D(2,1;\alpha)\) with a single odd simple root (the proof is that of the distinguished one; by \(D(2,1;\alpha)\cong D(2,1;\alpha')\) they are also distinguished Borel subalgebras for other values \(\alpha'\), so the certified result could be used, but this isomorphism is not written in Lean).
- **How far the computations go**: the exact computations on the exceptional types cover 53201 pairs (root, weight) for \(D(2,1;\alpha)\) with 7 values of \(\alpha\), 13170 for \(G(3)\), 60271 for the distinguished Borel subalgebra of \(F(4)\) and 2923 for each of its other two; no counterexample was found. A separate program (SageMath, \(\lambda\) symbolic) covers all 43 odd positive roots of seven cases (three Borel subalgebras of \(D(2,1;\alpha)\), \(G(3)\), three Borel subalgebras of \(F(4)\)): for every \(\lambda\), a line on the hyperplane and zero off it; for the 35 roots with a formula, the product of shifted Casimir elements equals the chain sum and equals \(c\,v\); about 18 seconds of running time in all. See [the worked examples](#/worked).
- **Existence of the homomorphism** (for isotropic \(\beta\)) was known: Musson's Šapovalov elements (Musson 2017, see [[conjecture-8]]). For the non-isotropic roots, \(\delta_s\) of \(\mathfrak{osp}(2m+1|2n)\) and \(\delta\) of \(G(3)\), Sale 2017 (arXiv:1710.09966) already gives existence and an explicit formula for the singular vector, without settling whether the space of homomorphisms is one-dimensional; that formula has not been compared term by term with the chain-sum formula. What the table records type by type is uniqueness (dimension at most 1 for every \(\lambda\)), an explicit formula, and where it vanishes.
- **The chain-sum formula is not a new formula**: its part on \(\mathfrak g_0\) is the classical lowering-operator formula of Mickelsson–Zhelobenko (see the section “Literature” of [[chain-formula]]).
- **The paper's Conjecture 8 cannot be called fully proved**: with the distinguished Borel subalgebra it is certified for every basic type, but the paper does not restrict the Borel subalgebra. Borel subalgebras with several odd simple roots are not covered (except “\(\delta\) first” for \(\mathfrak{osp}(2|2n)\)); among the other Borel subalgebras with a single odd simple root, “\(\epsilon\) first” for \(\mathfrak{osp}(2m|2n)\) is certified, the other two of \(D(2,1;\alpha)\) and the second one of \(F(4)\) have proofs on paper (not checked by a human) and computations only, and the third one of \(F(4)\) has computations only (symbolic, for every \(\lambda\); not a proof).
- **The results on the exceptional types are not presented as new**: for \(D(2,1;\alpha)\), LLW state that uniqueness was obtained by Cheng–Wang 2017, Lemma 2.3, and the Lean proof is a formalization of a known result; for \(G(3)\) and \(F(4)\) the Lean proofs give uniqueness and zero off the hyperplane (for the existence of the homomorphism see the item “Existence of the homomorphism” above); Cheng–Wang 2018 (arXiv:1804.06951) say in subsection 1.5 of their introduction that the singular vector formulas associated with odd reflections for \(G(3)\) were unknown; the later literature on \(G(3)\), and the literature on \(F(4)\), were not searched systematically.

## Sources

- LLW 2019: Theorem 1, Proposition 9, Conjecture 8, Example 10.
- The classification: Kac 1977; checked against Frappat–Sciarrino–Sorba 1996.
- The certified items: [the formalization](#/lean); the proofs on paper and the computations: LeanProver's proof drafts and scripts (not on this site); the symbolic computations on the exceptional types are in `computations/exceptional/` of the repository, with the working in [the worked examples](#/worked).
