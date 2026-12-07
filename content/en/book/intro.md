This site explains the paper of Liu–Luo–Wang, *Odd singular vector formula for general linear Lie superalgebras* (arXiv:1903.04683): a closed formula for an odd singular vector in a Verma module of \(\mathfrak{gl}(m|n)\), and its extension and conjecture for \(\mathfrak{osp}\). The main results of the paper are formalized in Lean 4. This page first states the final conclusions of the project, then what the paper says, how far everything is verified, and the structure of the book.

## The conclusions

**The question.** Let \(\mathfrak g\) be a basic Lie superalgebra with a fixed Borel subalgebra \(\mathfrak b\), \(\beta\) an odd positive root and \(\lambda\) a weight. What is the dimension of the space of singular vectors of weight \(\lambda-\beta\) in the Verma module \(M(\lambda)\) (equivalently, of \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))\)), and can a spanning vector be written down? The paper answers this for \(\mathfrak{gl}(m|n)\) with a formula and uniqueness (Theorem 1), and poses Conjecture 8: for isotropic \(\beta\) and \((\lambda+\rho,\beta)=0\) the dimension is 1.

**The main theorem.** Let \(\mathfrak g\) be one of \(\mathfrak{gl}(m|n)\), \(\mathfrak{osp}(\ell|2n)\), \(D(2,1;\alpha)\), \(G(3)\), \(F(4)\), and let \(\mathfrak b\) have exactly one odd simple root, with a grading by it of depth at most 2 (and also \(\mathfrak{osp}(2|2n)\) with “\(\delta\) first”). Then for every odd positive root \(\beta\) (isotropic or not) and every \(\lambda\): if \(2(\lambda+\rho,\beta)\ne(\beta,\beta)\) then \(\mathrm{Hom}=0\); if \(2(\lambda+\rho,\beta)=(\beta,\beta)\) then \(\mathrm{Hom}=\mathbb C\), and the singular vectors are spanned by an explicit vector (formula (7) of the paper for \(\mathfrak{gl}\), the chain sum for \(\mathfrak{osp}\), a product of shifted Casimir elements for the exceptional types). In particular Conjecture 8 holds for every basic type with its distinguished Borel subalgebra, and this is certified in Lean. Moreover **every** Borel subalgebra of \(\mathfrak{gl}(m|n)\) has the same dichotomy with an explicit vector (proved on paper); while for Borel subalgebras with several odd simple roots the dichotomy fails in general: for the Borel subalgebra of \(D(2,1;\alpha)\) whose simple roots are all odd, the singular vectors at \(\lambda=0\) form a two-dimensional space (dimension at least two is certified in Lean, exactly two is proved on paper).

**What is covered.** Every Borel subalgebra with a single odd simple root has a proof (for two roots of the third Borel subalgebra of \(F(4)\), computations only), and so does every Borel subalgebra of \(\mathfrak{gl}(m|n)\). Certified = a Lean proof accepted by comparator; on paper = a complete proof in prose, not in Lean, not checked by a human; computed = an exact computation, not a proof.

| Type | Borel subalgebra | Dichotomy | Explicit vector |
| --- | --- | --- | --- |
| \(\mathfrak{gl}(m|n)\), including \(\mathfrak{gl}(n|n)\) | distinguished | certified | certified |
| | the other one (blocks exchanged) | certified (exchange of parities) | certified |
| | every other one (several odd simple roots) | on paper | on paper |
| \(\mathfrak{sl}(m|n)\), \(m\ne n\) | distinguished | certified | certified |
| | the other one (blocks exchanged) | certified | certified |
| | every other one | on paper (restriction from \(\mathfrak{gl}\)) | on paper |
| \(\mathfrak{sl}(n|n)\), \(\mathfrak{psl}(n|n)\) | every one | graded by the root lattice: on paper; for weights: computed for \(n=2,3\) | on paper (graded by the root lattice) |
| \(B(m|n)\), \(C(n+1)\), \(D(m|n)\) | all with a single odd simple root, and also \(\mathfrak{osp}(2|2n)\) “\(\delta\) first” | certified | certified |
| | the other ones | roots with support of type A: on paper; other roots: non-zero on the hyperplane (on paper), a line for generic \(\lambda\) (on paper), at every \(\lambda\): **fails in general** (computed) | roots with support of type A: on paper |
| \(D(2,1;\alpha)\) | distinguished | certified | certified |
| | the other two | certified | certified |
| | the fourth (three odd simple roots) | simple roots: on paper; \(\epsilon_1+\epsilon_2+\epsilon_3\): **fails** (dimension at least two at \(\lambda=0\), certified; exactly two, on paper) | simple roots: on paper |
| \(G(3)\) | distinguished (the only one) | certified | certified |
| \(F(4)\) | (i) distinguished | certified | certified (for three roots, \(v(\lambda)\) spans where the vector vanishes, also certified; that it is a multiple of the derivative: on paper) |
| | (ii) | certified | certified |
| | (iii), grading of depth 4 | six roots on paper; two roots computed (generic \(\lambda\): on paper) | no formula |
| \(G(3)\), \(F(4)\) | the other ones | zero off the hyperplane; otherwise open | — |

**What is open.** For Borel subalgebras with several odd simple roots outside type A: at which \(\lambda\) on the hyperplane the singular vectors form more than a line; the other Borel subalgebras of \(G(3)\) and \(F(4)\); the statement for weights of \(\mathfrak{sl}(n|n)\) and \(\mathfrak{psl}(n|n)\) for general \(n\); a human check of the proofs on paper. Read for an arbitrary Borel subalgebra, the conclusion of the paper's Conjecture 8 fails in the example above; it holds for the distinguished Borel subalgebras and for every Borel subalgebra of \(\mathfrak{gl}(m|n)\), so it cannot be called fully proved; and the chain-sum formula is, on \(\mathfrak g_0\), the classical lowering-operator formula, not a new formula. The state type by type and Borel by Borel, with the reasons, is in [Chapter 9](#/classification), the other Borel subalgebras in [Chapter 10](#/borels); the Lean state of every statement in [the formalization](#/lean); the step-by-step working for the exceptional types in [the worked examples](#/worked).

**Closed.** This work closed on 2026-12-06 and is not pursued further. What was not done is listed under “What remains” in [Chapter 9](#/classification), in the coverage table and “The question now” of [Chapter 10](#/borels), and in the items of [the formalization](#/lean) that are not written in Lean.

## What the paper says

Let \(\mathfrak g=\mathfrak{gl}(m|n)\), let \(\beta=\delta_s-\epsilon_t\) be an odd positive root, and let the weight \(\lambda\) be \(\beta\)-atypical: \((\lambda+\rho,\beta)=0\).

- **Theorem 1**: the closed formula \(S_{-\beta}=\sum_Jd_JE_J\) gives a singular vector \(S_{-\beta}v_\lambda^+\) of weight \(\lambda-\beta\) in \(M(\lambda)\), unique up to a scalar, hence \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\) ([Chapter 6](#/book/theorem-1)).
- **Theorem 5**: when \(\lambda\) and \(\lambda-\beta\) are both dominant integral, this vector descends to the singular vector of the Kac module \(K(\lambda)\), unique up to a scalar ([Chapter 7](#/book/kac-modules)).
- **\(\mathfrak{osp}\)**: for \(\beta=\delta_s-\epsilon_t\) the same formula holds (Proposition 9); for \(\beta=\delta_s+\epsilon_t\) the paper gives an example (Example 10) and poses Conjecture 8 for basic Lie superalgebras in general ([Chapter 8](#/book/osp)).

## How far it is verified

The site keeps three states apart.

- **Proved in Lean and certified by comparator** ({{certified}} statements in all): all of Theorem 1 (with its other half, zero off the hyperplane), the existence half of Corollary 3 (a Šapovalov element), Example 2, all of Proposition 9, Example 10 with its two misprinted monomials corrected, and Conjecture 8 for \(\beta=\delta_s+\epsilon_t\) in \(\mathfrak{osp}(2M+1|2N)\) and \(\mathfrak{osp}(2M|2N)\) (standard Borel subalgebra): \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\). The existence of the homomorphism was already known (Šapovalov elements). This singular vector also has an explicit formula, certified as well: the [chain-sum formula](#/c/chain-formula), not in the paper (one expression for the three kinds of roots \(\delta_s\pm\epsilon_t\) and \(\delta_s\)). On the hyperplane it is the unique singular vector, with one exception, \(\delta_s+\epsilon_t\) in \(\mathfrak{osp}(2M|2N)\): there it vanishes exactly on \(l_t=0\), and the singular vector is given by its derivative along \(\beta\), which is certified too.
- **Proved in the paper, not written in Lean**: Kac modules and Theorem 5. The “unique” of Corollary 3 is false as written (it holds only modulo a left ideal), and the corrected statement is not written in Lean either.
- **Computed**: the checks of the formula on small cases, the grounds of the errata, the dominance condition for Kac modules, the elimination for \(\mathfrak{osp}\) in small rank and the SageMath experiments. These are exact computations, not proofs.

For the exceptional types and the other Borel subalgebras see “The conclusions” above, [Chapter 9](#/classification) and [Chapter 10](#/borels). For the state of each item see [the formalization](#/lean); for how to read the Lean statements see [Appendix A](#/lean-reading); the paper can be read side by side with the Lean items ([the reader](#/paper/llw-2019?side=lean)).

## The structure of the book

- Part I is the preliminaries: Lie superalgebras and their classification (basic, strange and Cartan types; the roots, Borel subalgebras and odd reflections of the basic types), the enveloping superalgebra and the super PBW theorem, the notation for \(\mathfrak{gl}(m|n)\), Verma modules, singular vectors and atypical weights.
- Part II is the body of the paper: first an overview of the whole paper, then the formula and Theorem 1, and Kac modules and Theorem 5.
- Part III is \(\mathfrak{osp}\): Proposition 9, Example 10 and Conjecture 8, what is proved in Lean, and the chain-sum formula, which is not in the paper; the next chapter gathers the results of the book along the classification and the Borel subalgebras into a theorem (each part marked with how far it is verified) and a conjecture, and lists the state cell by cell; the chapter after it treats the other Borel subalgebras: every Borel subalgebra of \(\mathfrak{gl}(m|n)\) has the dichotomy with an explicit vector, what odd reflections carry over, and where the dichotomy fails; the last one is a combinatorial proof of uniqueness for \(\mathfrak{osp}(2|2m)\), a cutting game on a hairpin that can be [played on the page](#/thesis-game).
- Part IV is the computed checks: checking and guessing the formula, the dominance condition for Kac modules, elimination for \(\mathfrak{osp}\) in small rank, and the symbol criterion for uniqueness.
- Appendix A explains how to read the Lean statements; Appendix B lists the errata of the arXiv version.

Each chapter has an opening page saying what it is about; on the right of each section are its outline, its Lean state, and the sections it uses and is used by. Readers who know Lie superalgebras and Verma modules can start at [Chapter 5](#/paper-guide). The SageMath experiments and the term-by-term data of 28 cases are not part of the book; they are under “Computation” in the top bar ([experiments](#/experiments), [cases](#/cases)).
