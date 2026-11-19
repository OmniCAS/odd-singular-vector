This site explains the paper of Liu–Luo–Wang, *Odd singular vector formula for general linear Lie superalgebras* (arXiv:1903.04683): a closed formula for an odd singular vector in a Verma module of \(\mathfrak{gl}(m|n)\), and its extension and conjecture for \(\mathfrak{osp}\). The main results of the paper are formalized in Lean 4. This page first says what the results are and how far they are verified, then describes the structure of the book.

## The results

Let \(\mathfrak g=\mathfrak{gl}(m|n)\), let \(\beta=\delta_s-\epsilon_t\) be an odd positive root, and let the weight \(\lambda\) be \(\beta\)-atypical: \((\lambda+\rho,\beta)=0\).

- **Theorem 1**: the closed formula \(S_{-\beta}=\sum_Jd_JE_J\) gives a singular vector \(S_{-\beta}v_\lambda^+\) of weight \(\lambda-\beta\) in \(M(\lambda)\), unique up to a scalar, hence \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\) ([Chapter 6](#/book/theorem-1)).
- **Theorem 5**: when \(\lambda\) and \(\lambda-\beta\) are both dominant integral, this vector descends to the singular vector of the Kac module \(K(\lambda)\), unique up to a scalar ([Chapter 7](#/book/kac-modules)).
- **\(\mathfrak{osp}\)**: for \(\beta=\delta_s-\epsilon_t\) the same formula holds (Proposition 9); for \(\beta=\delta_s+\epsilon_t\) the paper gives an example (Example 10) and poses Conjecture 8 for basic Lie superalgebras in general ([Chapter 8](#/book/osp)).
- **All types**: gathering the results of the book along the classification of Lie superalgebras gives a theorem: for every basic type (type A in the form \(\mathfrak{gl}(m|n)\)) with its distinguished Borel subalgebra and every odd positive root \(\beta\), the singular vectors of \(M(\lambda)\) of weight \(\lambda-\beta\) form exactly a line on the hyperplane \(2(\lambda+\rho,\beta)=(\beta,\beta)\), with an explicit spanning vector, and there are none off it. For types \(B\), \(C\), \(D\) this is certified in Lean; for type A the half on the hyperplane is certified and the half off it is the classical argument; the exceptional types have proofs on paper only; the same statement for every Borel subalgebra is a conjecture ([Chapter 9](#/classification)).

## How far they are verified

The site keeps three states apart.

- **Proved in Lean and certified by comparator** ({{certified}} statements in all): all of Theorem 1, Example 2, all of Proposition 9, and Conjecture 8 for \(\beta=\delta_s+\epsilon_t\) in \(\mathfrak{osp}(2M+1|2N)\) and \(\mathfrak{osp}(2M|2N)\) (standard Borel subalgebra): \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\). The existence of the homomorphism was already known (Musson's Šapovalov elements). This singular vector also has an explicit formula, certified as well: the [chain-sum formula](#/c/chain-formula), not in the paper (one expression for the three kinds of roots \(\delta_s\pm\epsilon_t\) and \(\delta_s\)). On the hyperplane it is the unique singular vector, with one exception, \(\delta_s+\epsilon_t\) in \(\mathfrak{osp}(2M|2N)\): there it vanishes exactly on \(l_t=0\), and the singular vector is given by its derivative along \(\beta\), which is certified too.
- **Proved in the paper, not written in Lean**: Corollary 3 (its “unique” holds only modulo a left ideal), Kac modules and Theorem 5, Example 10.
- **Computed**: the checks of the formula on small cases, the grounds of the errata, the dominance condition for Kac modules, the elimination for \(\mathfrak{osp}\) in small rank and the SageMath experiments. These are exact computations, not proofs.

Conjecture 8 for the exceptional Lie superalgebras is not written in Lean and has only proofs on paper (not checked by a human) and computed checks, so the paper's Conjecture 8 cannot be called fully proved, and it is not formalized in full. The state type by type, Borel by Borel and root by root is in [the classification and the state of each type](#/classification) (Chapter 9). For the state of each item see [the formalization](#/lean); for how to read the Lean statements see [Appendix A](#/lean-reading); the paper can be read side by side with the Lean items ([the reader](#/paper/llw-2019?side=lean)).

## The structure of the book

- Part I is the preliminaries: Lie superalgebras and their classification (basic, strange and Cartan types; the roots, Borel subalgebras and odd reflections of the basic types), the enveloping superalgebra and the super PBW theorem, the notation for \(\mathfrak{gl}(m|n)\), Verma modules, singular vectors and atypical weights.
- Part II is the body of the paper: first an overview of the whole paper, then the formula and Theorem 1, and Kac modules and Theorem 5.
- Part III is \(\mathfrak{osp}\): Proposition 9, Example 10 and Conjecture 8, what is proved in Lean, and the chain-sum formula, which is not in the paper; the next chapter gathers the results of the book along the classification and the Borel subalgebras into a theorem (each part marked with how far it is verified) and a conjecture, and lists the state cell by cell; the last one restates the combinatorial proof of uniqueness for \(\mathfrak{osp}(2|2m)\) in a master's thesis, a cutting game that can be [played on the page](#/thesis-game).
- Part IV is the computed checks: checking and guessing the formula, the dominance condition for Kac modules, elimination for \(\mathfrak{osp}\) in small rank, and the symbol criterion for uniqueness.
- Appendix A explains how to read the Lean statements; Appendix B lists the errata of the arXiv version.

Each chapter has an opening page saying what it is about; on the right of each section are its outline, its Lean state, and the sections it uses and is used by. Readers who know Lie superalgebras and Verma modules can start at [Chapter 5](#/paper-guide). The SageMath experiments and the term-by-term data of 28 cases are not part of the book; they are under “Computation” in the top bar ([experiments](#/experiments), [cases](#/cases)).
