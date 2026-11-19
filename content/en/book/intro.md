This site explains the paper of Liu–Luo–Wang, *Odd singular vector formula for general linear Lie superalgebras* (arXiv:1903.04683): a closed formula for an odd singular vector in a Verma module of \(\mathfrak{gl}(m|n)\), and its extension and conjecture for \(\mathfrak{osp}\). The main results of the paper are formalized in Lean 4. This page first says what the results are and how far they are verified, then describes the structure of the book.

## The results

Let \(\mathfrak g=\mathfrak{gl}(m|n)\), let \(\beta=\delta_s-\epsilon_t\) be an odd positive root, and let the weight \(\lambda\) be \(\beta\)-atypical: \((\lambda+\rho,\beta)=0\).

- **Theorem 1**: the closed formula \(S_{-\beta}=\sum_Jd_JE_J\) gives a singular vector \(S_{-\beta}v_\lambda^+\) of weight \(\lambda-\beta\) in \(M(\lambda)\), unique up to a scalar, hence \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\) ([Chapter 5](#/book/theorem-1)).
- **Theorem 5**: when \(\lambda\) and \(\lambda-\beta\) are both dominant integral, this vector descends to the singular vector of the Kac module \(K(\lambda)\), unique up to a scalar ([Chapter 6](#/book/kac-modules)).
- **\(\mathfrak{osp}\)**: for \(\beta=\delta_s-\epsilon_t\) the same formula holds (Proposition 9); for \(\beta=\delta_s+\epsilon_t\) the paper gives an example (Example 10) and poses Conjecture 8 for basic Lie superalgebras in general ([Chapter 7](#/book/osp)).

## How far they are verified

The site keeps three states apart.

- **Proved in Lean and certified by comparator** ({{certified}} statements in all): all of Theorem 1, Example 2, all of Proposition 9, and Conjecture 8 for \(\beta=\delta_s+\epsilon_t\) in \(\mathfrak{osp}(2M+1|2N)\) and \(\mathfrak{osp}(2M|2N)\) (standard Borel subalgebra): \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\). The proof of this theorem gives no formula for the singular vector; the existence of the homomorphism was already known (Musson's Šapovalov elements). Besides, there is a [chain-sum formula](#/c/chain-formula), not in the paper, for the three kinds of roots \(\delta_s\pm\epsilon_t\) and \(\delta_s\): the chain sum gives a vector of weight \(\lambda-\beta\), annihilated by \(\mathfrak n^+\) when \(2(\lambda+\rho,\beta)=(\beta,\beta)\), and nonzero when none of the linear forms of the formula vanishes; exactly where the vector vanishes is not written in Lean.
- **Proved in the paper, not written in Lean**: Corollary 3 (its “unique” holds only modulo a left ideal), Kac modules and Theorem 5, Example 10.
- **Computed**: the checks of the formula on small cases, the grounds of the errata, the dominance condition for Kac modules, the elimination for \(\mathfrak{osp}\) in small rank and the SageMath experiments. These are exact computations, not proofs.

Conjecture 8 for the exceptional Lie superalgebras is not written in Lean, so the paper's Conjecture 8 is not formalized in full. For the state of each item see [the formalization](#/lean); for how to read the Lean statements see [Appendix A](#/lean-reading); the paper can be read side by side with the Lean items ([the reader](#/paper/llw-2019?side=lean)).

## The structure of the book

- Part I is the preliminaries: Lie superalgebras and the super PBW theorem, the notation for \(\mathfrak{gl}(m|n)\), Verma modules, singular vectors and atypical weights.
- Part II is the body of the paper: first an overview of the whole paper, then the formula and Theorem 1, and Kac modules and Theorem 5.
- Part III is \(\mathfrak{osp}\): Proposition 9, Example 10 and Conjecture 8, what is proved in Lean, and the chain-sum formula, which is not in the paper.
- Part IV is the computed checks: checking and guessing the formula, the dominance condition for Kac modules, elimination for \(\mathfrak{osp}\) in small rank, and the symbol criterion for uniqueness.
- Appendix A explains how to read the Lean statements; Appendix B lists the errata of the arXiv version.

Each chapter has an opening page saying what it is about; on the right of each section are its outline, its Lean state, and the sections it uses and is used by. Readers who know Lie superalgebras and Verma modules can start at [Chapter 4](#/paper-guide). The SageMath experiments and the term-by-term data of 28 cases are not part of the book; they are under “Computation” in the top bar ([experiments](#/experiments), [cases](#/cases)).
