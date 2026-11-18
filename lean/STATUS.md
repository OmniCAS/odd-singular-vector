# Status

Updated 2026-11-17.

## Proved and checked by comparator

`scripts/comparator/run-all.sh` prints `Your solution is okay!` for the seven configurations
(15 targets): Theorem 1 of the paper (6 statements), Example 2 (3 statements) and Proposition 9
(6 statements).

| Statement | File | Paper |
| --- | --- | --- |
| `primitive_S_smul_hwv` | `Challenge/Singular.lean` | Theorem 1: for a `β`-atypical `λ`, `S_{-β} v_λ⁺` is annihilated by `n⁺` |
| `hasWeight_S_smul_hwv` | `Challenge/Singular.lean` | Theorem 1: `S_{-β} v_λ⁺` has weight `λ - β` (for every `λ`) |
| `hwv_ne_zero` | `Challenge/Existence.lean` | the Verma module `M(λ)` is not zero |
| `theorem_1_singular` | `Challenge/Existence.lean` | Theorem 1: for a `β`-atypical `λ`, `S_{-β} v_λ⁺` is a singular vector (not zero, annihilated by `n⁺`) of weight `λ - β` |
| `theorem_1_unique` | `Challenge/Main.lean` | Theorem 1: every vector of weight `λ - β` annihilated by `n⁺` is a scalar multiple of `S_{-β} v_λ⁺` |
| `theorem_1_hom` | `Challenge/Main.lean` | (1): `Hom_g(M(λ - β), M(λ)) = ℂ` |
| `example_2_1`, `example_2_2`, `example_2_3` | `Challenge/Examples.lean` | Example 2: the explicit formulas for `S_{-β}`, `β = δ_2 - ε_1`, `δ_3 - ε_1`, `δ_2 - ε_2` (identities in `U(gl(m|n))`, for every `λ`) |
| `prop_9_primitive` | `Challenge/Osp.lean` | Proposition 9: for `osp(2M|2N)` and `osp(2M+1|2N)`, `β = δ_s - ε_t` and a `β`-atypical `λ`, `S_{-β} v_λ⁺` is annihilated by `n⁺` |
| `prop_9_weight` | `Challenge/Osp.lean` | Proposition 9: `S_{-β} v_λ⁺` has weight `λ - β` (for every `λ`) |
| `hwvO_ne_zero` | `Challenge/OspExistence.lean` | the Verma module of `osp` is not zero |
| `prop_9_singular` | `Challenge/OspExistence.lean` | Proposition 9: `S_{-β} v_λ⁺` is a singular vector (not zero, annihilated by `n⁺`) of weight `λ - β` |
| `prop_9_unique` | `Challenge/OspUnique.lean` | Proposition 9: every vector of weight `λ - β` annihilated by `n⁺` is a scalar multiple of `S_{-β} v_λ⁺` |
| `prop_9_hom` | `Challenge/OspUnique.lean` | Conjecture 8 for `osp` and `β = δ_s - ε_t`: `Hom_g(M(λ - β), M(λ)) = ℂ` |

The challenge statements are over `ℂ`. The proofs work over any field, except those of the
uniqueness statements (`theorem_1_unique`, `theorem_1_hom`, `prop_9_unique`, `prop_9_hom`), which
need characteristic zero.

* `OddSingularVector/Singular.lean`: the vector is annihilated by `n⁺`, for any vector of weight
  `λ` annihilated by `n⁺` in any `U(gl(m|n))`-module. The sum over subsets is replaced by the
  recursion `h_p^x = E_{x,p} v`, `h_{r+1}^x = c_{r+1} h_r^x + E_{x,r+1} h_r^{r+1}`, for which
  `S v = h_{q-1}^q` (`OddSingularVector/Recursion.lean`), and an induction on `r` (`Stage`).
* `OddSingularVector/Model/`: a model of the Verma module, which the paper takes from the PBW
  theorem. On the super Fock space (polynomials in the even variables tensor the exterior algebra on
  the odd variables) the operators `rho lam i j` are built row by row (`step`) and satisfy the
  relations of `gl(m|n)` (`rho_rel`); the vacuum has weight `λ` and is annihilated by `n⁺`, so there
  is a homomorphism `M(λ) → Model lam`. In the model `S v` is computed and is not zero.
* `OddSingularVector/Span.lean`, `OddSingularVector/Weight.lean`: the Verma module is spanned by
  the ordered monomials `E_{a₁,b₁} ⋯ E_{a_k,b_k} v_λ⁺` (`a_i > b_i`, `a₁ ≥ ⋯ ≥ a_k`), and a vector of
  weight `λ - β` is a combination of the chains `E_{q,r₁} E_{r₁,r₂} ⋯ E_{r_k,p} v_λ⁺`.
* `OddSingularVector/Model/Unique.lean`: uniqueness. In the model a chain is a monomial in the
  creation operators and the annihilation operators read off coefficients; a combination of chains
  annihilated by the `E_{a,a+1}` is determined by the coefficient of its longest chain.

* `OddSingularVector/OSP/`: Proposition 9, first part. The generators `T a b` of `U(osp)` satisfy
  the relations of `gl(N|M)`, so the first half of Theorem 1 (proved for every module) applies; the
  remaining positive root vectors span a subspace stable under the bracket with `gl(N|M)`, so they
  annihilate `S v` as well. Each relation of `U(osp)` comes from an identity between matrices.
  Non-vanishing (`OSP/Model.lean`, `Restrict.lean`, `Intertwine.lean`, `Existence.lean`): `osp` is put
  inside `gl(V)`, with the basis of `V` ordered so that the positive root vectors of `osp` are upper
  triangular, and the model of `Model/` (which works for every parity sequence) is restricted to
  `osp`; no bracket of `osp` has to be computed, because the relations of `U(osp)` are the brackets of
  the matrices. Setting the variables outside a block to zero maps this module to the model of
  `gl(N|M)`, compatibly with the generators `T a b`, and sends `S v` to the vector of `gl(N|M)`.
  Uniqueness (`OSP/Unique.lean`): `U(osp) v` is spanned by the vectors `x₁ ⋯ x_k u v` with
  `u ∈ U(gl(N|M))` and the `x_i` negative root vectors outside `gl(N|M)`; the sum of the Cartan
  generators separates the part with `k = 0`, which contains the vectors of weight `λ - β`; and the
  uniqueness argument of `gl(N|M)`, proved for any module that maps to the model, applies.

## Stated, not proved

`Challenge/OspConjecture.lean` has no solution file. It contains one statement, an open conjecture:

| Statement | Paper |
| --- | --- |
| `conjecture_8_plus` | Conjecture 8 for `osp` and `β = δ_s + ε_t`: `Hom_g(M(λ - β), M(λ)) = ℂ` |

Every statement of the other files of `Challenge/` is proved.

## Computed, not proved

`scripts/check_statements.py` transcribes the definitions of `OddSingularVector/Defs/GL.lean` and
evaluates the statements above by exact computation in Verma modules for all `(m, n, p, q)` with
`m + n ≤ 6`, on random rational weights; it also checks that deliberately wrong variants of the
definitions make the statements fail. This is a test of the statements, not a proof.

`scripts/check_osp.py` does the same for `OddSingularVector/Defs/OSP.lean`, on the 12 algebras
`osp(2M|2N)`, `osp(2M+1|2N)` with `N + M ≤ 4`. It tests the definitions (the matrices of the
generators span a space of the dimension of `osp`, closed under the super bracket; they preserve one
even supersymmetric bilinear form; for `osp(2M|2N)` they are the root vectors printed in the paper,
with one sign corrected) and the statements (Proposition 9 including non-vanishing and uniqueness,
30 cases; Conjecture 8 for `δ_s + ε_t` at 10 random points).

## Not written in Lean

Corollary 3, §2.3 (Kac modules: Lemma 4, Theorem 5, Remark 7), Example 10, and Conjecture 8 for
the exceptional Lie superalgebras.

## Differences from the paper

* The Verma module is defined as a quotient of `U(gl(m|n))` by a left ideal, not as an induced
  module. The two agree; with the quotient the first half of Theorem 1 needs no PBW theorem.
* The paper quotes the PBW theorem. Here the parts of it that are needed are proved: a module is
  constructed (`OddSingularVector/Model/`; the relations are not verified pair by pair but through
  brackets with the creation operators of one row and a formal Jacobi identity), and the Verma
  module is shown to be spanned by the ordered monomials (`OddSingularVector/Span.lean`). That the
  model is isomorphic to the Verma module is not stated as a theorem; only the linear independence
  of the chains is proved (`ChnV.eq_zero`), which is what uniqueness needs.
* Uniqueness: the paper compares coefficients by a descending induction on the size of the subset
  `J`. Here the same triangular structure is organized row by row, with no sums over subsets. It
  shows slightly more: the vectors of weight `λ - β` annihilated by `E_{a,a+1}` for `a ≤ q - 2`
  already form a space of dimension at most one, for every `λ`.
* Indices are positions `0, …, m + n - 1`; the dictionary is in `OddSingularVector/Defs/GL.lean`.
* `osp`: the paper gives the root vectors of `osp(2m|2n)` as matrices. The definition here uses
  these matrices, with the sign of `e_{δ_i - δ_j}` corrected (with the printed sign they do not span
  a Lie superalgebra), and takes the enveloping algebra of their span; no structure constant is typed
  in. The root vectors of `osp(2m+1|2n)`, which the paper does not print, are the ones that preserve
  the same bilinear form. The paper's proof of Proposition 9 is one sentence ("the same proof as for
  Theorem 1"); here it is reduced to Theorem 1 through the subalgebra `gl(N|M)`, which needs the
  embedding of `osp` in `gl(V)` for non-vanishing and a spanning statement for uniqueness.
