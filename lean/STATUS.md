# Status

Updated 2026-11-17.

## Proved and checked by comparator

`scripts/comparator/run-all.sh` prints `Your solution is okay!` for the four configurations
(9 targets): Theorem 1 of the paper (6 statements) and Example 2 (3 statements).

| Statement | File | Paper |
| --- | --- | --- |
| `primitive_S_smul_hwv` | `Challenge/Singular.lean` | Theorem 1: for a `β`-atypical `λ`, `S_{-β} v_λ⁺` is annihilated by `n⁺` |
| `hasWeight_S_smul_hwv` | `Challenge/Singular.lean` | Theorem 1: `S_{-β} v_λ⁺` has weight `λ - β` (for every `λ`) |
| `hwv_ne_zero` | `Challenge/Existence.lean` | the Verma module `M(λ)` is not zero |
| `theorem_1_singular` | `Challenge/Existence.lean` | Theorem 1: for a `β`-atypical `λ`, `S_{-β} v_λ⁺` is a singular vector (not zero, annihilated by `n⁺`) of weight `λ - β` |
| `theorem_1_unique` | `Challenge/Main.lean` | Theorem 1: every vector of weight `λ - β` annihilated by `n⁺` is a scalar multiple of `S_{-β} v_λ⁺` |
| `theorem_1_hom` | `Challenge/Main.lean` | (1): `Hom_g(M(λ - β), M(λ)) = ℂ` |
| `example_2_1`, `example_2_2`, `example_2_3` | `Challenge/Examples.lean` | Example 2: the explicit formulas for `S_{-β}`, `β = δ_2 - ε_1`, `δ_3 - ε_1`, `δ_2 - ε_2` (identities in `U(gl(m|n))`, for every `λ`) |

The challenge statements are over `ℂ`. The proofs work over any field, except those of
`theorem_1_unique` and `theorem_1_hom`, which need characteristic zero.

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

## Stated, not proved

Nothing: every statement written in `Challenge/` is proved.

## Computed, not proved

`scripts/check_statements.py` transcribes the definitions of `OddSingularVector/Defs/GL.lean` and
evaluates the statements above by exact computation in Verma modules for all `(m, n, p, q)` with
`m + n ≤ 6`, on random rational weights; it also checks that deliberately wrong variants of the
definitions make the statements fail. This is a test of the statements, not a proof.

## Not written in Lean

Corollary 3, §2.3 (Kac modules: Lemma 4, Theorem 5, Remark 7), §2.4 (`osp`: Conjecture 8,
Proposition 9, Example 10).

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
