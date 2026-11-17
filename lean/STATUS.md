# Status

Updated 2026-11-17.

## Proved and checked by comparator

`scripts/comparator/run-all.sh` prints `Your solution is okay!` for both configurations
(4 targets).

| Statement | File | Paper |
| --- | --- | --- |
| `primitive_S_smul_hwv` | `Challenge/Singular.lean` | Theorem 1: for a `β`-atypical `λ`, `S_{-β} v_λ⁺` is annihilated by `n⁺` |
| `hasWeight_S_smul_hwv` | `Challenge/Singular.lean` | Theorem 1: `S_{-β} v_λ⁺` has weight `λ - β` (for every `λ`) |
| `hwv_ne_zero` | `Challenge/Existence.lean` | the Verma module `M(λ)` is not zero |
| `theorem_1_singular` | `Challenge/Existence.lean` | Theorem 1: for a `β`-atypical `λ`, `S_{-β} v_λ⁺` is a singular vector (not zero, annihilated by `n⁺`) of weight `λ - β` |

Together these are the existence half of Theorem 1. The proofs work over any field.

* `OddSingularVector/Singular.lean`: the vector is annihilated by `n⁺`, for any vector of weight
  `λ` annihilated by `n⁺` in any `U(gl(m|n))`-module. The sum over subsets is replaced by the
  recursion `h_p^x = E_{x,p} v`, `h_{r+1}^x = c_{r+1} h_r^x + E_{x,r+1} h_r^{r+1}`, for which
  `S v = h_{q-1}^q` (`OddSingularVector/Recursion.lean`), and an induction on `r` (`Stage`).
* `OddSingularVector/Model/`: a model of the Verma module, which the paper takes from the PBW
  theorem. On the super Fock space (polynomials in the even variables tensor the exterior algebra on
  the odd variables) the operators `rho lam i j` are built row by row (`step`) and satisfy the
  relations of `gl(m|n)` (`rho_rel`); the vacuum has weight `λ` and is annihilated by `n⁺`, so there
  is a homomorphism `M(λ) → Model lam`. In the model `S v` is computed and is not zero.

## Stated, not proved

| Statement | File | Paper |
| --- | --- | --- |
| `theorem_1_unique` | `Challenge/Main.lean` | Theorem 1: uniqueness |
| `theorem_1_hom` | `Challenge/Main.lean` | (1): `Hom_g(M(λ - β), M(λ)) = ℂ` |

These need the other half of the PBW theorem (the Verma module is spanned by the ordered monomials
applied to `v_λ⁺`), which is not formalized yet.

## Computed, not proved

`scripts/check_statements.py` transcribes the definitions of `OddSingularVector/Defs/GL.lean` and
evaluates the statements above by exact computation in Verma modules for all `(m, n, p, q)` with
`m + n ≤ 6`, on random rational weights; it also checks that deliberately wrong variants of the
definitions make the statements fail. This is a test of the statements, not a proof.

## Not written in Lean

Example 2, Corollary 3, §2.3 (Kac modules: Lemma 4, Theorem 5, Remark 7), §2.4 (`osp`: Conjecture 8,
Proposition 9, Example 10).

## Differences from the paper

* The Verma module is defined as a quotient of `U(gl(m|n))` by a left ideal, not as an induced
  module. The two agree; with the quotient the first half of Theorem 1 needs no PBW theorem.
* The paper quotes the PBW theorem. Here the part of it that is needed for existence is proved by
  constructing a module (`OddSingularVector/Model/`); the relations are not verified pair by pair but
  through brackets with the creation operators of one row and a formal Jacobi identity.
* Indices are positions `0, …, m + n - 1`; the dictionary is in `OddSingularVector/Defs/GL.lean`.
