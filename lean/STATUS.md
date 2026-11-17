# Status

Updated 2026-11-17.

## Proved and checked by comparator

`scripts/comparator/run-all.sh` prints `Your solution is okay!` for `comparator/singular.json`
(2 targets).

| Statement | File | Paper |
| --- | --- | --- |
| `primitive_S_smul_hwv` | `Challenge/Singular.lean` | Theorem 1: for a `β`-atypical `λ`, `S_{-β} v_λ⁺` is annihilated by `n⁺` |
| `hasWeight_S_smul_hwv` | `Challenge/Singular.lean` | Theorem 1: `S_{-β} v_λ⁺` has weight `λ - β` (for every `λ`) |

These two statements do **not** say that the vector is non-zero. That, and uniqueness, are in
`Challenge/Main.lean` and are not proved.

The proof (`OddSingularVector/Singular.lean`) works over any field and for any vector of weight `λ`
annihilated by `n⁺` in any `U(gl(m|n))`-module (`isPrimitive_S_smul`, `hasWeight_S_smul`). It does
not regroup the sum over subsets as the paper does; it uses the recursion
`h_p^x = E_{x,p} v`, `h_{r+1}^x = c_{r+1} h_r^x + E_{x,r+1} h_r^{r+1}`, for which `S v = h_{q-1}^q`
(`OddSingularVector/Recursion.lean`), and an induction on `r` (`Stage`).

## Stated, not proved

| Statement | File | Paper |
| --- | --- | --- |
| `hwv_ne_zero`, `theorem_1_singular` | `Challenge/Main.lean` | Theorem 1: the vector is not zero |
| `theorem_1_unique` | `Challenge/Main.lean` | Theorem 1: uniqueness |
| `theorem_1_hom` | `Challenge/Main.lean` | (1): `Hom_g(M(λ - β), M(λ)) = ℂ` |

These need a model of the Verma module (a form of the PBW theorem for `gl(m|n)`), which is not
formalized yet.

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
* Indices are positions `0, …, m + n - 1`; the dictionary is in `OddSingularVector/Defs/GL.lean`.
