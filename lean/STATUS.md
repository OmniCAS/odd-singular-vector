# Status

Updated 2026-11-17.

## Proved and checked by comparator

Nothing yet.

## Stated, not proved

| Statement | File | Paper |
| --- | --- | --- |
| `primitive_S_smul_hwv`, `hasWeight_S_smul_hwv` | `Challenge/Singular.lean` | Theorem 1: the vector is annihilated by `n⁺`; its weight |
| `hwv_ne_zero`, `theorem_1_singular` | `Challenge/Main.lean` | Theorem 1: the vector is not zero |
| `theorem_1_unique` | `Challenge/Main.lean` | Theorem 1: uniqueness |
| `theorem_1_hom` | `Challenge/Main.lean` | (1): `Hom_g(M(λ - β), M(λ)) = ℂ` |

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
