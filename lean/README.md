# Lean formalization

This directory is a Lean 4 project (a Lake package). Run the commands below from this directory.

It formalizes

> Jie Liu, Li Luo, Weiqiang Wang, *Odd singular vector formula for general linear Lie
> superalgebras*, [arXiv:1903.04683](https://arxiv.org/abs/1903.04683).

Toolchain: Lean `v4.35.0`, Mathlib `v4.35.0`.

**Status.** Theorem 1, Example 2 and Proposition 9 of the paper are proved and checked by
comparator (15 statements, over `ℂ`), and so is Conjecture 8 for `osp(2M+1|2N)` and the roots
`δ_s + ε_t` (3 statements, one of them also for `osp(2M|2N)`). Theorem 1:
the Verma module is not zero; for a `β`-atypical weight the vector given by the formula is a singular
vector (not zero, annihilated by `n⁺`) of weight `λ - β`; every vector of that weight annihilated by
`n⁺` is a scalar multiple of it; `Hom_g(M(λ - β), M(λ))` is one-dimensional. Example 2: the
definition of `S_{-β}` gives the three formulas printed in the paper. Proposition 9 (for `osp`):
the vector given by the same formula is the unique singular vector of weight `λ - β`, and
`Hom_g(M(λ - β), M(λ))` is one-dimensional. For the roots `δ_s + ε_t` of `osp`: for a
`β`-atypical weight `λ` there is a non-zero homomorphism `M(λ - β) → M(λ)`, for `osp(2M+1|2N)` and
for `osp(2M|2N)`; for `osp(2M+1|2N)` and every weight `λ`, `Hom_g(M(λ - β), M(λ))` has dimension
at most one; so for `osp(2M+1|2N)` and a `β`-atypical weight, `Hom_g(M(λ - β), M(λ)) = ℂ` (all
three proved and checked by comparator). The uniqueness for `osp(2M|2N)`, and so the statement of
Conjecture 8 for the two series together, is stated and not proved. Corollary 3
and the Kac modules are not written in Lean. See `STATUS.md`.

## Main statement

For `gl(m|n)`, an odd positive root `β = δ_s - ε_t` and a weight `λ` with `(λ + ρ, β) = 0`
(`β`-atypical), the paper gives a closed formula `S_{-β}` such that `S_{-β} v_λ⁺` is a singular
vector of weight `λ - β` in the Verma module `M(λ)`, unique up to a scalar.

`Challenge/Singular.lean` states that the vector is annihilated by `n⁺` and has the right weight:

```lean
theorem OddSingularVector.primitive_S_smul_hwv {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (lam : Idx m n → ℂ) (hlam : Atypical lam p q) :
    IsPrimitive ℂ m n (S lam p q • hwv lam)

theorem OddSingularVector.hasWeight_S_smul_hwv {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (lam : Idx m n → ℂ) :
    HasWeight ℂ (shift lam p q) (S lam p q • hwv lam)
```

`Challenge/Existence.lean` states that the vector is a singular vector: `hwv_ne_zero` (the Verma
module is not zero) and

```lean
theorem OddSingularVector.theorem_1_singular {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (lam : Idx m n → ℂ) (hlam : Atypical lam p q) :
    IsSingular ℂ m n (S lam p q • hwv lam) ∧ HasWeight ℂ (shift lam p q) (S lam p q • hwv lam)
```

`Challenge/Main.lean` states uniqueness and the statement (1) of the paper:

```lean
theorem OddSingularVector.theorem_1_unique {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (lam : Idx m n → ℂ) (hlam : Atypical lam p q) (w : Verma lam)
    (hw : IsPrimitive ℂ m n w) (hwt : HasWeight ℂ (shift lam p q) w) :
    ∃ c : ℂ, w = algebraMap ℂ (U ℂ m n) c • (S lam p q • hwv lam)

theorem OddSingularVector.theorem_1_hom {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (lam : Idx m n → ℂ) (hlam : Atypical lam p q) :
    ∃ f : Verma (shift lam p q) →ₗ[U ℂ m n] Verma lam, f ≠ 0 ∧
      ∀ g : Verma (shift lam p q) →ₗ[U ℂ m n] Verma lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (U ℂ m n) c • f x
```

`Challenge/Examples.lean` states Example 2 (`example_2_1`, `example_2_2`, `example_2_3`): for
`β = δ_2 - ε_1`, `δ_3 - ε_1`, `δ_2 - ε_2` the definition `S` is the expression printed in the paper.

`Challenge/Osp.lean` states the first part of Proposition 9 for `osp(2M|2N)` and `osp(2M+1|2N)`:

```lean
theorem OddSingularVector.prop_9_primitive {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : Atypical lam p q) :
    IsPrimitiveO ℂ odd N M (SO odd lam p q • hwvO odd lam)
```

and `prop_9_weight`; `Challenge/OspExistence.lean` states `hwvO_ne_zero` and `prop_9_singular`;
`Challenge/OspUnique.lean` states `prop_9_unique` and `prop_9_hom`. `Challenge/OspConjecture.lean`
states the open `conjecture_8_plus`, which is not proved.

## What the definitions say

Everything the statements depend on is in `OddSingularVector/Defs/GL.lean` (about 170 lines).

* **Indices.** The paper's index set `I = {m̄ < ⋯ < 1̄ < 1 < ⋯ < n}` is the set of positions
  `0, …, m + n - 1` (`Idx m n = Fin (m + n)`): position `p < m` is `\overline{m - p}`, position
  `m + j - 1` is `j`. The positions `< m` are even.
* **`U K m n`** is `U(gl(m|n))`: the free algebra on symbols `E i j` modulo
  `E_{ij} E_{kl} - (-1)^{|E_{ij}||E_{kl}|} E_{kl} E_{ij} = δ_{jk} E_{il} - (-1)^{|E_{ij}||E_{kl}|} δ_{li} E_{kj}`.
* **`Verma lam`** is `U ⧸ (left ideal generated by E i j (i < j) and E i i - lam i)`, and `hwv lam`
  is the class of `1`. A weight `λ = (a_m, …, a_1 | b_1, …, b_n)` is the function `lam` with
  `a_i = lam (m - i)`, `b_j = lam (m + j - 1)`.
* **`IsPrimitive`**: annihilated by all `E i j`, `i < j`. **`IsSingular`**: non-zero and primitive.
  **`HasWeight μ`**: `E i i` acts by `μ i`.
* **`β = δ_s - ε_t`** is the pair of positions `p = m - s < m ≤ q = m + t - 1`.
  `Atypical lam p q` is formula (2), `a_s + b_t + s - t = 0`; `shift lam p q` is `λ - β`;
  `cCoeff` is (3)–(4); `EJ`, `dJ`, `S` are (5)–(7).

For `osp` everything is in `OddSingularVector/Defs/OSP.lean` (about 260 lines, with a dictionary to
the paper at the top): the root vectors of Section 2.4 as matrices (`Gen`, `mat`), the enveloping
algebra `UO K odd N M` of their span (`odd = false` is `osp(2M|2N)`, `odd = true` is
`osp(2M+1|2N)`), its Verma modules, and the formula `SO`.

## Layout

| Path | Content |
| --- | --- |
| `Challenge/` | the statements, with `sorry` (trusted) |
| `Solution/` | the same statements, proved (`Singular.lean`, `Existence.lean`, `Main.lean`, `Examples.lean`, `Osp.lean`, `OspExistence.lean`, `OspUnique.lean`; there is no solution for `Challenge/OspConjecture.lean`) |
| `comparator/` | one comparator configuration for each pair `Challenge/X.lean`, `Solution/X.lean` |
| `OddSingularVector/Defs/` | the trusted definitions |
| `OddSingularVector/` | the development: `Basic.lean` (the relations, weights), `Recursion.lean` (formula (7) as a recursion), `Singular.lean` (the vector is annihilated by `n⁺`), `Examples.lean` (formula (7) for short intervals), `Span.lean` (the ordered monomials span), `Weight.lean` (weights of the monomials; the vectors of weight `λ - β` are combinations of chains) |
| `OddSingularVector/Model/` | a model of the Verma module: `Fock.lean` (the super Fock space, for any parity sequence), `Super.lean` (formal super brackets), `Step.lean`, `Closure.lean`, `Induct.lean` (one row of the construction and the proof of the relations), `Stages.lean` (all rows), `Rep.lean` (the module, the map from `M(λ)`, non-vanishing), `Unique.lean` (uniqueness, homomorphisms) |
| `OddSingularVector/OSP/` | `osp`: `Basic.lean` (relations of the enveloping algebra from identities between matrices), `Prop9.lean` (annihilated by `n⁺`, weight), `Model.lean` (a module with a highest weight vector, inside the model of `gl(V)`), `Restrict.lean`, `Intertwine.lean` (restriction to the model of `gl(N|M)`), `Existence.lean` (non-vanishing), `Unique.lean` (spanning, uniqueness, homomorphisms) |
| `scripts/check_statements.py`, `scripts/check_osp.py`, `scripts/superpbw.py` | numerical tests of the definitions and of the statements on small `gl(m|n)` and `osp` (not a proof) |
| `scripts/comparator/` | acceptance check with `comparator` |
| `docs/formalization.yaml`, `docs/formalization.json` | registry of the items |

The files in `Challenge/` and `OddSingularVector/Defs/` import nothing of this repository outside
`OddSingularVector/Defs/`; `scripts/export_formalization.py --check` verifies this.

## Commands

```bash
lake build                                   # definitions, statements, development
python3 scripts/check_statements.py          # the statements on small cases; controls must fail
python3 scripts/check_osp.py 4               # the definitions and statements for osp
python3 scripts/export_formalization.py      # writes docs/formalization.json
python3 scripts/export_formalization.py --check
scripts/comparator/run-all.sh                # prints "Your solution is okay!" for each configuration
```

A statement counts as proved only when [comparator](https://github.com/leanprover/comparator)
accepts the solution file against the challenge file: same statement, no axioms beyond `propext`,
`Quot.sound`, `Classical.choice`, and the proof replays in the Lean kernel.
