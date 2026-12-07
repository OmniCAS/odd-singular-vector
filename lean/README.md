# Lean formalization

This directory is a Lean 4 project (a Lake package). Run the commands below from this directory.

It formalizes

> Jie Liu, Li Luo, Weiqiang Wang, *Odd singular vector formula for general linear Lie
> superalgebras*, [arXiv:1903.04683](https://arxiv.org/abs/1903.04683).

Toolchain: Lean `v4.35.0`, Mathlib `v4.35.0`.

**Status.** Theorem 1, Example 2 and Proposition 9 of the paper are proved and checked by
comparator (15 statements, over `ℂ`), and so is Conjecture 8 for the ortho-symplectic Lie
superalgebras `osp(2M+1|2N)`, `osp(2M|2N)` and the roots `δ_s + ε_t` (5 statements). Theorem 1:
the Verma module is not zero; for a `β`-atypical weight the vector given by the formula is a singular
vector (not zero, annihilated by `n⁺`) of weight `λ - β`; every vector of that weight annihilated by
`n⁺` is a scalar multiple of it; `Hom_g(M(λ - β), M(λ))` is one-dimensional. Example 2: the
definition of `S_{-β}` gives the three formulas printed in the paper. Proposition 9 (for `osp`):
the vector given by the same formula is the unique singular vector of weight `λ - β`, and
`Hom_g(M(λ - β), M(λ))` is one-dimensional. For the roots `δ_s + ε_t` of `osp` (the two series):
for a `β`-atypical weight `λ`, `Hom_g(M(λ - β), M(λ)) = ℂ`; separately, a non-zero homomorphism
`M(λ - β) → M(λ)` exists for a `β`-atypical weight, and for every weight `λ` the space
`Hom_g(M(λ - β), M(λ))` has dimension at most one. There is an explicit formula for the singular
vector, stated and proved separately (9 statements, checked by comparator; the existence proof
above was written before it and uses a limit instead): an explicit chain sum, not in the paper, for the roots `δ_s + ε_t`, `δ_s - ε_t` and
`δ_s` of `osp`; the vector it gives has weight `λ - β`, is annihilated by `n⁺` on the hyperplane
`2 (λ + ρ, β) = (β, β)`. Where it vanishes is also proved (5 statements): never for
`osp(2M+1|2N)` and never for the roots `δ_s - ε_t`; for `osp(2M|2N)` and `δ_s + ε_t` exactly on
the hyperplane `l_t = 0`; and where it is not zero it spans the singular vectors of weight
`λ - β` (for the root `δ_s` for every `M ≥ 0`, including `osp(1|2N)`; 2 statements). On `l_t = 0` the derivative of the chain sum along `β` is a singular vector and spans
(6 statements), so that for `osp(2M|2N)` there is an explicit spanning singular vector at every
`β`-atypical weight. Off the hyperplane there is no singular vector of weight `λ - β` and every
homomorphism `M(λ - β) → M(λ)` is zero, for the three kinds of roots (6 statements; the classical
Casimir argument). For `osp(2M|2N)` with the other Borel subalgebra, the `ε`'s first, the same
results hold for the roots `ε_p ± δ_q` (14 statements): the chain-sum vector has weight `λ - β`
and never vanishes, on the hyperplane it is annihilated by `n⁺` and spans, `Hom = ℂ`, and off the
hyperplane there is no singular vector. The formula is not in the paper; its `g_0` part is the classical lowering-operator
formula of the Mickelsson–Zhelobenko algebras. For the exceptional Lie superalgebra `D(2,1;α)`
with the Borel subalgebra of the first row of Table 3 of the paper of this repository, the same
results hold for its four odd positive roots (7 statements; stated for every `α`, which is
`D(2,1;α)` for `α ≠ 0, -1`). For `G(3)` with the Borel subalgebra of the second row of Table 3,
on the hyperplane `2 (λ + ρ, β) = (β, β)` the singular vectors of weight `λ - β` form a line and
`Hom = ℂ`, and off it there is none and `Hom = 0`, for its seven odd positive roots `δ + μ`,
including the non-isotropic root `δ` (4 statements). For `F(4)` with its distinguished Borel
subalgebra (row (i) of Table 3) the same holds for its eight odd positive roots
`½(δ ± ε_1 ± ε_2 ± ε_3)` (4 statements). For `gl(m|n)`, off the hyperplane there is no singular vector of weight
`λ - β` and `Hom = 0` (2 statements, the Casimir argument). For `G(3)` and `F(4)` (i) the explicit vector of
Definition 8.6, a product of shifted Casimir elements applied to `f_β v_λ⁺`, has weight `λ - β`, is
annihilated by `n⁺` on the hyperplane and spans there, and vanishes exactly where Proposition 8.10 says
(13 statements). The two other Borel subalgebras of `D(2,1;α)` with one odd simple root satisfy the
same seven statements (an isomorphism permuting the three copies of `sl(2)` carries each to the first one;
7 statements), and Theorem 8.1 holds for `F(4)` with the Borel subalgebra of row (ii) of Table 3 (4
statements). Corollary 3 (existence half), Example 10 (with the two misprinted monomials corrected) and,
for `osp(2M|2N)` and `δ_s + ε_t`, the chain-sum vector divided by `2 l_t` as a polynomial family that never
vanishes are proved (2 + 5 + 1 statements). So are `gl(m|n)` with its second Borel subalgebra with one odd
simple root (9 statements), `sl(m|n)` for `m ≠ n` by restriction from `gl(m|n)` (8 statements), the vector of
Definition 8.6 for `F(4)` row (ii) (8 statements), and, for the three roots of `F(4)` (i) where that vector
vanishes on a hyperplane, its quotient by the linear form as a polynomial family that never vanishes (1
statement). `sl(m|n)` with its second Borel subalgebra (7 statements) and, for `m ≠ n`, the identification
of `Usl` with the enveloping algebra of `sl(m|n)` (2 statements) are proved as well. A certified counterexample: for `D(2,1;α)` with the Borel subalgebra with
three odd simple roots, `β = ε_1 + ε_2 + ε_3`, `λ = 0`, the singular vectors of weight `-β` form a plane (3
statements); for that Borel subalgebra and that root the complete answer is proved for every `λ` (7 statements):
no singular vector of weight `λ - β` and `Hom = 0` off the hyperplane, a line and `Hom = ℂ` on it for `λ ≠ 0, β`,
a plane and `dim Hom = 2` for `λ = 0` and `λ = β`. In all, 159 statements in 36 comparator configurations. The
Kac modules are not written in Lean. See `STATUS.md`.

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

`Challenge/GlOffHyperplane.lean` states the other half of the dichotomy, which is not in the paper:
if `λ` is not `β`-atypical, `M(λ)` has no non-zero vector of weight `λ - β` annihilated by `n⁺`
(`theorem_1_off`) and every homomorphism `M(λ - β) → M(λ)` is zero (`theorem_1_hom_off`).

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
`Challenge/OspUnique.lean` states `prop_9_unique` and `prop_9_hom`. `Challenge/OspPlusUnique.lean`,
`Challenge/OspPlus.lean` and `Challenge/OspConjecture.lean` state Conjecture 8 for the roots
`δ_s + ε_t` of `osp` (`conjecture_8_plus`: `Hom_g(M(λ - β), M(λ)) = ℂ`).

`Challenge/OspChain.lean` states the chain-sum formula, for instance

```lean
theorem OddSingularVector.chain_plus_primitive {N M : ℕ} (odd : Bool) (p q : Idx N M)
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus odd lam p q) :
    IsPrimitiveO ℂ odd N M (chainO odd lam (some (true, q)) p • hwvO odd lam)
```

and the same for the weight, for non-vanishing, and for the roots `δ_s - ε_t` and `δ_s`.
`Challenge/OspChainZero.lean` states where the chain-sum vector vanishes and that it spans;
`Challenge/OspChainUnique.lean` states that it spans for the roots `δ_s - ε_t` and `δ_s`, and that
`Hom_g(M(λ - δ_s), M(λ)) = ℂ` for `osp(2M+1|2N)`, `M ≥ 1`.
`Challenge/OspChainDeriv.lean` states that on `l_t = 0`, where the chain-sum vector for
`osp(2M|2N)` and `δ_s + ε_t` vanishes, the derivative `dchainO` of the chain sum along `β` gives a
singular vector that spans, and that `dchainO` is this derivative.
`Challenge/OspChainUniqueAll.lean` states the same two statements for the root `δ_s` for every
`M ≥ 0` (the new case is `osp(1|2N)`).
`Challenge/OspEps.lean` states the same results for `osp(2M|2N)` with the Borel subalgebra in
which the `ε`'s come first and the roots `ε_p ± δ_q`, with the definitions in
`OddSingularVector/Defs/OSPEps.lean`.
`Challenge/D21.lean` states the same kind of results for the exceptional Lie superalgebra
`D(2,1;α)` with the Borel subalgebra of the first row of Table 3 of the paper of this repository and
its four odd positive roots, with the definitions in `OddSingularVector/Defs/D21.lean`.
`Challenge/G3.lean` states Theorem 8.1 of
the paper of this repository for `G(3)` and the Borel subalgebra of the second row of Table 3, with
the definitions in `OddSingularVector/Defs/G3.lean`.
`Challenge/F4.lean` states
Theorem 8.1 of the paper of this repository for `F(4)` and its distinguished Borel subalgebra (row
(i) of Table 3), with the definitions in `OddSingularVector/Defs/F4.lean`.
`Challenge/D21Borel.lean` states the results of `Challenge/D21.lean` for the two other Borel
subalgebras of `D(2,1;α)` with one odd simple root, with the definitions in
`OddSingularVector/Defs/D21Borel.lean`. `Challenge/F4ii.lean` states Theorem 8.1 for `F(4)` and the Borel
subalgebra of row (ii) of Table 3, with the definitions in `OddSingularVector/Defs/F4ii.lean`.
`Challenge/GLShapovalov.lean` states Corollary 3 (existence half), with the definitions in
`OddSingularVector/Defs/GLShapovalov.lean`. `Challenge/OspExample10.lean` states Example 10 with the two
misprinted monomials corrected, with the definitions in `OddSingularVector/Defs/OSPExample10.lean`.
`Challenge/OspChainDiv.lean` states that the chain-sum vector divided by `2 l_t` is a polynomial family
that never vanishes.
`Challenge/OspOffHyperplane.lean` states that off the hyperplane `2 (λ + ρ, β) = (β, β)` every
vector of weight `λ - β` annihilated by `n⁺` is zero, and every homomorphism `M(λ - β) → M(λ)` is
zero, for `β = δ_s + ε_t`, `δ_s - ε_t` and (for `osp(2M+1|2N)`, every `M ≥ 0`) `δ_s`.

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
`osp(2M+1|2N)`), its Verma modules, and the formula `SO`. The chain-sum formula `chainO` is in
`OddSingularVector/Defs/OSPChain.lean` (about 150 lines, with the formula written out at the top).
Its derivative `dchainO` along `δ_s + ε_t` is in `OddSingularVector/Defs/OSPChainDeriv.lean`.
The definitions for the Borel subalgebra in which the `ε`'s come first (positive generators,
Verma module, hyperplanes, chain sum `chainE`) are in `OddSingularVector/Defs/OSPEps.lean`.
The definitions for `D(2,1;α)` (a basis and its brackets, written once: `sl(2)³` acting on
`ℂ² ⊗ ℂ² ⊗ ℂ²` and the odd-odd brackets with the constants `-(1 + α)`, `1`, `α`; the enveloping
algebra, the Verma module, the hyperplanes and the vector of Definition 8.6) are in
`OddSingularVector/Defs/D21.lean`, which uses no other file of `Defs/`.
The definitions for `G(3)` (`G_2` as 14 matrices of `so(7)` written with the matrices of
`Defs/OSP.lean`, the odd-odd brackets by the moment maps of the trace forms, the enveloping
algebra, the Verma module and the hyperplanes) are in `OddSingularVector/Defs/G3.lean`.

## Layout

| Path | Content |
| --- | --- |
| `Challenge/` | the statements, with `sorry` (trusted) |
| `Solution/` | the same statements, proved (one file for each file of `Challenge/`) |
| `comparator/` | one comparator configuration for each pair `Challenge/X.lean`, `Solution/X.lean` |
| `OddSingularVector/Defs/` | the trusted definitions |
| `OddSingularVector/` | the development: `Basic.lean` (the relations, weights), `Recursion.lean` (formula (7) as a recursion), `Singular.lean` (the vector is annihilated by `n⁺`), `Examples.lean` (formula (7) for short intervals), `Span.lean` (the ordered monomials span), `Weight.lean` (weights of the monomials; the vectors of weight `λ - β` are combinations of chains) |
| `OddSingularVector/Model/` | a model of the Verma module: `Fock.lean` (the super Fock space, for any parity sequence), `Super.lean` (formal super brackets), `Step.lean`, `Closure.lean`, `Induct.lean` (one row of the construction and the proof of the relations), `Stages.lean` (all rows), `Rep.lean` (the module, the map from `M(λ)`, non-vanishing), `Unique.lean` (uniqueness, homomorphisms) |
| `OddSingularVector/OSP/` | `osp`: `Basic.lean` (relations of the enveloping algebra from identities between matrices), `Prop9.lean` (annihilated by `n⁺`, weight), `Model.lean` (a module with a highest weight vector, inside the model of `gl(V)`), `Restrict.lean`, `Intertwine.lean` (restriction to the model of `gl(N|M)`), `Existence.lean` (non-vanishing), `Unique.lean` (spanning, uniqueness, homomorphisms) |
| `OddSingularVector/OSP/Chain*.lean` | the chain-sum formula: `ChainAbs.lean` (the chain sum of a triangular system of vectors, no `osp`), `ChainScalar.lean` (the Casimir scalars in closed form), `ChainModel.lean` (the Casimir candidate as a double sum over chains), `ChainFormula.lean` (the statements in the Verma module), `ChainTopAbs.lean`, `ChainTop.lean`, `ChainTopD.lean` (the top term of the chain-sum vector in the model), `ChainZero.lean` (where the vector vanishes; it spans), `ChainUnique.lean` (uniqueness for `δ_s - ε_t` and `δ_s`), `ChainDeriv.lean` (the derivative of the chain sum on `l_t = 0`); `ChainUniqueAll.lean` (uniqueness for `δ_s` when `M = 0`); `OffHyperplane.lean`: no singular vector off the hyperplane (the Casimir operator) |
| `OddSingularVector/OSPE/` | the Borel subalgebra (II) of `osp(2M|2N)` (the `ε`'s first), in parallel with `OSP/`: the Fock model of the order (II), the `ε`-degree, Casimir operators, the chain-sum formula by Cayley–Hamilton, Lemma A, the top term, the uniqueness by leading terms, `Main.lean` (the statements) |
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
