/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, that an explicit chain-sum formula gives singular vectors of the
Verma modules of the ortho-symplectic Lie superalgebras `osp(2M|2N)` (`odd = false`) and
`osp(2M+1|2N)` (`odd = true`), for every odd positive root `β` of the Borel subalgebra of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

Section 2.4: `β = δ_s + ε_t` (the roots of Conjecture 8), `β = δ_s - ε_t` (the roots of
Proposition 9) and, for `osp(2M+1|2N)`, the non-isotropic root `β = δ_s`. The formula is not in the
paper. The element `chainO odd lam i₀ p` of the enveloping algebra is defined in
`OddSingularVector/Defs/OSPChain.lean`: a sum over pairs of chains of products of root vectors, with
coefficients that are products of linear forms in `λ`. The vector `i₀` selects the root:
`some (true, q)` for `δ_s + ε_t`, `some (false, q)` for `δ_s - ε_t`, `none` for `δ_s`
(`s = N - p`, `t = q - N + 1`).

For each of the three kinds of roots:

* `chain_*_weight`: the vector `chainO • v_λ⁺` has weight `λ - β`, for every weight `λ`;
* `chain_*_primitive`: if `2 (λ + ρ, β) = (β, β)`, it is annihilated by `n⁺`;
* `chain_*_singular`: if moreover none of the linear forms of the formula vanishes at `λ`, it is a
  singular vector (it is not zero).

The last condition holds on a non-empty Zariski open subset of the hyperplane. The exact set where
the vector vanishes is not stated here.

`Solution/OspChain.lean` must prove the very same statements. Everything they depend on is in
`OddSingularVector/Defs/OSPChain.lean`, `OddSingularVector/Defs/OSP.lean`,
`OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.OSPChain
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-! ### The roots `δ_s + ε_t` -/

/-- **The chain sum for `β = δ_s + ε_t` has weight `λ - β`** (positions `p < N ≤ q`, `s = N - p`,
`t = q - N + 1`; every weight `λ`). -/
theorem chain_plus_weight {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    HasWeightO ℂ odd (shiftPlus lam p q)
      (chainO odd lam (some (true, q)) p • hwvO odd lam) := by
  sorry

/-- **The chain sum for `β = δ_s + ε_t` is annihilated by `n⁺`** when `λ` is `β`-atypical. -/
theorem chain_plus_primitive {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus odd lam p q) :
    IsPrimitiveO ℂ odd N M (chainO odd lam (some (true, q)) p • hwvO odd lam) := by
  sorry

/-- **The chain sum for `β = δ_s + ε_t` is a singular vector** when `λ` is `β`-atypical and none
of the linear forms `A(x)`, `B(k)` of the formula vanishes at `λ`. -/
theorem chain_plus_singular {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus odd lam p q)
    (hA : ∀ n ∈ rowsO odd N M (posO (some (true, q) : IdxO N M)),
      ellO odd lam (some (true, q)) - ellO odd lam (atO n) ≠ 0)
    (hB : ∀ k ∈ colsO p, lam p - lam k + (((k : ℕ) : ℂ) - ((p : ℕ) : ℂ)) ≠ 0) :
    IsSingularO ℂ odd N M (chainO odd lam (some (true, q)) p • hwvO odd lam) := by
  sorry

/-! ### The roots `δ_s - ε_t` -/

/-- **The chain sum for `β = δ_s - ε_t` has weight `λ - β`** (every weight `λ`). -/
theorem chain_minus_weight {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    HasWeightO ℂ odd (shift lam p q)
      (chainO odd lam (some (false, q)) p • hwvO odd lam) := by
  sorry

/-- **The chain sum for `β = δ_s - ε_t` is annihilated by `n⁺`** when `λ` is `β`-atypical. -/
theorem chain_minus_primitive {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : Atypical lam p q) :
    IsPrimitiveO ℂ odd N M (chainO odd lam (some (false, q)) p • hwvO odd lam) := by
  sorry

/-- **The chain sum for `β = δ_s - ε_t` is a singular vector** when `λ` is `β`-atypical and none
of the linear forms of the formula vanishes at `λ`. -/
theorem chain_minus_singular {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : Atypical lam p q)
    (hA : ∀ n ∈ rowsO odd N M (posO (some (false, q) : IdxO N M)),
      ellO odd lam (some (false, q)) - ellO odd lam (atO n) ≠ 0)
    (hB : ∀ k ∈ colsO p, lam p - lam k + (((k : ℕ) : ℂ) - ((p : ℕ) : ℂ)) ≠ 0) :
    IsSingularO ℂ odd N M (chainO odd lam (some (false, q)) p • hwvO odd lam) := by
  sorry

/-! ### The non-isotropic roots `δ_s` of `osp(2M+1|2N)` -/

/-- **The chain sum for `β = δ_s` has weight `λ - β`** (position `p < N`, `s = N - p`; every
weight `λ`). -/
theorem chain_zero_weight {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N) (lam : Idx N M → ℂ) :
    HasWeightO ℂ true (shiftZero lam p) (chainO true lam none p • hwvO true lam) := by
  sorry

/-- **The chain sum for `β = δ_s` is annihilated by `n⁺`** when `2 (λ + ρ, β) = (β, β)`. -/
theorem chain_zero_primitive {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N) (lam : Idx N M → ℂ)
    (hlam : AtypicalZero lam p) :
    IsPrimitiveO ℂ true N M (chainO true lam none p • hwvO true lam) := by
  sorry

/-- **The chain sum for `β = δ_s` is a singular vector** when `2 (λ + ρ, β) = (β, β)` and none of
the linear forms of the formula vanishes at `λ`. -/
theorem chain_zero_singular {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N) (lam : Idx N M → ℂ)
    (hlam : AtypicalZero lam p)
    (hA : ∀ n ∈ rowsO true N M (posO (none : IdxO N M)),
      ellO true lam (none : IdxO N M) - ellO true lam (atO n) ≠ 0)
    (hB : ∀ k ∈ colsO p, lam p - lam k + (((k : ℕ) : ℂ) - ((p : ℕ) : ℂ)) ≠ 0) :
    IsSingularO ℂ true N M (chainO true lam none p • hwvO true lam) := by
  sorry

end OddSingularVector
