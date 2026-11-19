/-
Solution file for `comparator`: the statements of `Challenge/OspChainDeriv.lean`, proved by the
development in `OddSingularVector/` (`OSP/ChainDeriv.lean`).
-/
import OddSingularVector.OSP.ChainDeriv
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **`dchainO` is the derivative of the chain-sum element along `β = δ_s + ε_t`**: the chain-sum
element at `λ + τ β` is the chain-sum element at `λ`, plus `τ` times `dchainO`, plus a polynomial
in `τ` divisible by `τ²` with coefficients in the enveloping algebra. -/
theorem dchain_plus_derivative {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    ∃ (n : ℕ) (c : ℕ → UO ℂ odd N M), ∀ τ : ℂ,
      chainO odd (linePlus lam p q τ) (some (true, q)) p
        = chainO odd lam (some (true, q)) p + τ • dchainO odd lam p q
          + ∑ k ∈ Finset.range n, τ ^ (k + 2) • c k :=
  dchainO_derivative odd lam hp hq

/-- **For `osp(2M|2N)` the vector of `dchainO` is never zero.** -/
theorem dchain_plus_ne_zero {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    dchainO false lam p q • hwvO false lam ≠ 0 :=
  dchainO_ne_zero lam hp hq

/-- **On `l_t = 0` the vector of `dchainO` has weight `λ - β`** (`osp(2M|2N)`, `β = δ_s + ε_t`,
`λ` a `β`-atypical weight with `λ_q + (N + M - 1 - q) = 0`). -/
theorem dchain_plus_weight {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus false lam p q)
    (h0 : lam q + ((N : ℂ) + (M : ℂ) - 1 - ((q : ℕ) : ℂ)) = 0) :
    HasWeightO ℂ false (shiftPlus lam p q) (dchainO false lam p q • hwvO false lam) :=
  (dchainO_spec lam hp hq hlam h0).1

/-- **On `l_t = 0` the vector of `dchainO` is annihilated by `n⁺`.** -/
theorem dchain_plus_primitive {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus false lam p q)
    (h0 : lam q + ((N : ℂ) + (M : ℂ) - 1 - ((q : ℕ) : ℂ)) = 0) :
    IsPrimitiveO ℂ false N M (dchainO false lam p q • hwvO false lam) :=
  (dchainO_spec lam hp hq hlam h0).2

/-- **On `l_t = 0` the vector of `dchainO` is a singular vector.** -/
theorem dchain_plus_singular {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus false lam p q)
    (h0 : lam q + ((N : ℂ) + (M : ℂ) - 1 - ((q : ℕ) : ℂ)) = 0) :
    IsSingularO ℂ false N M (dchainO false lam p q • hwvO false lam) :=
  ⟨dchainO_ne_zero lam hp hq, (dchainO_spec lam hp hq hlam h0).2⟩

/-- **On `l_t = 0` the vector of `dchainO` spans**: every vector of weight `λ - β` annihilated by
`n⁺` is a scalar multiple of it. -/
theorem dchain_plus_unique {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus false lam p q)
    (h0 : lam q + ((N : ℂ) + (M : ℂ) - 1 - ((q : ℕ) : ℂ)) = 0)
    (w : VermaO false lam) (hw : IsPrimitiveO ℂ false N M w)
    (hwt : HasWeightO ℂ false (shiftPlus lam p q) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ false N M) c
      • (dchainO false lam p q • hwvO false lam) := by
  obtain ⟨c, hc⟩ := dchainO_unique lam hp hq hlam h0 w hw hwt
  exact ⟨c, by rw [algebraMap_smul]; exact hc⟩

end OddSingularVector
