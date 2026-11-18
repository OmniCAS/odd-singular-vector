/-
Solution file for `comparator`: the statements of `Challenge/OspExistence.lean`, proved by the
development in `OddSingularVector/`.
-/
import OddSingularVector.OSP.Existence
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- The Verma module of `osp` is not zero. -/
theorem hwvO_ne_zero {N M : ℕ} (odd : Bool) (lam : Idx N M → ℂ) : hwvO odd lam ≠ 0 :=
  hwvO_ne_zero' odd lam

/-- **Proposition 9, existence.** For `β = δ_s - ε_t` and a `β`-atypical weight `λ`, the vector
`S_{-β} v_λ⁺` is a singular vector of `M(λ)` of weight `λ - β`. -/
theorem prop_9_singular {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : Atypical lam p q) :
    IsSingularO ℂ odd N M (SO odd lam p q • hwvO odd lam) ∧
      HasWeightO ℂ odd (shift lam p q) (SO odd lam p q • hwvO odd lam) :=
  ⟨⟨SO_smul_hwvO_ne_zero' odd lam (lt_of_lt_of_le hp hq),
      isPrimitiveO_SO_smul odd hp hq hlam (isPrimitiveO_hwvO odd lam) (hasWeightO_hwvO odd lam)⟩,
    hasWeightO_SO_smul odd hp hq (hasWeightO_hwvO odd lam)⟩

end OddSingularVector
