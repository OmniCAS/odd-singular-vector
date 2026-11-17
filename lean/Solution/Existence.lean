/-
Solution file for `comparator`: the statements of `Challenge/Existence.lean`, proved by the
development in `OddSingularVector/`.
-/
import OddSingularVector.Model.Rep
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- The Verma module is not zero: its highest weight vector is not zero. (Without this the other
statements could hold for trivial reasons.) -/
theorem hwv_ne_zero {m n : ℕ} (lam : Idx m n → ℂ) : hwv lam ≠ 0 :=
  hwv_ne_zero' lam

/-- **Theorem 1, existence.** For a `β`-atypical weight `λ`, the vector `S_{-β} v_λ⁺` is a singular
vector of `M(λ)` (non-zero and annihilated by `n⁺`) of weight `λ - β`. -/
theorem theorem_1_singular {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical lam p q) :
    IsSingular ℂ m n (S lam p q • hwv lam) ∧ HasWeight ℂ (shift lam p q) (S lam p q • hwv lam) :=
  ⟨⟨S_smul_hwv_ne_zero' lam (lt_of_lt_of_le hp hq),
      isPrimitive_S_smul hp hq hlam (isPrimitive_hwv lam) (hasWeight_hwv lam)⟩,
    hasWeight_S_smul hp hq (hasWeight_hwv lam)⟩

end OddSingularVector
