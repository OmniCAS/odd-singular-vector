/-
Solution file for `comparator`: the statements of `Challenge/Singular.lean`, proved by the
development in `OddSingularVector/`.
-/
import OddSingularVector.Singular
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Theorem 1 of the paper, the vector is annihilated by `n⁺`.**
Let `β = δ_s - ε_t` be the odd positive root given by the positions `p < m ≤ q`, and let `λ` be
`β`-atypical. Then `E_{i,j} S_{-β} v_λ⁺ = 0` for all `i < j`. -/
theorem primitive_S_smul_hwv {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical lam p q) :
    IsPrimitive ℂ m n (S lam p q • hwv lam) :=
  isPrimitive_S_smul hp hq hlam (isPrimitive_hwv lam) (hasWeight_hwv lam)

/-- **Theorem 1 of the paper, the weight.** The vector `S_{-β} v_λ⁺` has weight `λ - β`.
(This holds for every weight `λ`.) -/
theorem hasWeight_S_smul_hwv {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) :
    HasWeight ℂ (shift lam p q) (S lam p q • hwv lam) :=
  hasWeight_S_smul hp hq (hasWeight_hwv lam)

end OddSingularVector
