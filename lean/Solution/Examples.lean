/-
Solution file for `comparator`: the statements of `Challenge/Examples.lean`, proved by the
development in `OddSingularVector/`.
-/
import OddSingularVector.Examples
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Example 2 (1).** `β = δ_2 - ε_1`:
`S_{-β} = E_{1,1̄} E_{1̄,2̄} + (a_2 - a_1) E_{1,2̄}`.
In positions: `p = m - 2` is `2̄`, `r = m - 1` is `1̄`, `q = m` is `1`. -/
theorem example_2_1 {m n : ℕ} (p r q : Idx m n) (hr : (r : ℕ) = p + 1) (hq : (q : ℕ) = p + 2)
    (hm : (q : ℕ) = m) (lam : Idx m n → ℂ) :
    S lam p q = E ℂ q r * E ℂ r p + (lam p - lam r) • E ℂ q p := by
  rw [S_two lam hr hq, cCoeff_even_one lam hr (by omega)]

/-- **Example 2 (2).** `β = δ_3 - ε_1`:
`S_{-β} = E_{1,1̄} E_{1̄,2̄} E_{2̄,3̄} + (a_3 - a_2) E_{1,1̄} E_{1̄,3̄}
  + (a_3 - a_1 + 1) E_{1,2̄} E_{2̄,3̄} + (a_3 - a_1 + 1)(a_3 - a_2) E_{1,3̄}`.
In positions: `p = m - 3` is `3̄`, `r₁ = m - 2` is `2̄`, `r₂ = m - 1` is `1̄`, `q = m` is `1`. -/
theorem example_2_2 {m n : ℕ} (p r₁ r₂ q : Idx m n) (h1 : (r₁ : ℕ) = p + 1)
    (h2 : (r₂ : ℕ) = p + 2) (hq : (q : ℕ) = p + 3) (hm : (q : ℕ) = m) (lam : Idx m n → ℂ) :
    S lam p q = E ℂ q r₂ * E ℂ r₂ r₁ * E ℂ r₁ p + (lam p - lam r₁) • (E ℂ q r₂ * E ℂ r₂ p)
      + (lam p - lam r₂ + 1) • (E ℂ q r₁ * E ℂ r₁ p)
      + ((lam p - lam r₂ + 1) * (lam p - lam r₁)) • E ℂ q p := by
  rw [S_three lam h1 h2 hq, cCoeff_even_one lam h1 (by omega), cCoeff_even_two lam h2 (by omega)]

/-- **Example 2 (3).** `β = δ_2 - ε_2`:
`S_{-β} = E_{2,1} E_{1,1̄} E_{1̄,2̄} + (a_2 - a_1) E_{2,1} E_{1,2̄}
  + (b_2 - b_1 - 1) E_{2,1̄} E_{1̄,2̄} + (a_2 - a_1)(b_2 - b_1 - 1) E_{2,2̄}`.
In positions: `p = m - 2` is `2̄`, `r₁ = m - 1` is `1̄`, `r₂ = m` is `1`, `q = m + 1` is `2`. -/
theorem example_2_3 {m n : ℕ} (p r₁ r₂ q : Idx m n) (h1 : (r₁ : ℕ) = p + 1)
    (h2 : (r₂ : ℕ) = p + 2) (hq : (q : ℕ) = p + 3) (hm : (r₂ : ℕ) = m) (lam : Idx m n → ℂ) :
    S lam p q = E ℂ q r₂ * E ℂ r₂ r₁ * E ℂ r₁ p + (lam p - lam r₁) • (E ℂ q r₂ * E ℂ r₂ p)
      + (lam q - lam r₂ - 1) • (E ℂ q r₁ * E ℂ r₁ p)
      + ((lam p - lam r₁) * (lam q - lam r₂ - 1)) • E ℂ q p := by
  rw [S_three lam h1 h2 hq, cCoeff_even_one lam h1 (by omega),
    cCoeff_odd_last lam (by omega) (by omega), mul_comm (lam q - lam r₂ - 1)]

end OddSingularVector
