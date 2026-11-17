/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states Example 2 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

with `sorry` as proof. `Solution/Examples.lean` must prove the very same statements. Everything
they depend on is in `OddSingularVector/Defs/GL.lean` and Mathlib.

Example 2 writes out the element `S_{-β}` of formula (7) for `β = δ_2 - ε_1`, `δ_3 - ε_1` and
`δ_2 - ε_2`. The statements below say that the definition `S` of `OddSingularVector/Defs/GL.lean`
gives exactly these expressions; they are identities in `U(gl(m|n))`, for every weight `λ` and
every `gl(m|n)` in which the root exists. Here `λ = (a_m, …, a_1 | b_1, …, b_n)` with
`a_i = lam (m - i)` and `b_j = lam (m + j - 1)`.
-/
import OddSingularVector.Defs.GL
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Example 2 (1).** `β = δ_2 - ε_1`:
`S_{-β} = E_{1,1̄} E_{1̄,2̄} + (a_2 - a_1) E_{1,2̄}`.
In positions: `p = m - 2` is `2̄`, `r = m - 1` is `1̄`, `q = m` is `1`. -/
theorem example_2_1 {m n : ℕ} (p r q : Idx m n) (hr : (r : ℕ) = p + 1) (hq : (q : ℕ) = p + 2)
    (hm : (q : ℕ) = m) (lam : Idx m n → ℂ) :
    S lam p q = E ℂ q r * E ℂ r p + (lam p - lam r) • E ℂ q p := by
  sorry

/-- **Example 2 (2).** `β = δ_3 - ε_1`:
`S_{-β} = E_{1,1̄} E_{1̄,2̄} E_{2̄,3̄} + (a_3 - a_2) E_{1,1̄} E_{1̄,3̄}
  + (a_3 - a_1 + 1) E_{1,2̄} E_{2̄,3̄} + (a_3 - a_1 + 1)(a_3 - a_2) E_{1,3̄}`.
In positions: `p = m - 3` is `3̄`, `r₁ = m - 2` is `2̄`, `r₂ = m - 1` is `1̄`, `q = m` is `1`. -/
theorem example_2_2 {m n : ℕ} (p r₁ r₂ q : Idx m n) (h1 : (r₁ : ℕ) = p + 1)
    (h2 : (r₂ : ℕ) = p + 2) (hq : (q : ℕ) = p + 3) (hm : (q : ℕ) = m) (lam : Idx m n → ℂ) :
    S lam p q = E ℂ q r₂ * E ℂ r₂ r₁ * E ℂ r₁ p + (lam p - lam r₁) • (E ℂ q r₂ * E ℂ r₂ p)
      + (lam p - lam r₂ + 1) • (E ℂ q r₁ * E ℂ r₁ p)
      + ((lam p - lam r₂ + 1) * (lam p - lam r₁)) • E ℂ q p := by
  sorry

/-- **Example 2 (3).** `β = δ_2 - ε_2`:
`S_{-β} = E_{2,1} E_{1,1̄} E_{1̄,2̄} + (a_2 - a_1) E_{2,1} E_{1,2̄}
  + (b_2 - b_1 - 1) E_{2,1̄} E_{1̄,2̄} + (a_2 - a_1)(b_2 - b_1 - 1) E_{2,2̄}`.
In positions: `p = m - 2` is `2̄`, `r₁ = m - 1` is `1̄`, `r₂ = m` is `1`, `q = m + 1` is `2`. -/
theorem example_2_3 {m n : ℕ} (p r₁ r₂ q : Idx m n) (h1 : (r₁ : ℕ) = p + 1)
    (h2 : (r₂ : ℕ) = p + 2) (hq : (q : ℕ) = p + 3) (hm : (r₂ : ℕ) = m) (lam : Idx m n → ℂ) :
    S lam p q = E ℂ q r₂ * E ℂ r₂ r₁ * E ℂ r₁ p + (lam p - lam r₁) • (E ℂ q r₂ * E ℂ r₂ p)
      + (lam q - lam r₂ - 1) • (E ℂ q r₁ * E ℂ r₁ p)
      + ((lam p - lam r₁) * (lam q - lam r₂ - 1)) • E ℂ q p := by
  sorry

end OddSingularVector
