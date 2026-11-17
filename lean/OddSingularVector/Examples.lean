/-
The element `S_{-β}` for short intervals: Example 2 of the paper.

`S lam p q` is a sum over the subsets of the positions strictly between `p` and `q`. With one
position in between it has two terms (`S_two`), with two positions four terms (`S_three`). These
are the three formulas of Example 2, once the scalars `cCoeff` are evaluated (`cCoeff_even_one`,
`cCoeff_even_two`, `cCoeff_odd_last`).
-/
import OddSingularVector.Recursion

namespace OddSingularVector

universe u

variable {K : Type u} [Field K] {m n : ℕ}

/-- One position between `p` and `q`. -/
theorem S_two (lam : Idx m n → K) {p r q : Idx m n} (hr : (r : ℕ) = p + 1)
    (hq : (q : ℕ) = p + 2) :
    S lam p q = E K q r * E K r p + cCoeff lam p q r • E K q p := by
  have e : posOr p ((p : ℕ) + 0 + 1) = r := posOr_eq r (by omega)
  rw [S_eq_HH, sort_Ioo p 1 q (by omega)]
  simp only [desc, HH_cons, HH_nil, e]
  rw [add_comm]

/-- Two positions between `p` and `q`. -/
theorem S_three (lam : Idx m n → K) {p r₁ r₂ q : Idx m n} (h1 : (r₁ : ℕ) = p + 1)
    (h2 : (r₂ : ℕ) = p + 2) (hq : (q : ℕ) = p + 3) :
    S lam p q = E K q r₂ * E K r₂ r₁ * E K r₁ p + cCoeff lam p q r₁ • (E K q r₂ * E K r₂ p)
      + cCoeff lam p q r₂ • (E K q r₁ * E K r₁ p)
      + (cCoeff lam p q r₂ * cCoeff lam p q r₁) • E K q p := by
  have e1 : posOr p ((p : ℕ) + 0 + 1) = r₁ := posOr_eq r₁ (by omega)
  have e2 : posOr p ((p : ℕ) + 1 + 1) = r₂ := posOr_eq r₂ (by omega)
  rw [S_eq_HH, sort_Ioo p 2 q (by omega)]
  simp only [desc, HH_cons, HH_nil, e1, e2, smul_add, mul_add, smul_smul, mul_smul_comm,
    mul_assoc]
  abel

/-- The scalar (3) at the position next to `p`. -/
theorem cCoeff_even_one (lam : Idx m n → K) {p q r : Idx m n} (hr : (r : ℕ) = p + 1)
    (hm : (r : ℕ) < m) : cCoeff lam p q r = lam p - lam r := by
  unfold cCoeff
  rw [ite_pos' hm, hr]
  push_cast
  ring

/-- The scalar (3) at the second position after `p`. -/
theorem cCoeff_even_two (lam : Idx m n → K) {p q r : Idx m n} (hr : (r : ℕ) = p + 2)
    (hm : (r : ℕ) < m) : cCoeff lam p q r = lam p - lam r + 1 := by
  unfold cCoeff
  rw [ite_pos' hm, hr]
  push_cast
  ring

/-- The scalar (4) at the position next to `q`. -/
theorem cCoeff_odd_last (lam : Idx m n → K) {p q r : Idx m n} (hr : (q : ℕ) = r + 1)
    (hm : m ≤ (r : ℕ)) : cCoeff lam p q r = lam q - lam r - 1 := by
  unfold cCoeff
  rw [ite_neg' (by omega), hr]
  push_cast
  ring

end OddSingularVector
