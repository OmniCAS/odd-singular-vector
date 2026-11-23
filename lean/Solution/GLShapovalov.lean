/-
Solution file for `comparator`: the statements of `Challenge/GLShapovalov.lean` (Corollary 3 of Liu–Luo–Wang,
existence half), proved in `OddSingularVector/GLShapovalov.lean`: the Cartan elements `C_k` act on `v_λ⁺` by
the scalars `c_k(λ)`, so `θ_β v_λ⁺ = ∑_J d_J E_J v_λ⁺ = S_{-β} v_λ⁺`; with Theorem 1 it is a singular vector
of weight `λ - β` for `β`-atypical `λ`.
-/
import OddSingularVector.GLShapovalov
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Corollary 3, existence.** `θ_β v_λ⁺ = S_{-β} v_λ⁺` for every weight `λ` (for every pair of
positions; the corollary has `p < m ≤ q`). -/
theorem corollary_3_hwv {m n : ℕ} (p q : Idx m n) (lam : Idx m n → ℂ) :
    thetaGL ℂ p q • hwv lam = S lam p q • hwv lam :=
  thetaGL_smul_hwv lam p q

/-- **Corollary 3: `θ_β` is a Shapovalov element.** For a `β`-atypical weight `λ`, `θ_β v_λ⁺` is a
singular vector of `M(λ)` of weight `λ - β`. -/
theorem corollary_3_singular {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical lam p q) :
    IsSingular ℂ m n (thetaGL ℂ p q • hwv lam) ∧
      HasWeight ℂ (shift lam p q) (thetaGL ℂ p q • hwv lam) :=
  thetaGL_singular p q hp hq lam hlam

end OddSingularVector
