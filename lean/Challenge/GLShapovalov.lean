/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, the existence half of Corollary 3 of
  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683:
the element `θ_β = ∑_J E_J ∏_{k ∉ J} C_k` of `U(𝔟⁻)` (`thetaGL`, `Defs/GLShapovalov.lean`) satisfies
`θ_β v_λ⁺ = S_{-β} v_λ⁺` for every weight `λ`, hence it is a Shapovalov element: for every `β`-atypical
`λ`, `θ_β v_λ⁺` is a singular vector of weight `λ - β`.

The uniqueness claim of the corollary ("the unique element of `U(𝔟⁻)_{-β}` with this property") is not
stated: as printed it is false (the property only determines `θ_β` modulo the elements of `U(𝔟⁻)_{-β}`
that kill `v_λ⁺` for every `β`-atypical `λ`; erratum 2 of this project).

Everything the statements depend on is in `OddSingularVector/Defs/GLShapovalov.lean`,
`OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.GLShapovalov
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Corollary 3, existence.** `θ_β v_λ⁺ = S_{-β} v_λ⁺` for every weight `λ` (for every pair of
positions; the corollary has `p < m ≤ q`). -/
theorem corollary_3_hwv {m n : ℕ} (p q : Idx m n) (lam : Idx m n → ℂ) :
    thetaGL ℂ p q • hwv lam = S lam p q • hwv lam := by
  sorry

/-- **Corollary 3: `θ_β` is a Shapovalov element.** For a `β`-atypical weight `λ`, `θ_β v_λ⁺` is a
singular vector of `M(λ)` of weight `λ - β`. -/
theorem corollary_3_singular {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical lam p q) :
    IsSingular ℂ m n (thetaGL ℂ p q • hwv lam) ∧
      HasWeight ℂ (shift lam p q) (thetaGL ℂ p q • hwv lam) := by
  sorry

end OddSingularVector
