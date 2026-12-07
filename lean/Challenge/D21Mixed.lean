/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, that for the Borel subalgebra of `D(2,1;α)` with three odd simple roots
(`α ≠ 0, -1`) the dichotomy of the paper fails at one weight: for the odd positive root
`β = ε_1+ε_2+ε_3` (the sum of the three simple roots; `V` of the signs `true, true, true`) and `λ = 0`,
which lies on the hyperplane `2 (λ + ρ, β) = (β, β)`, the vectors of weight `λ - β` in the Verma module
`M(0)` annihilated by `n⁺` do not form a line: there are two linearly independent ones, and two linearly
independent homomorphisms `M(-β) → M(0)`.

Everything the statements depend on is in `OddSingularVector/Defs/D21Mixed.lean`,
`OddSingularVector/Defs/D21.lean` and Mathlib.
-/
import OddSingularVector.Defs.D21Mixed
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- `λ = 0` lies on the hyperplane of `β = ε_1+ε_2+ε_3`. -/
theorem d21m_atypical_zero (α : ℂ) : AtypicalDm α (fun _ => (0 : ℂ)) (fun _ => true) := by
  sorry

/-- **Two linearly independent singular vectors of weight `-β` in `M(0)`.** -/
theorem d21m_two_singular (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) :
    ∃ w₁ w₂ : VermaDm α (fun _ => (0 : ℂ)),
      IsPrimitiveDm α w₁ ∧ IsPrimitiveDm α w₂ ∧
      HasWeightD α (shiftD (fun _ => (0 : ℂ)) (fun _ => true)) w₁ ∧
      HasWeightD α (shiftD (fun _ => (0 : ℂ)) (fun _ => true)) w₂ ∧
      ∀ a b : ℂ, algebraMap ℂ (UD α) a • w₁ + algebraMap ℂ (UD α) b • w₂ = 0 → a = 0 ∧ b = 0 := by
  sorry

/-- **Two linearly independent homomorphisms `M(-β) → M(0)`.** -/
theorem d21m_two_hom (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) :
    ∃ f g : VermaDm α (shiftD (fun _ => (0 : ℂ)) (fun _ => true)) →ₗ[UD α] VermaDm α (fun _ => (0 : ℂ)),
      ∀ a b : ℂ, (∀ x, algebraMap ℂ (UD α) a • f x + algebraMap ℂ (UD α) b • g x = 0) → a = 0 ∧ b = 0 := by
  sorry

end OddSingularVector
