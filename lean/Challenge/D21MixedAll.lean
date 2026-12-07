/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, the complete answer for the Borel subalgebra of `D(2,1;α)` with three odd
simple roots (`α ≠ 0, -1`) and the odd positive root `β = ε_1+ε_2+ε_3` (the sum of the three simple roots;
`V` of the signs `true, true, true`). For this Borel subalgebra `ρ = 0`, the hyperplane
`2 (λ + ρ, β) = (β, β)` is `AtypicalDm α lam (fun _ => true)`, and the weight `β` itself is
`fun _ => 1` (`β(H i) = 1`). The vectors of weight `λ - β` in the Verma module `M(λ)` annihilated by `n⁺`

* are zero if `λ` is not on the hyperplane (`d21m_off`),
* form a line if `λ` is on the hyperplane and `λ ≠ 0`, `λ ≠ β` (`d21m_line`),
* form a plane if `λ = 0` or `λ = β` (`d21m_plane`; both weights lie on the hyperplane,
  `d21m_atypical_beta` and `d21m_atypical_zero` of `Challenge/D21Mixed.lean`),

and the same for `Hom_g(M(λ - β), M(λ))` (`d21m_hom_off`, `d21m_hom_line`, `d21m_hom_plane`).

Everything the statements depend on is in `OddSingularVector/Defs/D21Mixed.lean`,
`OddSingularVector/Defs/D21.lean` and Mathlib.
-/
import OddSingularVector.Defs.D21Mixed
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- `λ = β` lies on the hyperplane of `β = ε_1+ε_2+ε_3`. -/
theorem d21m_atypical_beta (α : ℂ) : AtypicalDm α (fun _ => (1 : ℂ)) (fun _ => true) := by
  sorry

/-- Off the hyperplane there is no non-zero vector of weight `λ - β` annihilated by `n⁺`. -/
theorem d21m_off (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (lam : Fin 3 → ℂ)
    (hlam : ¬ AtypicalDm α lam (fun _ => true)) (w : VermaDm α lam)
    (hw : IsPrimitiveDm α w) (hwt : HasWeightD α (shiftD lam (fun _ => true)) w) : w = 0 := by
  sorry

/-- Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0`. -/
theorem d21m_hom_off (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (lam : Fin 3 → ℂ)
    (hlam : ¬ AtypicalDm α lam (fun _ => true))
    (f : VermaDm α (shiftD lam (fun _ => true)) →ₗ[UD α] VermaDm α lam) : f = 0 := by
  sorry

/-- **On the hyperplane, for `λ ≠ 0` and `λ ≠ β`, the vectors of weight `λ - β` annihilated by `n⁺` form a
line.** -/
theorem d21m_line (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (lam : Fin 3 → ℂ)
    (hlam : AtypicalDm α lam (fun _ => true)) (h0 : lam ≠ fun _ => 0) (h1 : lam ≠ fun _ => 1) :
    ∃ w₀ : VermaDm α lam, w₀ ≠ 0 ∧ IsPrimitiveDm α w₀ ∧
      HasWeightD α (shiftD lam (fun _ => true)) w₀ ∧
      ∀ w : VermaDm α lam, IsPrimitiveDm α w → HasWeightD α (shiftD lam (fun _ => true)) w →
        ∃ c : ℂ, w = algebraMap ℂ (UD α) c • w₀ := by
  sorry

/-- **On the hyperplane, for `λ ≠ 0` and `λ ≠ β`: `Hom_g(M(λ - β), M(λ)) = ℂ`.** -/
theorem d21m_hom_line (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (lam : Fin 3 → ℂ)
    (hlam : AtypicalDm α lam (fun _ => true)) (h0 : lam ≠ fun _ => 0) (h1 : lam ≠ fun _ => 1) :
    ∃ f : VermaDm α (shiftD lam (fun _ => true)) →ₗ[UD α] VermaDm α lam, f ≠ 0 ∧
      ∀ g : VermaDm α (shiftD lam (fun _ => true)) →ₗ[UD α] VermaDm α lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UD α) c • f x := by
  sorry

/-- **For `λ = 0` and for `λ = β` the vectors of weight `λ - β` annihilated by `n⁺` form a plane:** two
linearly independent ones, and every other one is a combination of them. -/
theorem d21m_plane (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (lam : Fin 3 → ℂ)
    (hlam : lam = (fun _ => 0) ∨ lam = (fun _ => 1)) :
    ∃ w₁ w₂ : VermaDm α lam,
      IsPrimitiveDm α w₁ ∧ IsPrimitiveDm α w₂ ∧
      HasWeightD α (shiftD lam (fun _ => true)) w₁ ∧
      HasWeightD α (shiftD lam (fun _ => true)) w₂ ∧
      (∀ a b : ℂ, algebraMap ℂ (UD α) a • w₁ + algebraMap ℂ (UD α) b • w₂ = 0 → a = 0 ∧ b = 0) ∧
      ∀ w : VermaDm α lam, IsPrimitiveDm α w → HasWeightD α (shiftD lam (fun _ => true)) w →
        ∃ a b : ℂ, w = algebraMap ℂ (UD α) a • w₁ + algebraMap ℂ (UD α) b • w₂ := by
  sorry

/-- **For `λ = 0` and for `λ = β`: `Hom_g(M(λ - β), M(λ))` has dimension two.** -/
theorem d21m_hom_plane (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (lam : Fin 3 → ℂ)
    (hlam : lam = (fun _ => 0) ∨ lam = (fun _ => 1)) :
    ∃ f g : VermaDm α (shiftD lam (fun _ => true)) →ₗ[UD α] VermaDm α lam,
      (∀ a b : ℂ, (∀ x, algebraMap ℂ (UD α) a • f x + algebraMap ℂ (UD α) b • g x = 0) →
        a = 0 ∧ b = 0) ∧
      ∀ h : VermaDm α (shiftD lam (fun _ => true)) →ₗ[UD α] VermaDm α lam,
        ∃ a b : ℂ, ∀ x, h x = algebraMap ℂ (UD α) a • f x + algebraMap ℂ (UD α) b • g x := by
  sorry

end OddSingularVector
