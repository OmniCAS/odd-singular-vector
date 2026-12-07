/-
Solution file for `comparator`: the statements of `Challenge/D21Mixed.lean` (for the Borel subalgebra of
`D(2,1;α)` with three odd simple roots, `α ≠ 0, -1`, the odd positive root `β = ε_1+ε_2+ε_3` and `λ = 0`,
which lies on the hyperplane, the vectors of weight `-β` of `M(0)` annihilated by `n⁺` do not form a line),
proved in `OddSingularVector/D21Mixed/`:

* `D21Mixed/Calc.lean`: with the simple root vectors `e_A, e_B, e_C` and the opposite `f_A, f_B, f_C`, and
  `c = cD α`, the vectors `w_A = (c_2 f_B f_C - c_1 f_C f_B) f_A v` and `w_C = (c_1 f_A f_B - c_0 f_B f_A) f_C v`
  are annihilated by `e_A`, `e_B`, `e_C`, hence by `n⁺`, and have weight `-β`;
* `D21Mixed/Main.lean`: they are linearly independent. The odd reflection at `e_A` gives a homomorphism
  `θ : M(0) → F`, `v ↦ e_A f₀`, into the Fock model of `D21/Model.lean` with the highest weight
  `(1, -1, -1)` for the Borel subalgebra of `Defs/D21.lean`; `θ(w_A) = 0`, and `θ(w_C) ≠ 0` because the
  lowering element it is made of acts on the models independently of the highest weight and is detected by
  `E_0` at the highest weight `(1, 0, 0)`. And `w_A ≠ 0`, by the isomorphism of `D21/BorelIso.lean` that
  exchanges the copies `0` and `2` of `sl(2)` (`α ↦ -(1+α)`, `w_A ↦ -w_C`). The two homomorphisms come from
  the universal property of `M(-β)`.
-/
import OddSingularVector.D21Mixed.Main
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- `λ = 0` lies on the hyperplane of `β = ε_1+ε_2+ε_3`. -/
theorem d21m_atypical_zero (α : ℂ) : AtypicalDm α (fun _ => (0 : ℂ)) (fun _ => true) := by
  simp [AtypicalDm]

/-- **Two linearly independent singular vectors of weight `-β` in `M(0)`.** -/
theorem d21m_two_singular (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) :
    ∃ w₁ w₂ : VermaDm α (fun _ => (0 : ℂ)),
      IsPrimitiveDm α w₁ ∧ IsPrimitiveDm α w₂ ∧
      HasWeightD α (shiftD (fun _ => (0 : ℂ)) (fun _ => true)) w₁ ∧
      HasWeightD α (shiftD (fun _ => (0 : ℂ)) (fun _ => true)) w₂ ∧
      ∀ a b : ℂ, algebraMap ℂ (UD α) a • w₁ + algebraMap ℂ (UD α) b • w₂ = 0 → a = 0 ∧ b = 0 :=
  two_singular_Dm hα0 hα1

/-- **Two linearly independent homomorphisms `M(-β) → M(0)`.** -/
theorem d21m_two_hom (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) :
    ∃ f g : VermaDm α (shiftD (fun _ => (0 : ℂ)) (fun _ => true)) →ₗ[UD α] VermaDm α (fun _ => (0 : ℂ)),
      ∀ a b : ℂ, (∀ x, algebraMap ℂ (UD α) a • f x + algebraMap ℂ (UD α) b • g x = 0) → a = 0 ∧ b = 0 :=
  two_hom_Dm hα0 hα1

end OddSingularVector
