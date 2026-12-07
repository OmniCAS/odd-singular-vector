/-
Solution file for `comparator`: the statements of `Challenge/D21MixedAll.lean` (for the Borel subalgebra of
`D(2,1;α)` with three odd simple roots, `α ≠ 0, -1`, and the odd positive root `β = ε_1+ε_2+ε_3`: the
vectors of weight `λ - β` of `M(λ)` annihilated by `n⁺` are `0` off the hyperplane, a line on it for
`λ ≠ 0, β`, a plane for `λ = 0` and `λ = β`; the same for `Hom_g(M(λ - β), M(λ))`), proved in
`OddSingularVector/D21Mixed/`:

* `D21Mixed/Reflect.lean`: with `h_k(λ) = λ(H_k)` evaluated at the simple root `k`, if `h_k(λ) ≠ 0` and
  `h_k(λ - β) ≠ 0`, the odd reflection at `k` (`v ↦ f_k v` and back, composing to `h_k(λ)`) identifies the
  vectors with those for the Borel subalgebra in which `β` is simple (`D21/BorelMain.lean`): `0` off the
  hyperplane, a line on it.
* `D21Mixed/Span.lean`: every vector of weight `λ - β` is `∑_j x_j P_j v`, with `P_j` the six products
  `f_a f_b f_c` of the opposite simple root vectors.
* `D21Mixed/Eqns.lean`, `D21Mixed/Plane.lean`: `e_A, e_B, e_C` give six linear equations on `x` with
  coefficients in `h_k(λ)` and `c = cD α`. When no `k` works, `h_k(λ) ∈ {0, -2 c_k}` for every `k`; off the
  hyperplane `x` is then a multiple of the relation among the `P_j v`, so the vector is `0`; on the
  hyperplane `λ = 0` or `λ = β`, and the solutions are spanned by two vectors, `w_A, w_C`
  (`D21Mixed/Calc.lean`, independent by `D21Mixed/Main.lean`) and `w'_1, w'_2`.
* `D21Mixed/Pair.lean`: for `λ` generic, `f_i f_j v` and `f_j f_i v` are linearly independent (the Fock
  model of `D21/Model.lean` and the isomorphisms of `D21/BorelIso.lean`).
* `D21Mixed/Beta.lean`: `w'_1, w'_2` are linearly independent: the odd reflection at `e_A` maps `M(β)` to
  the Fock model with the highest weight `(2, 0, 0)`, and their images are detected at `(2, -1, -1)`.
* `D21Mixed/All.lean`: the classification, and the homomorphisms, which are determined by the image of the
  highest weight vector (annihilated by `n⁺`, of weight `λ - β`) and come from the universal property of
  `M(λ - β)`.
-/
import OddSingularVector.D21Mixed.All
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- `λ = β` lies on the hyperplane of `β = ε_1+ε_2+ε_3`. -/
theorem d21m_atypical_beta (α : ℂ) : AtypicalDm α (fun _ => (1 : ℂ)) (fun _ => true) :=
  atypB_Dm α

/-- Off the hyperplane there is no non-zero vector of weight `λ - β` annihilated by `n⁺`. -/
theorem d21m_off (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (lam : Fin 3 → ℂ)
    (hlam : ¬ AtypicalDm α lam (fun _ => true)) (w : VermaDm α lam)
    (hw : IsPrimitiveDm α w) (hwt : HasWeightD α (shiftD lam (fun _ => true)) w) : w = 0 :=
  off_all_Dm hα0 hα1 lam hlam w hw hwt

/-- Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0`. -/
theorem d21m_hom_off (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (lam : Fin 3 → ℂ)
    (hlam : ¬ AtypicalDm α lam (fun _ => true))
    (f : VermaDm α (shiftD lam (fun _ => true)) →ₗ[UD α] VermaDm α lam) : f = 0 :=
  hom_off_all_Dm hα0 hα1 lam hlam f

/-- **On the hyperplane, for `λ ≠ 0` and `λ ≠ β`, the vectors of weight `λ - β` annihilated by `n⁺` form a
line.** -/
theorem d21m_line (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (lam : Fin 3 → ℂ)
    (hlam : AtypicalDm α lam (fun _ => true)) (h0 : lam ≠ fun _ => 0) (h1 : lam ≠ fun _ => 1) :
    ∃ w₀ : VermaDm α lam, w₀ ≠ 0 ∧ IsPrimitiveDm α w₀ ∧
      HasWeightD α (shiftD lam (fun _ => true)) w₀ ∧
      ∀ w : VermaDm α lam, IsPrimitiveDm α w → HasWeightD α (shiftD lam (fun _ => true)) w →
        ∃ c : ℂ, w = algebraMap ℂ (UD α) c • w₀ :=
  line_all_Dm hα0 hα1 lam hlam h0 h1

/-- **On the hyperplane, for `λ ≠ 0` and `λ ≠ β`: `Hom_g(M(λ - β), M(λ)) = ℂ`.** -/
theorem d21m_hom_line (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (lam : Fin 3 → ℂ)
    (hlam : AtypicalDm α lam (fun _ => true)) (h0 : lam ≠ fun _ => 0) (h1 : lam ≠ fun _ => 1) :
    ∃ f : VermaDm α (shiftD lam (fun _ => true)) →ₗ[UD α] VermaDm α lam, f ≠ 0 ∧
      ∀ g : VermaDm α (shiftD lam (fun _ => true)) →ₗ[UD α] VermaDm α lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UD α) c • f x :=
  hom_line_all_Dm hα0 hα1 lam hlam h0 h1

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
        ∃ a b : ℂ, w = algebraMap ℂ (UD α) a • w₁ + algebraMap ℂ (UD α) b • w₂ :=
  plane_all_Dm hα0 hα1 lam hlam

/-- **For `λ = 0` and for `λ = β`: `Hom_g(M(λ - β), M(λ))` has dimension two.** -/
theorem d21m_hom_plane (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (lam : Fin 3 → ℂ)
    (hlam : lam = (fun _ => 0) ∨ lam = (fun _ => 1)) :
    ∃ f g : VermaDm α (shiftD lam (fun _ => true)) →ₗ[UD α] VermaDm α lam,
      (∀ a b : ℂ, (∀ x, algebraMap ℂ (UD α) a • f x + algebraMap ℂ (UD α) b • g x = 0) →
        a = 0 ∧ b = 0) ∧
      ∀ h : VermaDm α (shiftD lam (fun _ => true)) →ₗ[UD α] VermaDm α lam,
        ∃ a b : ℂ, ∀ x, h x = algebraMap ℂ (UD α) a • f x + algebraMap ℂ (UD α) b • g x :=
  hom_plane_all_Dm hα0 hα1 lam hlam

end OddSingularVector
