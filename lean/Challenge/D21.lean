/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, Theorem 8.1 of the paper (`paper/main.tex`) for the exceptional
Lie superalgebra `D(2,1;α)` and the Borel subalgebra of the first row of Table 3 (simple roots
`ε_1 - ε_2 - ε_3`, `2ε_2`, `2ε_3`), together with the explicit vector of Definition 8.6 and
Proposition 8.10 (b) (it vanishes nowhere). The statements are made for every `α ∈ ℂ`; for
`α ≠ 0, -1` the algebra is `D(2,1;α)` (see `Defs/D21.lean`).

The odd positive roots are `β = ε_1 ± ε_2 ± ε_3`; `β` is the weight of `V s` with `s 0 = true`,
and `λ - β` is `shiftD lam s`. For each of them:

* `d21_weight`: the vector `W(λ) v_λ⁺ = WD α lam s • hwvD α lam` has weight `λ - β` (every `λ`);
* `d21_primitive`: if `2 (λ + ρ, β) = (β, β)` (`AtypicalD`), it is annihilated by `n⁺`;
* `d21_ne_zero`: it is never zero;
* `d21_unique`: if `2 (λ + ρ, β) = (β, β)`, every vector of weight `λ - β` annihilated by `n⁺`
  is a multiple of it;
* `d21_hom`: then `Hom_g(M(λ - β), M(λ)) = ℂ`;
* `d21_off`, `d21_hom_off`: if `2 (λ + ρ, β) ≠ (β, β)`, there is no non-zero such vector and
  every homomorphism `M(λ - β) → M(λ)` is zero.

Everything the statements depend on is in `OddSingularVector/Defs/D21.lean` and Mathlib.
-/
import OddSingularVector.Defs.D21
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- `W(λ) v_λ⁺` has weight `λ - β`. -/
theorem d21_weight (α : ℂ) (s : Fin 3 → Bool) (hs : s 0 = true) (lam : Fin 3 → ℂ) :
    HasWeightD α (shiftD lam s) (WD α lam s • hwvD α lam) := by
  sorry

/-- On the hyperplane `W(λ) v_λ⁺` is annihilated by `n⁺`. -/
theorem d21_primitive (α : ℂ) (s : Fin 3 → Bool) (hs : s 0 = true) (lam : Fin 3 → ℂ)
    (hlam : AtypicalD α lam s) :
    IsPrimitiveD α (WD α lam s • hwvD α lam) := by
  sorry

/-- `W(λ) v_λ⁺` is never zero. -/
theorem d21_ne_zero (α : ℂ) (s : Fin 3 → Bool) (hs : s 0 = true) (lam : Fin 3 → ℂ) :
    WD α lam s • hwvD α lam ≠ 0 := by
  sorry

/-- On the hyperplane `W(λ) v_λ⁺` spans the vectors of weight `λ - β` annihilated by `n⁺`. -/
theorem d21_unique (α : ℂ) (s : Fin 3 → Bool) (hs : s 0 = true) (lam : Fin 3 → ℂ)
    (hlam : AtypicalD α lam s) (w : VermaD α lam) (hw : IsPrimitiveD α w)
    (hwt : HasWeightD α (shiftD lam s) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UD α) c • (WD α lam s • hwvD α lam) := by
  sorry

/-- **`Hom_g(M(λ - β), M(λ)) = ℂ` on the hyperplane.** -/
theorem d21_hom (α : ℂ) (s : Fin 3 → Bool) (hs : s 0 = true) (lam : Fin 3 → ℂ)
    (hlam : AtypicalD α lam s) :
    ∃ f : VermaD α (shiftD lam s) →ₗ[UD α] VermaD α lam, f ≠ 0 ∧
      ∀ g : VermaD α (shiftD lam s) →ₗ[UD α] VermaD α lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UD α) c • f x := by
  sorry

/-- Off the hyperplane there is no non-zero vector of weight `λ - β` annihilated by `n⁺`. -/
theorem d21_off (α : ℂ) (s : Fin 3 → Bool) (hs : s 0 = true) (lam : Fin 3 → ℂ)
    (hlam : ¬ AtypicalD α lam s) (w : VermaD α lam) (hw : IsPrimitiveD α w)
    (hwt : HasWeightD α (shiftD lam s) w) : w = 0 := by
  sorry

/-- Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0`. -/
theorem d21_hom_off (α : ℂ) (s : Fin 3 → Bool) (hs : s 0 = true) (lam : Fin 3 → ℂ)
    (hlam : ¬ AtypicalD α lam s) (f : VermaD α (shiftD lam s) →ₗ[UD α] VermaD α lam) :
    f = 0 := by
  sorry

end OddSingularVector
