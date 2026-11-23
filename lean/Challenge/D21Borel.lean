/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, the seven statements of `Challenge/D21.lean` for all three Borel
subalgebras of `D(2,1;α)` with one odd simple root (`k : Fin 3`, the `ε_{k+1}` that comes first; Section 8 of
the paper `paper/main.tex`, after Table 3), for `α ≠ 0, -1` (the paper's range; for `k = 0` the statements
of `Challenge/D21.lean` hold for every `α`). For the four odd positive roots `β` of the Borel subalgebra `k`
(the `V s` with `s k = true`): the vector `W(λ) v_λ⁺` of Definition 8.6 has weight `λ - β` (every `λ`); on
the hyperplane `2 (λ + ρ_k, β) = (β, β)` it is annihilated by `n⁺`; it is never zero; on the hyperplane it
spans the vectors of weight `λ - β` annihilated by `n⁺` and `Hom_g(M(λ - β), M(λ)) = ℂ`; off the
hyperplane there is no such vector and `Hom = 0`.

Everything the statements depend on is in `OddSingularVector/Defs/D21Borel.lean`,
`OddSingularVector/Defs/D21.lean` and Mathlib.
-/
import OddSingularVector.Defs.D21Borel
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- `W(λ) v_λ⁺` has weight `λ - β`. -/
theorem d21k_weight (α : ℂ) (k : Fin 3) (s : Fin 3 → Bool) (hs : s k = true) (lam : Fin 3 → ℂ) :
    HasWeightD α (shiftD lam s) (WDk α k lam s • hwvDk α k lam) := by
  sorry

/-- On the hyperplane `W(λ) v_λ⁺` is annihilated by `n⁺`. -/
theorem d21k_primitive (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (k : Fin 3) (s : Fin 3 → Bool)
    (hs : s k = true) (lam : Fin 3 → ℂ) (hlam : AtypicalDk α k lam s) :
    IsPrimitiveDk α k (WDk α k lam s • hwvDk α k lam) := by
  sorry

/-- `W(λ) v_λ⁺` is never zero. -/
theorem d21k_ne_zero (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (k : Fin 3) (s : Fin 3 → Bool)
    (hs : s k = true) (lam : Fin 3 → ℂ) :
    WDk α k lam s • hwvDk α k lam ≠ 0 := by
  sorry

/-- On the hyperplane `W(λ) v_λ⁺` spans the vectors of weight `λ - β` annihilated by `n⁺`. -/
theorem d21k_unique (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (k : Fin 3) (s : Fin 3 → Bool)
    (hs : s k = true) (lam : Fin 3 → ℂ) (hlam : AtypicalDk α k lam s) (w : VermaDk α k lam)
    (hw : IsPrimitiveDk α k w) (hwt : HasWeightD α (shiftD lam s) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UD α) c • (WDk α k lam s • hwvDk α k lam) := by
  sorry

/-- **`Hom_g(M(λ - β), M(λ)) = ℂ` on the hyperplane.** -/
theorem d21k_hom (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (k : Fin 3) (s : Fin 3 → Bool)
    (hs : s k = true) (lam : Fin 3 → ℂ) (hlam : AtypicalDk α k lam s) :
    ∃ f : VermaDk α k (shiftD lam s) →ₗ[UD α] VermaDk α k lam, f ≠ 0 ∧
      ∀ g : VermaDk α k (shiftD lam s) →ₗ[UD α] VermaDk α k lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UD α) c • f x := by
  sorry

/-- Off the hyperplane there is no non-zero vector of weight `λ - β` annihilated by `n⁺`. -/
theorem d21k_off (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (k : Fin 3) (s : Fin 3 → Bool)
    (hs : s k = true) (lam : Fin 3 → ℂ) (hlam : ¬ AtypicalDk α k lam s) (w : VermaDk α k lam)
    (hw : IsPrimitiveDk α k w) (hwt : HasWeightD α (shiftD lam s) w) : w = 0 := by
  sorry

/-- Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0`. -/
theorem d21k_hom_off (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (k : Fin 3) (s : Fin 3 → Bool)
    (hs : s k = true) (lam : Fin 3 → ℂ) (hlam : ¬ AtypicalDk α k lam s)
    (f : VermaDk α k (shiftD lam s) →ₗ[UD α] VermaDk α k lam) : f = 0 := by
  sorry

end OddSingularVector
