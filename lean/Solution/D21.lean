/-
Solution file for `comparator`: the statements of `Challenge/D21.lean` (the exceptional Lie
superalgebra `D(2,1;α)`, the Borel subalgebra of the first row of Table 3, and its four odd positive
roots `β = ε_1 ± ε_2 ± ε_3`), proved by the development in `OddSingularVector/D21/`:

* the weight and the annihilation by `n⁺` on the hyperplane, by computing in `UD α`
  (`D21/Exist.lean`: the expansion of `W(λ) v_λ⁺` into at most four vectors
  `F_1^a F_2^b V(t) v_λ⁺`; `E 0`, `E 1`, `E 2` annihilate it for every `λ`, and the simple odd root
  vector sends it to the left side of `AtypicalD` times `F_1^{[s 1]} F_2^{[s 2]} v_λ⁺`);
* the weight space `λ - β` is spanned by those vectors (`D21/Span.lean`, `D21/WtSpace.lean`);
* linear independence, hence non-vanishing, uniqueness and the vanishing off the hyperplane, from a
  model in which the lowering generators act independently of `λ` (`D21/Indep.lean`,
  `D21/Final.lean`): the Fock model of `gl(9|8)` restricted along the adjoint representation
  (`D21/Model.lean`), whose relations are the super Jacobi identity.
-/
import OddSingularVector.D21.Main
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- `W(λ) v_λ⁺` has weight `λ - β`. -/
theorem d21_weight (α : ℂ) (s : Fin 3 → Bool) (hs : s 0 = true) (lam : Fin 3 → ℂ) :
    HasWeightD α (shiftD lam s) (WD α lam s • hwvD α lam) :=
  WD_weight α (isPrimitiveD_hwvD α lam) (hasWeightD_hwvD α lam) hs

/-- On the hyperplane `W(λ) v_λ⁺` is annihilated by `n⁺`. -/
theorem d21_primitive (α : ℂ) (s : Fin 3 → Bool) (hs : s 0 = true) (lam : Fin 3 → ℂ)
    (hlam : AtypicalD α lam s) :
    IsPrimitiveD α (WD α lam s • hwvD α lam) :=
  WD_primitive α (isPrimitiveD_hwvD α lam) (hasWeightD_hwvD α lam) hs hlam

/-- `W(λ) v_λ⁺` is never zero. -/
theorem d21_ne_zero (α : ℂ) (s : Fin 3 → Bool) (hs : s 0 = true) (lam : Fin 3 → ℂ) :
    WD α lam s • hwvD α lam ≠ 0 :=
  WD_ne_zero_of (fockModelD α) hs lam

/-- On the hyperplane `W(λ) v_λ⁺` spans the vectors of weight `λ - β` annihilated by `n⁺`. -/
theorem d21_unique (α : ℂ) (s : Fin 3 → Bool) (hs : s 0 = true) (lam : Fin 3 → ℂ)
    (_hlam : AtypicalD α lam s) (w : VermaD α lam) (hw : IsPrimitiveD α w)
    (hwt : HasWeightD α (shiftD lam s) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UD α) c • (WD α lam s • hwvD α lam) := by
  obtain ⟨c, hc⟩ := inv_unique_of (fockModelD α) hs hwt (hw (.E 1) trivial) (hw (.E 2) trivial)
  exact ⟨c, by rw [algebraMap_smul]; exact hc⟩

/-- **`Hom_g(M(λ - β), M(λ)) = ℂ` on the hyperplane.** -/
theorem d21_hom (α : ℂ) (s : Fin 3 → Bool) (hs : s 0 = true) (lam : Fin 3 → ℂ)
    (hlam : AtypicalD α lam s) :
    ∃ f : VermaD α (shiftD lam s) →ₗ[UD α] VermaD α lam, f ≠ 0 ∧
      ∀ g : VermaD α (shiftD lam s) →ₗ[UD α] VermaD α lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UD α) c • f x :=
  homD_eq_of_span lam (shiftD lam s) (d21_primitive α s hs lam hlam) (d21_weight α s hs lam)
    (d21_ne_zero α s hs lam)
    (fun _ hw hwt => inv_unique_of (fockModelD α) hs hwt (hw (.E 1) trivial) (hw (.E 2) trivial))

/-- Off the hyperplane there is no non-zero vector of weight `λ - β` annihilated by `n⁺`. -/
theorem d21_off (α : ℂ) (s : Fin 3 → Bool) (hs : s 0 = true) (lam : Fin 3 → ℂ)
    (hlam : ¬ AtypicalD α lam s) (w : VermaD α lam) (hw : IsPrimitiveD α w)
    (hwt : HasWeightD α (shiftD lam s) w) : w = 0 :=
  off_of (fockModelD α) hs hlam hw hwt

/-- Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0`. -/
theorem d21_hom_off (α : ℂ) (s : Fin 3 → Bool) (hs : s 0 = true) (lam : Fin 3 → ℂ)
    (hlam : ¬ AtypicalD α lam s) (f : VermaD α (shiftD lam s) →ₗ[UD α] VermaD α lam) :
    f = 0 :=
  hom_eq_zero_of_primitiveD lam (shiftD lam s) (fun w hw hwt => d21_off α s hs lam hlam w hw hwt) f

end OddSingularVector
