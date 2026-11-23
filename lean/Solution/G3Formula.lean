/-
Solution file for `comparator`: the statements of `Challenge/G3Formula.lean` (Definition 8.6 for `G(3)`:
the vector `W(λ) v_λ⁺` of `Defs/G3Formula.lean`), proved in `OddSingularVector/G3/Form*.lean`:

* `FormCas`: the Casimir element `casG2` commutes with `G_2` (both sides in PBW normal form) and acts by
  `cvalG μ` on a vector of weight `μ` annihilated by the positive root vectors of `G_2`;
* `FormR*`, for each root: the matrix of `casG2` on the weight space `λ - β`, and the factors of `W(λ)`
  applied one by one to `f_β v_λ⁺`; the result is a non-zero rational multiple of the certified vector
  `WG_r` of `CertR*` (`WG_smul_r`), so the statements follow from the certified facts about `WG_r`
  (`FormMainR*`, `FormMain`).
-/
import OddSingularVector.G3.FormMain
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- The Casimir element of `G_2` commutes with `G_2`. -/
theorem casG2_comm (x : GenG2) : casG2 ℂ * genG ℂ (.G x) = genG ℂ (.G x) * casG2 ℂ :=
  casG2_comm_K x

/-- The Casimir element of `G_2` acts by `cvalG μ` on a vector of weight `μ` annihilated by the
positive root vectors of `G_2`. -/
theorem casG2_smul {M : Type} [AddCommGroup M] [Module (UG ℂ) M] (mu : Fin 3 → ℂ) (w : M)
    (hw : ∀ x : GenG2, IsPosG (.G x) → genG ℂ (.G x) • w = 0) (hwt : HasWeightG mu w) :
    casG2 ℂ • w = algebraMap ℂ (UG ℂ) (cvalG ℂ mu) • w := by
  letI : Module ℂ M := Module.compHom M (algebraMap ℂ (UG ℂ))
  haveI : IsScalarTower ℂ (UG ℂ) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact casG2_smul_prim mu hw hwt

/-- `W(λ) v_λ⁺` has weight `λ - β`. -/
theorem g3W_weight (p : W7) (lam : Fin 3 → ℂ) :
    HasWeightG (shiftG lam p) (WG ℂ lam p • hwvG lam) :=
  g3W_weight_K p lam

/-- On the hyperplane `W(λ) v_λ⁺` is annihilated by `n⁺`. -/
theorem g3W_primitive (p : W7) (lam : Fin 3 → ℂ) (hlam : AtypicalG lam p) :
    IsPrimitiveG ℂ (WG ℂ lam p • hwvG lam) :=
  g3W_primitive_K p lam hlam

/-- `W(λ) v_λ⁺` is never zero (Proposition 8.10(b)). -/
theorem g3W_ne_zero (p : W7) (lam : Fin 3 → ℂ) : WG ℂ lam p • hwvG lam ≠ 0 :=
  g3W_ne_zero_K p lam

/-- On the hyperplane `W(λ) v_λ⁺` spans the vectors of weight `λ - β` annihilated by `n⁺`. -/
theorem g3W_spans (p : W7) (lam : Fin 3 → ℂ) (hlam : AtypicalG lam p) (w : VermaG lam)
    (hw : IsPrimitiveG ℂ w) (hwt : HasWeightG (shiftG lam p) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UG ℂ) c • (WG ℂ lam p • hwvG lam) := by
  obtain ⟨c, hc⟩ := g3W_spans_K p lam hlam w hw hwt
  exact ⟨c, by rw [algebraMap_smul]; exact hc⟩

end OddSingularVector
