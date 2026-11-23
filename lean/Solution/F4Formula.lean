/-
Solution file for `comparator`: the statements of `Challenge/F4Formula.lean` (Definition 8.6 for `F(4)`,
row (i) of Table 3: the vector `W(λ) v_λ⁺` of `Defs/F4Formula.lean`), proved in
`OddSingularVector/F4/Form*.lean`:

* `FormCas`: the Casimir element `casB7` commutes with `so(7)` (both sides in PBW normal form) and acts by
  `cvalF μ` on a vector of weight `μ` annihilated by the positive root vectors of `so(7)`;
* `FormR*`, for each root: the matrix of `casB7` on the weight space `λ - β`, and the factors of `W(λ)`
  applied one by one to `f_β v_λ⁺`; the result is `c(λ)` times the certified vector `WF_r` of
  `CertR*` (`WF_smul_r`), with `c` a non-zero constant for five roots and `±2 (λ + ρ_{so(7)}, β̄)` for
  the other three; the statements follow from the certified facts about `WF_r` (`FormMainR*`,
  `FormMain`).
-/
import OddSingularVector.F4.FormMain
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- The Casimir element of `so(7)` commutes with `so(7)`. -/
theorem casB7_comm (x : GenB7) : casB7 ℂ * genF ℂ (.G x) = genF ℂ (.G x) * casB7 ℂ :=
  casB7_comm_K x

/-- The Casimir element of `so(7)` acts by `cvalF μ` on a vector of weight `μ` annihilated by the
positive root vectors of `so(7)`. -/
theorem casB7_smul {M : Type} [AddCommGroup M] [Module (UF4 ℂ) M] (mu : Fin 4 → ℂ) (w : M)
    (hw : ∀ x : GenB7, IsPosF (.G x) → genF ℂ (.G x) • w = 0) (hwt : HasWeightF mu w) :
    casB7 ℂ • w = algebraMap ℂ (UF4 ℂ) (cvalF ℂ mu) • w := by
  letI : Module ℂ M := Module.compHom M (algebraMap ℂ (UF4 ℂ))
  haveI : IsScalarTower ℂ (UF4 ℂ) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact casB7_smul_prim mu hw hwt

/-- `W(λ) v_λ⁺` has weight `λ - β`. -/
theorem f4W_weight (s : SpinF) (lam : Fin 4 → ℂ) :
    HasWeightF (shiftF lam s) (WF ℂ lam s • hwvF lam) :=
  f4W_weight_K s lam

/-- On the hyperplane `W(λ) v_λ⁺` is annihilated by `n⁺`. -/
theorem f4W_primitive (s : SpinF) (lam : Fin 4 → ℂ) (hlam : AtypicalF lam s) :
    IsPrimitiveF ℂ (WF ℂ lam s • hwvF lam) :=
  f4W_primitive_K s lam hlam

/-- For the five roots of Proposition 8.10(b), `W(λ) v_λ⁺` is never zero. -/
theorem f4W_ne_zero (s : SpinF) (hs : ¬ (s 0 = true ∧ (s 1 = true ∨ s 2 = true))) (lam : Fin 4 → ℂ) :
    WF ℂ lam s • hwvF lam ≠ 0 :=
  f4W_ne_zero_K s hs lam

/-- For the three roots of Proposition 8.10(c), `W(λ) v_λ⁺` vanishes exactly on `(λ + ρ_{so(7)}, β̄) = 0`. -/
theorem f4W_eq_zero_iff (s : SpinF) (hs : s 0 = true ∧ (s 1 = true ∨ s 2 = true)) (lam : Fin 4 → ℂ) :
    WF ℂ lam s • hwvF lam = 0 ↔ linB7 ℂ lam s = 0 :=
  f4W_eq_zero_iff_K s hs lam

/-- On the hyperplane, where `W(λ) v_λ⁺` is not zero, it spans the vectors of weight `λ - β` annihilated
by `n⁺`. -/
theorem f4W_spans (s : SpinF) (lam : Fin 4 → ℂ) (hlam : AtypicalF lam s)
    (hne : WF ℂ lam s • hwvF lam ≠ 0) (w : VermaF lam) (hw : IsPrimitiveF ℂ w)
    (hwt : HasWeightF (shiftF lam s) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UF4 ℂ) c • (WF ℂ lam s • hwvF lam) := by
  obtain ⟨c, hc⟩ := f4W_spans_K s lam hlam hne w hw hwt
  exact ⟨c, by rw [algebraMap_smul]; exact hc⟩

end OddSingularVector
