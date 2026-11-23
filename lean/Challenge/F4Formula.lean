/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, Definition 8.6, Theorem 8.8 and Proposition 8.10(b), (c) of the paper
(`paper/main.tex`, Section 8) for `F(4)` and its distinguished Borel subalgebra (`Defs/F4.lean`, row (i) of
Table 3): the explicit vector `W(λ) v_λ⁺` (`WF`, `Defs/F4Formula.lean`, a product of shifted Casimir
elements of `so(7)` applied to `f_β v_λ⁺`).

* Self-validation of the definitions: `casB7` commutes with `so(7)` (`casB7_comm`) and acts by `cvalF μ` on
  a vector of weight `μ` annihilated by the positive root vectors of `so(7)`, in any module (`casB7_smul`).
* For the eight odd positive roots `β` (the `V s false`): `W(λ) v_λ⁺` has weight `λ - β` (every `λ`,
  `f4W_weight`); it is annihilated by `n⁺` on the hyperplane `2 (λ + ρ, β) = (β, β)` (`f4W_primitive`);
  on the hyperplane every vector of weight `λ - β` annihilated by `n⁺` is a multiple of it wherever it is
  not zero (`f4W_spans`).
* Where it vanishes (Proposition 8.10(b), (c)): for the five roots with `s 0 = false` or
  `s = ![true, false, false]` it is never zero (`f4W_ne_zero`); for the three roots `½(δ + ε_1 ± ε_2 ± ε_3)`
  other than `½(δ + ε_1 - ε_2 - ε_3)` (`s 0 = true` and `s 1 = true` or `s 2 = true`) it is zero exactly when
  `(λ + ρ_{so(7)}, β̄) = 0` (`linB7`, `f4W_eq_zero_iff`).

Everything the statements depend on is in `OddSingularVector/Defs/F4Formula.lean`,
`OddSingularVector/Defs/F4.lean`, `OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean`
and Mathlib.
-/
import OddSingularVector.Defs.F4Formula
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- The Casimir element of `so(7)` commutes with `so(7)`. -/
theorem casB7_comm (x : GenB7) : casB7 ℂ * genF ℂ (.G x) = genF ℂ (.G x) * casB7 ℂ := by
  sorry

/-- The Casimir element of `so(7)` acts by `cvalF μ` on a vector of weight `μ` annihilated by the
positive root vectors of `so(7)`. -/
theorem casB7_smul {M : Type} [AddCommGroup M] [Module (UF4 ℂ) M] (mu : Fin 4 → ℂ) (w : M)
    (hw : ∀ x : GenB7, IsPosF (.G x) → genF ℂ (.G x) • w = 0) (hwt : HasWeightF mu w) :
    casB7 ℂ • w = algebraMap ℂ (UF4 ℂ) (cvalF ℂ mu) • w := by
  sorry

/-- `W(λ) v_λ⁺` has weight `λ - β`. -/
theorem f4W_weight (s : SpinF) (lam : Fin 4 → ℂ) :
    HasWeightF (shiftF lam s) (WF ℂ lam s • hwvF lam) := by
  sorry

/-- On the hyperplane `W(λ) v_λ⁺` is annihilated by `n⁺`. -/
theorem f4W_primitive (s : SpinF) (lam : Fin 4 → ℂ) (hlam : AtypicalF lam s) :
    IsPrimitiveF ℂ (WF ℂ lam s • hwvF lam) := by
  sorry

/-- For the five roots of Proposition 8.10(b), `W(λ) v_λ⁺` is never zero. -/
theorem f4W_ne_zero (s : SpinF) (hs : ¬ (s 0 = true ∧ (s 1 = true ∨ s 2 = true))) (lam : Fin 4 → ℂ) :
    WF ℂ lam s • hwvF lam ≠ 0 := by
  sorry

/-- For the three roots of Proposition 8.10(c), `W(λ) v_λ⁺` vanishes exactly on `(λ + ρ_{so(7)}, β̄) = 0`. -/
theorem f4W_eq_zero_iff (s : SpinF) (hs : s 0 = true ∧ (s 1 = true ∨ s 2 = true)) (lam : Fin 4 → ℂ) :
    WF ℂ lam s • hwvF lam = 0 ↔ linB7 ℂ lam s = 0 := by
  sorry

/-- On the hyperplane, where `W(λ) v_λ⁺` is not zero, it spans the vectors of weight `λ - β` annihilated
by `n⁺`. -/
theorem f4W_spans (s : SpinF) (lam : Fin 4 → ℂ) (hlam : AtypicalF lam s)
    (hne : WF ℂ lam s • hwvF lam ≠ 0) (w : VermaF lam) (hw : IsPrimitiveF ℂ w)
    (hwt : HasWeightF (shiftF lam s) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UF4 ℂ) c • (WF ℂ lam s • hwvF lam) := by
  sorry

end OddSingularVector
