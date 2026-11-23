/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, Definition 8.6, Theorem 8.8 and Proposition 8.10(b) of the paper
(`paper/main.tex`, Section 8) for `G(3)` and the Borel subalgebra of `Defs/G3.lean`: the explicit vector
`W(λ) v_λ⁺` (`WG`, `Defs/G3Formula.lean`, a product of shifted Casimir elements of `G_2` applied to
`f_β v_λ⁺`).

* Self-validation of the definitions: `casG2` commutes with `G_2` (`casG2_comm`) and acts by `cvalG μ` on
  a vector of weight `μ` annihilated by the positive root vectors of `G_2`, in any module (`casG2_smul`).
* For the seven odd positive roots `β = δ + wt(e_p)`: `W(λ) v_λ⁺` has weight `λ - β` (every `λ`,
  `g3W_weight`); it is annihilated by `n⁺` on the hyperplane `2 (λ + ρ, β) = (β, β)` (`g3W_primitive`);
  it is never zero (`g3W_ne_zero`); on the hyperplane every vector of weight `λ - β` annihilated by `n⁺`
  is a multiple of it (`g3W_spans`).

Everything the statements depend on is in `OddSingularVector/Defs/G3Formula.lean`,
`OddSingularVector/Defs/G3.lean`, `OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean`
and Mathlib.
-/
import OddSingularVector.Defs.G3Formula
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- The Casimir element of `G_2` commutes with `G_2`. -/
theorem casG2_comm (x : GenG2) : casG2 ℂ * genG ℂ (.G x) = genG ℂ (.G x) * casG2 ℂ := by
  sorry

/-- The Casimir element of `G_2` acts by `cvalG μ` on a vector of weight `μ` annihilated by the
positive root vectors of `G_2`. -/
theorem casG2_smul {M : Type} [AddCommGroup M] [Module (UG ℂ) M] (mu : Fin 3 → ℂ) (w : M)
    (hw : ∀ x : GenG2, IsPosG (.G x) → genG ℂ (.G x) • w = 0) (hwt : HasWeightG mu w) :
    casG2 ℂ • w = algebraMap ℂ (UG ℂ) (cvalG ℂ mu) • w := by
  sorry

/-- `W(λ) v_λ⁺` has weight `λ - β`. -/
theorem g3W_weight (p : W7) (lam : Fin 3 → ℂ) :
    HasWeightG (shiftG lam p) (WG ℂ lam p • hwvG lam) := by
  sorry

/-- On the hyperplane `W(λ) v_λ⁺` is annihilated by `n⁺`. -/
theorem g3W_primitive (p : W7) (lam : Fin 3 → ℂ) (hlam : AtypicalG lam p) :
    IsPrimitiveG ℂ (WG ℂ lam p • hwvG lam) := by
  sorry

/-- `W(λ) v_λ⁺` is never zero (Proposition 8.10(b)). -/
theorem g3W_ne_zero (p : W7) (lam : Fin 3 → ℂ) : WG ℂ lam p • hwvG lam ≠ 0 := by
  sorry

/-- On the hyperplane `W(λ) v_λ⁺` spans the vectors of weight `λ - β` annihilated by `n⁺`. -/
theorem g3W_spans (p : W7) (lam : Fin 3 → ℂ) (hlam : AtypicalG lam p) (w : VermaG lam)
    (hw : IsPrimitiveG ℂ w) (hwt : HasWeightG (shiftG lam p) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UG ℂ) c • (WG ℂ lam p • hwvG lam) := by
  sorry

end OddSingularVector
