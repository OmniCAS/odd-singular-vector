/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, Definition 8.6, Theorem 8.8 and Proposition 8.10(b) of the paper
(`paper/main.tex`, Section 8) for `F(4)` and the Borel subalgebra of row (ii) of Table 3 (`Defs/F4ii.lean`):
the explicit vector `W(λ) v_λ⁺` (`WFii`, `Defs/F4iiFormula.lean`, a product of shifted Casimir elements of
`sl(2)` and of `so(5)` applied to `f_β v_λ⁺`).

* Self-validation of the definitions: `casA1` commutes with `sl(2)` and `casB2` with `so(5)`
  (`casA1_comm`, `casB2_comm`), and they act by `cvalA1 μ`, `cvalB2 μ` on a vector of weight `μ` annihilated
  by `E`, respectively by the positive root vectors of `so(5)`, in any module (`casA1_smul`, `casB2_smul`).
* For the eight odd positive roots `β` (the `V s d` with `s 0 = true`): `W(λ) v_λ⁺` has weight `λ - β`
  (every `λ`, `f4iiW_weight`); it is never zero (`f4iiW_ne_zero`, Proposition 8.10(b)); on the hyperplane
  `2 (λ + ρ, β) = (β, β)` it is annihilated by `n⁺` (`f4iiW_primitive`) and every vector of weight `λ - β`
  annihilated by `n⁺` is a multiple of it (`f4iiW_spans`).

Everything the statements depend on is in `OddSingularVector/Defs/F4iiFormula.lean`,
`OddSingularVector/Defs/F4ii.lean`, `OddSingularVector/Defs/F4Formula.lean`, `OddSingularVector/Defs/F4.lean`,
`OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.F4iiFormula
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- The Casimir element of `sl(2)` commutes with `sl(2)`. -/
theorem casA1_comm (A : GenF) (hA : A = .E ∨ A = .F ∨ A = .H) :
    casA1 ℂ * genF ℂ A = genF ℂ A * casA1 ℂ := by
  sorry

/-- The Casimir element of `sl(2)` acts by `cvalA1 μ` on a vector annihilated by `E` on which `H` acts by
`μ_3`. -/
theorem casA1_smul {M : Type} [AddCommGroup M] [Module (UF4 ℂ) M] (mu : Fin 4 → ℂ) (w : M)
    (hw : genF ℂ .E • w = 0) (hwt : genF ℂ .H • w = algebraMap ℂ (UF4 ℂ) (mu 3) • w) :
    casA1 ℂ • w = algebraMap ℂ (UF4 ℂ) (cvalA1 ℂ mu) • w := by
  sorry

/-- The Casimir element of `so(5)` commutes with `so(5)`. -/
theorem casB2_comm (x : GenB7) (hx : IsB2 x) :
    casB2 ℂ * genF ℂ (.G x) = genF ℂ (.G x) * casB2 ℂ := by
  sorry

/-- The Casimir element of `so(5)` acts by `cvalB2 μ` on a vector of weight `μ` annihilated by the positive
root vectors of `so(5)`. -/
theorem casB2_smul {M : Type} [AddCommGroup M] [Module (UF4 ℂ) M] (mu : Fin 4 → ℂ) (w : M)
    (hw : ∀ x : GenB7, IsB2 x → IsPosF (.G x) → genF ℂ (.G x) • w = 0) (hwt : HasWeightF mu w) :
    casB2 ℂ • w = algebraMap ℂ (UF4 ℂ) (cvalB2 ℂ mu) • w := by
  sorry

/-- `W(λ) v_λ⁺` has weight `λ - β`. -/
theorem f4iiW_weight (s : SpinF) (d : Bool) (hs : s 0 = true) (lam : Fin 4 → ℂ) :
    HasWeightF (shiftFii lam s d) (WFii ℂ lam s d • hwvFii lam) := by
  sorry

/-- On the hyperplane `W(λ) v_λ⁺` is annihilated by `n⁺`. -/
theorem f4iiW_primitive (s : SpinF) (d : Bool) (hs : s 0 = true) (lam : Fin 4 → ℂ)
    (hlam : AtypicalFii lam s d) :
    IsPrimitiveFii ℂ (WFii ℂ lam s d • hwvFii lam) := by
  sorry

/-- **`W(λ) v_λ⁺` is never zero** (Proposition 8.10(b)). -/
theorem f4iiW_ne_zero (s : SpinF) (d : Bool) (hs : s 0 = true) (lam : Fin 4 → ℂ) :
    WFii ℂ lam s d • hwvFii lam ≠ 0 := by
  sorry

/-- **On the hyperplane `W(λ) v_λ⁺` spans the vectors of weight `λ - β` annihilated by `n⁺`.** -/
theorem f4iiW_spans (s : SpinF) (d : Bool) (hs : s 0 = true) (lam : Fin 4 → ℂ)
    (hlam : AtypicalFii lam s d) (w : VermaFii lam) (hw : IsPrimitiveFii ℂ w)
    (hwt : HasWeightF (shiftFii lam s d) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UF4 ℂ) c • (WFii ℂ lam s d • hwvFii lam) := by
  sorry

end OddSingularVector
