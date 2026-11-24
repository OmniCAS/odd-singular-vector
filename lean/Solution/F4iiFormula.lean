/-
Solution file for `comparator`: the statements of `Challenge/F4iiFormula.lean` (Definition 8.6 for `F(4)`,
row (ii) of Table 3: the vector `W(λ) v_λ⁺` of `Defs/F4iiFormula.lean`, a product of shifted Casimir elements
of `sl(2)` and of `so(5)` applied to `f_β v_λ⁺`), proved in `OddSingularVector/F4ii/Form*.lean`:

* `FormBr`: the bracket lemmas still missing for the PBW normal ordering of `U(sl(2))`, `U(so(5))` and for
  moving the odd lowering letters of row (ii) to the front;
* `FormCas`: the Casimir elements `casA1`, `casB2` commute with `sl(2)`, resp. `so(5)` (both sides in PBW
  normal form) and act by `cvalA1 μ`, `cvalB2 μ` on primitive vectors of weight `μ`;
* `FormR*`, for each of the eight odd positive roots: the matrices of `casA1` and `casB2` on the weight
  space `λ - β`, and the factors of `W(λ)` applied one by one to `f_β v_λ⁺`; the result is `c` times the
  certified vector `WFii_r` of `F4ii/CertR*` (`WFii_smulFiiF_r`), with `c ∈ {±1, ±2}` a non-zero constant
  for all eight roots; weight, primitivity on the hyperplane and non-vanishing follow from the certified
  facts about `WFii_r` (`F4ii/CertR*`, `F4ii/MainR*`);
* `FormMain`: the statements for every root; `f4iiW_spans` from the uniqueness in `f4ii_singular_K`
  (`F4ii/Main.lean`).
-/
import OddSingularVector.F4ii.FormMain
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- The Casimir element of `sl(2)` commutes with `sl(2)`. -/
theorem casA1_comm (A : GenF) (hA : A = .E ∨ A = .F ∨ A = .H) :
    casA1 ℂ * genF ℂ A = genF ℂ A * casA1 ℂ :=
  casA1_comm_FiiF A hA

/-- The Casimir element of `sl(2)` acts by `cvalA1 μ` on a vector annihilated by `E` on which `H` acts by
`μ_3`. -/
theorem casA1_smul {M : Type} [AddCommGroup M] [Module (UF4 ℂ) M] (mu : Fin 4 → ℂ) (w : M)
    (hw : genF ℂ .E • w = 0) (hwt : genF ℂ .H • w = algebraMap ℂ (UF4 ℂ) (mu 3) • w) :
    casA1 ℂ • w = algebraMap ℂ (UF4 ℂ) (cvalA1 ℂ mu) • w := by
  letI : Module ℂ M := Module.compHom M (algebraMap ℂ (UF4 ℂ))
  haveI : IsScalarTower ℂ (UF4 ℂ) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact casA1_primFiiF mu hw hwt

/-- The Casimir element of `so(5)` commutes with `so(5)`. -/
theorem casB2_comm (x : GenB7) (hx : IsB2 x) :
    casB2 ℂ * genF ℂ (.G x) = genF ℂ (.G x) * casB2 ℂ :=
  casB2_comm_FiiF x hx

/-- The Casimir element of `so(5)` acts by `cvalB2 μ` on a vector of weight `μ` annihilated by the positive
root vectors of `so(5)`. -/
theorem casB2_smul {M : Type} [AddCommGroup M] [Module (UF4 ℂ) M] (mu : Fin 4 → ℂ) (w : M)
    (hw : ∀ x : GenB7, IsB2 x → IsPosF (.G x) → genF ℂ (.G x) • w = 0) (hwt : HasWeightF mu w) :
    casB2 ℂ • w = algebraMap ℂ (UF4 ℂ) (cvalB2 ℂ mu) • w := by
  letI : Module ℂ M := Module.compHom M (algebraMap ℂ (UF4 ℂ))
  haveI : IsScalarTower ℂ (UF4 ℂ) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact casB2_primFiiF mu hw hwt

/-- `W(λ) v_λ⁺` has weight `λ - β`. -/
theorem f4iiW_weight (s : SpinF) (d : Bool) (hs : s 0 = true) (lam : Fin 4 → ℂ) :
    HasWeightF (shiftFii lam s d) (WFii ℂ lam s d • hwvFii lam) :=
  f4iiW_weight_FiiF s d hs lam

/-- On the hyperplane `W(λ) v_λ⁺` is annihilated by `n⁺`. -/
theorem f4iiW_primitive (s : SpinF) (d : Bool) (hs : s 0 = true) (lam : Fin 4 → ℂ)
    (hlam : AtypicalFii lam s d) :
    IsPrimitiveFii ℂ (WFii ℂ lam s d • hwvFii lam) :=
  f4iiW_primitive_FiiF s d hs lam hlam

/-- **`W(λ) v_λ⁺` is never zero** (Proposition 8.10(b)). -/
theorem f4iiW_ne_zero (s : SpinF) (d : Bool) (hs : s 0 = true) (lam : Fin 4 → ℂ) :
    WFii ℂ lam s d • hwvFii lam ≠ 0 :=
  f4iiW_ne_zero_FiiF s d hs lam

/-- **On the hyperplane `W(λ) v_λ⁺` spans the vectors of weight `λ - β` annihilated by `n⁺`.** -/
theorem f4iiW_spans (s : SpinF) (d : Bool) (hs : s 0 = true) (lam : Fin 4 → ℂ)
    (hlam : AtypicalFii lam s d) (w : VermaFii lam) (hw : IsPrimitiveFii ℂ w)
    (hwt : HasWeightF (shiftFii lam s d) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UF4 ℂ) c • (WFii ℂ lam s d • hwvFii lam) := by
  obtain ⟨c, hc⟩ := f4iiW_spans_FiiF s d hs lam hlam w hw hwt
  exact ⟨c, by rw [algebraMap_smul]; exact hc⟩

end OddSingularVector
