/-
Calculations for the Borel subalgebra of `D(2,1;α)` with three odd simple roots (`Defs/D21Mixed.lean`).

Notation of the comments: the simple root vectors `e_A = V(-,+,+)`, `e_B = V(+,-,+)`, `e_C = V(+,+,-)`
(roots `-ε_1+ε_2+ε_3`, `ε_1-ε_2+ε_3`, `ε_1+ε_2-ε_3`), the opposite ones `f_A = V(+,-,-)`, `f_B = V(-,+,-)`,
`f_C = V(-,-,+)`, `f_β = V(-,-,-)`, and `c_i = cD α i`, `c_0 + c_1 + c_2 = 0`.

* The brackets of these vectors (`bD_*_Dm`): `[e_X, f_Y] = 0` for `X ≠ Y`, `[e_X, f_X] = h_X` (a
  combination of the `H i`), `[e_B, e_C] = -2 c_0 E_0` and cyclically, `[f_A, f_C] = 2 c_1 F_1`, ….
* `u_A = c_2 f_B f_C f_A - c_1 f_C f_B f_A` and `u_C = c_1 f_A f_B f_C - c_0 f_B f_A f_C` (`uA_Dm`, `uC_Dm`):
  on a vector `v` annihilated by `n⁺` of this Borel subalgebra and of weight `0`, `u_A v` and `u_C v` are
  annihilated by `e_A`, `e_B`, `e_C` (`eA_uC_Dm`, …), hence by `n⁺` (`primDm_of_simple`).
* The odd reflection at `e_A`: if `w` is annihilated by the positive generators of `Defs/D21.lean` and has
  weight `μ = (1, -1, -1)`, then `e_A w` is annihilated by `n⁺` of this Borel subalgebra and has weight `0`
  (`isPrimitiveDm_eA_Dm`, `hasWeightD_eA_Dm`); `u_A e_A w = 0` (`uA_eA_Dm`), and
  `u_C e_A w = 2 c_1 c_2 · ℓ w` with `ℓ = f_B e_A F_1 + f_C e_A F_2 + 2 c_0 F_0 + f_β e_A`, a combination of
  products of lowering generators of `Defs/D21.lean` (`uC_eA_Dm`, `lowDm`).
* `E_0 ℓ w = (c_0 λ_0 - c_1 λ_1 - c_2 λ_2) w` for `w` annihilated by the positive generators of
  `Defs/D21.lean`, of weight `λ` (`E0_low_Dm`).
-/
import OddSingularVector.D21.Span
import OddSingularVector.D21.Inv
import OddSingularVector.Defs.D21Mixed

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] (α : K)

/-! ### Brackets -/

/-- Evaluation of a bracket of two odd basis vectors. -/
macro "bdvv_Dm" : tactic =>
  `(tactic| (
    rw [OddSingularVector.bD_V_V, Fin.sum_univ_three, OddSingularVector.prod_erase_0,
      OddSingularVector.prod_erase_1, OddSingularVector.prod_erase_2];
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, OddSingularVector.psiD, OddSingularVector.momU_tf,
      OddSingularVector.momU_ft, OddSingularVector.momU_tt, OddSingularVector.momU_ff, mul_zero,
      zero_mul, zero_smul, zero_add, add_zero];
    try module))

section Brackets

theorem bD_eA_fA_Dm : bD α (.V ![false, true, true]) (.V ![true, false, false]) = (-cD K α 0) • genD α (.H 0) + cD K α 1 • genD α (.H 1) + cD K α 2 • genD α (.H 2) := by
  bdvv_Dm

theorem bD_eB_fB_Dm : bD α (.V ![true, false, true]) (.V ![false, true, false]) = cD K α 0 • genD α (.H 0) + (-cD K α 1) • genD α (.H 1) + cD K α 2 • genD α (.H 2) := by
  bdvv_Dm

theorem bD_eC_fC_Dm : bD α (.V ![true, true, false]) (.V ![false, false, true]) = cD K α 0 • genD α (.H 0) + cD K α 1 • genD α (.H 1) + (-cD K α 2) • genD α (.H 2) := by
  bdvv_Dm

theorem bD_fA_eA_Dm : bD α (.V ![true, false, false]) (.V ![false, true, true]) = (-cD K α 0) • genD α (.H 0) + cD K α 1 • genD α (.H 1) + cD K α 2 • genD α (.H 2) := by
  bdvv_Dm

theorem bD_eA_fB_Dm : bD α (.V ![false, true, true]) (.V ![false, true, false]) = 0 := by bdvv_Dm

theorem bD_eA_fC_Dm : bD α (.V ![false, true, true]) (.V ![false, false, true]) = 0 := by bdvv_Dm

theorem bD_eB_fA_Dm : bD α (.V ![true, false, true]) (.V ![true, false, false]) = 0 := by bdvv_Dm

theorem bD_eB_fC_Dm : bD α (.V ![true, false, true]) (.V ![false, false, true]) = 0 := by bdvv_Dm

theorem bD_eC_fA_Dm : bD α (.V ![true, true, false]) (.V ![true, false, false]) = 0 := by bdvv_Dm

theorem bD_eC_fB_Dm : bD α (.V ![true, true, false]) (.V ![false, true, false]) = 0 := by bdvv_Dm

theorem bD_eB_eC_Dm : bD α (.V ![true, false, true]) (.V ![true, true, false]) = (-2 * cD K α 0) • genD α (.E 0) := by bdvv_Dm

theorem bD_eA_eC_Dm : bD α (.V ![false, true, true]) (.V ![true, true, false]) = (-2 * cD K α 1) • genD α (.E 1) := by bdvv_Dm

theorem bD_eA_eB_Dm : bD α (.V ![false, true, true]) (.V ![true, false, true]) = (-2 * cD K α 2) • genD α (.E 2) := by bdvv_Dm

theorem bD_eB_eA_Dm : bD α (.V ![true, false, true]) (.V ![false, true, true]) = (-2 * cD K α 2) • genD α (.E 2) := by bdvv_Dm

theorem bD_eC_eA_Dm : bD α (.V ![true, true, false]) (.V ![false, true, true]) = (-2 * cD K α 1) • genD α (.E 1) := by bdvv_Dm

theorem bD_vT_eA_Dm : bD α (.V ![true, true, true]) (.V ![false, true, true]) = 0 := by bdvv_Dm

theorem bD_eA_eA_Dm : bD α (.V ![false, true, true]) (.V ![false, true, true]) = 0 := by bdvv_Dm

theorem bD_fA_fC_Dm : bD α (.V ![true, false, false]) (.V ![false, false, true]) = (2 * cD K α 1) • genD α (.F 1) := by bdvv_Dm

theorem bD_fA_fB_Dm : bD α (.V ![true, false, false]) (.V ![false, true, false]) = (2 * cD K α 2) • genD α (.F 2) := by bdvv_Dm

theorem bD_fB_fC_Dm : bD α (.V ![false, true, false]) (.V ![false, false, true]) = (2 * cD K α 0) • genD α (.F 0) := by bdvv_Dm

end Brackets

/-! ### The elements -/

/-- `u_A = c_2 f_B f_C f_A - c_1 f_C f_B f_A`. -/
def uA_Dm : UD α := cD K α 2 • (genD α (.V ![false, true, false]) * genD α (.V ![false, false, true]) * genD α (.V ![true, false, false])) - cD K α 1 • (genD α (.V ![false, false, true]) * genD α (.V ![false, true, false]) * genD α (.V ![true, false, false]))

/-- `u_C = c_1 f_A f_B f_C - c_0 f_B f_A f_C`. -/
def uC_Dm : UD α := cD K α 1 • (genD α (.V ![true, false, false]) * genD α (.V ![false, true, false]) * genD α (.V ![false, false, true])) - cD K α 0 • (genD α (.V ![false, true, false]) * genD α (.V ![true, false, false]) * genD α (.V ![false, false, true]))

/-- `ℓ = f_B e_A F_1 + f_C e_A F_2 + 2 c_0 F_0 + f_β e_A`. -/
def lowDm : UD α :=
  genD α (.V ![false, true, false]) * genD α (.V ![false, true, true]) * genD α (.F 1) + genD α (.V ![false, false, true]) * genD α (.V ![false, true, true]) * genD α (.F 2) + (2 * cD K α 0) • genD α (.F 0) + genD α (.V ![false, false, false]) * genD α (.V ![false, true, true])

/-! ### Moving generators -/

section Module

variable {M : Type v} [AddCommGroup M] [Module (UD α) M] [Module K M] [IsScalarTower K (UD α) M]

theorem uA_smul_Dm (X : M) :
    uA_Dm α • X = cD K α 2 • genD α (.V ![false, true, false]) • genD α (.V ![false, false, true]) • genD α (.V ![true, false, false]) • X - cD K α 1 • genD α (.V ![false, false, true]) • genD α (.V ![false, true, false]) • genD α (.V ![true, false, false]) • X := by
  simp only [uA_Dm, sub_smul, smul_assoc, mul_smul]

theorem uC_smul_Dm (X : M) :
    uC_Dm α • X = cD K α 1 • genD α (.V ![true, false, false]) • genD α (.V ![false, true, false]) • genD α (.V ![false, false, true]) • X - cD K α 0 • genD α (.V ![false, true, false]) • genD α (.V ![true, false, false]) • genD α (.V ![false, false, true]) • X := by
  simp only [uC_Dm, sub_smul, smul_assoc, mul_smul]

theorem lowDm_smul (X : M) :
    lowDm α • X = genD α (.V ![false, true, false]) • genD α (.V ![false, true, true]) • genD α (.F 1) • X + genD α (.V ![false, false, true]) • genD α (.V ![false, true, true]) • genD α (.F 2) • X + (2 * cD K α 0) • genD α (.F 0) • X
      + genD α (.V ![false, false, false]) • genD α (.V ![false, true, true]) • X := by
  simp only [lowDm, add_smul, smul_assoc, mul_smul]

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem vv_zero_Dm {p t : Fin 3 → Bool} (h : bD α (.V p) (.V t) = 0) (X : M) :
    genD α (.V p) • genD α (.V t) • X = -(genD α (.V t) • genD α (.V p) • X) := by
  rw [smul_V_V α X p t, h, zero_smul, add_zero]

theorem vv_H_Dm {p t : Fin 3 → Bool} {a b c : K}
    (h : bD α (.V p) (.V t) = a • genD α (.H 0) + b • genD α (.H 1) + c • genD α (.H 2))
    {ν : Fin 3 → K} {X : M} (hX : HasWeightD α ν X) :
    genD α (.V p) • genD α (.V t) • X
      = -(genD α (.V t) • genD α (.V p) • X) + (a * ν 0 + b * ν 1 + c * ν 2) • X := by
  rw [smul_V_V α X p t, h]
  simp only [add_smul, smul_assoc, hasWeightD_apply α hX, smul_smul]

theorem vv_gen_Dm {p t : Fin 3 → Bool} {a : K} {g : GenD} (h : bD α (.V p) (.V t) = a • genD α g)
    (X : M) :
    genD α (.V p) • genD α (.V t) • X = -(genD α (.V t) • genD α (.V p) • X) + a • genD α g • X := by
  rw [smul_V_V α X p t, h, smul_assoc]

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem E_V_f_Dm (X : M) {i : Fin 3} {t : Fin 3 → Bool} (ht : t i = false) :
    genD α (.E i) • genD α (.V t) • X
      = genD α (.V t) • genD α (.E i) • X + genD α (.V (Function.update t i true)) • X := by
  simp only [smul_E_Vx, ht, Bool.false_eq_true, ite_false]

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem F_V_t_Dm (X : M) {i : Fin 3} {t : Fin 3 → Bool} (ht : t i = true) :
    genD α (.F i) • genD α (.V t) • X
      = genD α (.V t) • genD α (.F i) • X + genD α (.V (Function.update t i false)) • X := by
  rw [smul_smul, genD_mul_even α rfl, add_smul, mul_smul, bD_F_V, ht]
  simp

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem V_F_t_Dm (X : M) {i : Fin 3} {t : Fin 3 → Bool} (ht : t i = true) :
    genD α (.V t) • genD α (.F i) • X
      = genD α (.F i) • genD α (.V t) • X - genD α (.V (Function.update t i false)) • X := by
  rw [smul_V_F, ht, ite_pos' rfl, sub_eq_add_neg]

theorem hasWeightD_V_Dm {ν : Fin 3 → K} {X : M} (hX : HasWeightD α ν X) (t : Fin 3 → Bool)
    (ν' : Fin 3 → K) (h : ∀ j, ν' j = ν j + sgnD K (t j)) :
    HasWeightD α ν' (genD α (.V t) • X) := by
  intro i
  rw [algebraMap_smul, smul_H_V α hX, h i]

theorem eq_zero_of_smul_Dm {c : K} (hc : c ≠ 0) {X : M} (h : c • X = 0) : X = 0 := by
  rw [← one_smul K X, ← inv_mul_cancel₀ hc, mul_smul, h, smul_zero]

theorem upd_Dm_1 : Function.update ![false, true, false] 0 true = ![true, true, false] := by decide
theorem upd_Dm_2 : Function.update ![false, true, true] 0 true = ![true, true, true] := by decide
theorem upd_Dm_3 : Function.update ![false, false, true] 0 true = ![true, false, true] := by decide
theorem upd_Dm_4 : Function.update ![false, false, false] 0 true = ![true, false, false] := by decide
theorem upd_Dm_5 : Function.update ![true, true, true] 1 false = ![true, false, true] := by decide
theorem upd_Dm_6 : Function.update ![true, true, true] 2 false = ![true, true, false] := by decide
theorem upd_Dm_7 : Function.update ![true, true, false] 1 false = ![true, false, false] := by decide
theorem upd_Dm_8 : Function.update ![true, false, true] 2 false = ![true, false, false] := by decide
theorem upd_Dm_9 : Function.update ![false, true, true] 1 false = ![false, false, true] := by decide
theorem upd_Dm_10 : Function.update ![false, false, true] 2 false = ![false, false, false] := by decide
theorem upd_Dm_11 : Function.update ![false, true, true] 2 false = ![false, true, false] := by decide

/-! ### The vectors `u_A v`, `u_C v` -/

section Singular

variable {v : M} (hv : IsPrimitiveDm α v) (hv0 : HasWeightD α (fun _ => 0) v)

omit [Module K M] [IsScalarTower K (UD α) M] in
include hv in
theorem kA_Dm : genD α (.V ![false, true, true]) • v = 0 := hv _ (Or.inr (Or.inr ⟨rfl, rfl⟩))

omit [Module K M] [IsScalarTower K (UD α) M] in
include hv in
theorem kB_Dm : genD α (.V ![true, false, true]) • v = 0 := hv _ (Or.inr (Or.inl ⟨rfl, rfl⟩))

omit [Module K M] [IsScalarTower K (UD α) M] in
include hv in
theorem kC_Dm : genD α (.V ![true, true, false]) • v = 0 := hv _ (Or.inl ⟨rfl, rfl⟩)

include hv0 in
theorem wt_fC_Dm : HasWeightD α ![-1, -1, 1] (genD α (.V ![false, false, true]) • v) :=
  hasWeightD_V_Dm α hv0 _ _ (by intro j; fin_cases j <;> norm_num [sgnD])

include hv0 in
theorem wt_fA_Dm : HasWeightD α ![1, -1, -1] (genD α (.V ![true, false, false]) • v) :=
  hasWeightD_V_Dm α hv0 _ _ (by intro j; fin_cases j <;> norm_num [sgnD])

include hv0 in
theorem wt_fBfC_Dm : HasWeightD α ![-2, 0, 0] (genD α (.V ![false, true, false]) • genD α (.V ![false, false, true]) • v) :=
  hasWeightD_V_Dm α (wt_fC_Dm α hv0) _ _ (by intro j; fin_cases j <;> norm_num [sgnD])

include hv0 in
theorem wt_fAfC_Dm : HasWeightD α ![0, -2, 0] (genD α (.V ![true, false, false]) • genD α (.V ![false, false, true]) • v) :=
  hasWeightD_V_Dm α (wt_fC_Dm α hv0) _ _ (by intro j; fin_cases j <;> norm_num [sgnD])

include hv0 in
theorem wt_fCfA_Dm : HasWeightD α ![0, -2, 0] (genD α (.V ![false, false, true]) • genD α (.V ![true, false, false]) • v) :=
  hasWeightD_V_Dm α (wt_fA_Dm α hv0) _ _ (by intro j; fin_cases j <;> norm_num [sgnD])

include hv0 in
theorem wt_fBfA_Dm : HasWeightD α ![0, 0, -2] (genD α (.V ![false, true, false]) • genD α (.V ![true, false, false]) • v) :=
  hasWeightD_V_Dm α (wt_fA_Dm α hv0) _ _ (by intro j; fin_cases j <;> norm_num [sgnD])

/-- Normal form at the end of a calculation (then the vectors are generalized and `module` is used). -/
macro "fin_Dm" : tactic =>
  `(tactic| (
    try simp only [smul_zero, neg_zero, zero_add, add_zero, smul_neg, smul_add, neg_neg,
      OddSingularVector.genD_smul_comm_K, smul_sub, sub_zero, zero_sub, neg_add_rev];
    try simp only [OddSingularVector.cD, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]))

include hv hv0 in
theorem eA_uC_Dm : genD α (.V ![false, true, true]) • uC_Dm α • v = 0 := by
  have h1 := vv_zero_Dm α (bD_eA_fC_Dm α) v
  have h2 := vv_zero_Dm α (bD_eA_fB_Dm α) (genD α (.V ![false, false, true]) • v)
  have h3 := vv_H_Dm α (bD_eA_fA_Dm α) (wt_fBfC_Dm α hv0)
  have h4 := vv_H_Dm α (bD_eA_fA_Dm α) (wt_fC_Dm α hv0)
  have h5 := vv_zero_Dm α (bD_eA_fB_Dm α) (genD α (.V ![true, false, false]) • genD α (.V ![false, false, true]) • v)
  rw [uC_smul_Dm, smul_sub, genD_smul_comm_K, genD_smul_comm_K, h3, h5, h4, h2, h1, kA_Dm α hv]
  fin_Dm
  generalize genD α (.V ![false, true, false]) • genD α (.V ![false, false, true]) • v = A0
  module

include hv hv0 in
theorem eB_uC_Dm : genD α (.V ![true, false, true]) • uC_Dm α • v = 0 := by
  have h1 := vv_zero_Dm α (bD_eB_fA_Dm α) (genD α (.V ![false, true, false]) • genD α (.V ![false, false, true]) • v)
  have h2 := vv_H_Dm α (bD_eB_fB_Dm α) (wt_fC_Dm α hv0)
  have h3 := vv_H_Dm α (bD_eB_fB_Dm α) (wt_fAfC_Dm α hv0)
  have h4 := vv_zero_Dm α (bD_eB_fA_Dm α) (genD α (.V ![false, false, true]) • v)
  have h5 := vv_zero_Dm α (bD_eB_fC_Dm α) v
  rw [uC_smul_Dm, smul_sub, genD_smul_comm_K, genD_smul_comm_K, h1, h2, h3, h4, h5, kB_Dm α hv]
  fin_Dm
  generalize genD α (.V ![true, false, false]) • genD α (.V ![false, false, true]) • v = A0
  module

include hv hv0 in
theorem eC_uC_Dm : genD α (.V ![true, true, false]) • uC_Dm α • v = 0 := by
  have h1 := vv_zero_Dm α (bD_eC_fA_Dm α) (genD α (.V ![false, true, false]) • genD α (.V ![false, false, true]) • v)
  have h2 := vv_zero_Dm α (bD_eC_fB_Dm α) (genD α (.V ![false, false, true]) • v)
  have h3 := vv_H_Dm α (bD_eC_fC_Dm α) hv0
  have h4 := vv_zero_Dm α (bD_eC_fB_Dm α) (genD α (.V ![true, false, false]) • genD α (.V ![false, false, true]) • v)
  have h5 := vv_zero_Dm α (bD_eC_fA_Dm α) (genD α (.V ![false, false, true]) • v)
  rw [uC_smul_Dm, smul_sub, genD_smul_comm_K, genD_smul_comm_K, h1, h2, h4, h5, h3, kC_Dm α hv]
  fin_Dm
  generalize genD α (.V ![true, false, false]) • genD α (.V ![false, true, false]) • v = A0
  generalize genD α (.V ![false, true, false]) • genD α (.V ![true, false, false]) • v = A1
  module

include hv hv0 in
theorem eA_uA_Dm : genD α (.V ![false, true, true]) • uA_Dm α • v = 0 := by
  have h1 := vv_zero_Dm α (bD_eA_fB_Dm α) (genD α (.V ![false, false, true]) • genD α (.V ![true, false, false]) • v)
  have h2 := vv_zero_Dm α (bD_eA_fC_Dm α) (genD α (.V ![true, false, false]) • v)
  have h3 := vv_H_Dm α (bD_eA_fA_Dm α) hv0
  have h4 := vv_zero_Dm α (bD_eA_fC_Dm α) (genD α (.V ![false, true, false]) • genD α (.V ![true, false, false]) • v)
  have h5 := vv_zero_Dm α (bD_eA_fB_Dm α) (genD α (.V ![true, false, false]) • v)
  rw [uA_smul_Dm, smul_sub, genD_smul_comm_K, genD_smul_comm_K, h1, h2, h4, h5, h3, kA_Dm α hv]
  fin_Dm
  generalize genD α (.V ![false, true, false]) • genD α (.V ![false, false, true]) • v = A0
  generalize genD α (.V ![false, false, true]) • genD α (.V ![false, true, false]) • v = A1
  module

include hv hv0 in
theorem eB_uA_Dm : genD α (.V ![true, false, true]) • uA_Dm α • v = 0 := by
  have h1 := vv_H_Dm α (bD_eB_fB_Dm α) (wt_fCfA_Dm α hv0)
  have h2 := vv_zero_Dm α (bD_eB_fC_Dm α) (genD α (.V ![true, false, false]) • v)
  have h3 := vv_zero_Dm α (bD_eB_fA_Dm α) v
  have h4 := vv_zero_Dm α (bD_eB_fC_Dm α) (genD α (.V ![false, true, false]) • genD α (.V ![true, false, false]) • v)
  have h5 := vv_H_Dm α (bD_eB_fB_Dm α) (wt_fA_Dm α hv0)
  rw [uA_smul_Dm, smul_sub, genD_smul_comm_K, genD_smul_comm_K, h1, h2, h4, h5, h3, kB_Dm α hv]
  fin_Dm
  generalize genD α (.V ![false, false, true]) • genD α (.V ![true, false, false]) • v = A0
  module

include hv hv0 in
theorem eC_uA_Dm : genD α (.V ![true, true, false]) • uA_Dm α • v = 0 := by
  have h1 := vv_zero_Dm α (bD_eC_fB_Dm α) (genD α (.V ![false, false, true]) • genD α (.V ![true, false, false]) • v)
  have h2 := vv_H_Dm α (bD_eC_fC_Dm α) (wt_fA_Dm α hv0)
  have h3 := vv_zero_Dm α (bD_eC_fA_Dm α) v
  have h4 := vv_H_Dm α (bD_eC_fC_Dm α) (wt_fBfA_Dm α hv0)
  have h5 := vv_zero_Dm α (bD_eC_fB_Dm α) (genD α (.V ![true, false, false]) • v)
  rw [uA_smul_Dm, smul_sub, genD_smul_comm_K, genD_smul_comm_K, h1, h2, h4, h5, h3, kC_Dm α hv]
  fin_Dm
  generalize genD α (.V ![false, true, false]) • genD α (.V ![true, false, false]) • v = A0
  module

include hv0 in
theorem hasWeightD_uC_Dm :
    HasWeightD α (shiftD (fun _ => (0 : K)) (fun _ => true)) (uC_Dm α • v) := by
  rw [uC_smul_Dm]
  refine HasWeightD.sub' α (HasWeightD.smul' α ?_ _) (HasWeightD.smul' α ?_ _)
  · exact hasWeightD_V_Dm α (wt_fBfC_Dm α hv0) _ _
      (by intro j; fin_cases j <;> norm_num [sgnD, shiftD])
  · exact hasWeightD_V_Dm α (wt_fAfC_Dm α hv0) _ _
      (by intro j; fin_cases j <;> norm_num [sgnD, shiftD])

include hv0 in
theorem hasWeightD_uA_Dm :
    HasWeightD α (shiftD (fun _ => (0 : K)) (fun _ => true)) (uA_Dm α • v) := by
  rw [uA_smul_Dm]
  refine HasWeightD.sub' α (HasWeightD.smul' α ?_ _) (HasWeightD.smul' α ?_ _)
  · exact hasWeightD_V_Dm α (wt_fCfA_Dm α hv0) _ _
      (by intro j; fin_cases j <;> norm_num [sgnD, shiftD])
  · exact hasWeightD_V_Dm α (wt_fBfA_Dm α hv0) _ _
      (by intro j; fin_cases j <;> norm_num [sgnD, shiftD])

end Singular

/-! ### Annihilated by `e_A`, `e_B`, `e_C`, hence by `n⁺` -/

/-- A vector annihilated by the three simple root vectors is annihilated by `n⁺`. -/
theorem primDm_of_simple [CharZero K] (h0 : cD K α 0 ≠ 0) (h1 : cD K α 1 ≠ 0) (h2 : cD K α 2 ≠ 0) {X : M}
    (hA : genD α (.V ![false, true, true]) • X = 0) (hB : genD α (.V ![true, false, true]) • X = 0) (hC : genD α (.V ![true, true, false]) • X = 0) : IsPrimitiveDm α X := by
  have two : (-2 : K) ≠ 0 := neg_ne_zero.mpr two_ne_zero
  have hE0 : genD α (.E 0) • X = 0 := by
    have h := vv_gen_Dm α (bD_eB_eC_Dm α) X
    rw [hC, hB, smul_zero, smul_zero, neg_zero, zero_add] at h
    exact eq_zero_of_smul_Dm (mul_ne_zero two h0) h.symm
  have hE1 : genD α (.E 1) • X = 0 := by
    have h := vv_gen_Dm α (bD_eA_eC_Dm α) X
    rw [hC, hA, smul_zero, smul_zero, neg_zero, zero_add] at h
    exact eq_zero_of_smul_Dm (mul_ne_zero two h1) h.symm
  have hE2 : genD α (.E 2) • X = 0 := by
    have h := vv_gen_Dm α (bD_eA_eB_Dm α) X
    rw [hB, hA, smul_zero, smul_zero, neg_zero, zero_add] at h
    exact eq_zero_of_smul_Dm (mul_ne_zero two h2) h.symm
  have hT : genD α (.V ![true, true, true]) • X = 0 := by
    have h := kill_update α (i := 0) (p := ![false, true, true]) rfl hE0 hA
    rwa [upd_Dm_2] at h
  intro g hg
  cases g with
  | E i => fin_cases i <;> assumption
  | F i => exact False.elim hg
  | H i => exact False.elim hg
  | V p =>
    have hg' : (p 0 = true ∧ p 1 = true) ∨ (p 0 = true ∧ p 2 = true) ∨ (p 1 = true ∧ p 2 = true) :=
      hg
    rw [vec3_eq p]
    revert hg'
    cases p 0 <;> cases p 1 <;> cases p 2 <;> intro hg' <;>
      first | assumption | (simp at hg')

/-! ### The odd reflection at `e_A` -/

section Reflection

variable {w : M} (hw : IsPrimitiveD α w)

include hw in
theorem isPrimitiveDm_eA_Dm [CharZero K] : IsPrimitiveDm α (genD α (.V ![false, true, true]) • w) := by
  intro g hg
  cases g with
  | E i =>
    fin_cases i
    · have h := E_V_false α hw (i := 0) (t := ![false, true, true]) rfl
      rw [upd_Dm_2, hw (.V ![true, true, true]) rfl] at h
      exact h
    · exact E_V_true α hw (i := 1) (t := ![false, true, true]) rfl
    · exact E_V_true α hw (i := 2) (t := ![false, true, true]) rfl
  | F i => exact False.elim hg
  | H i => exact False.elim hg
  | V p =>
    have hg' : (p 0 = true ∧ p 1 = true) ∨ (p 0 = true ∧ p 2 = true) ∨ (p 1 = true ∧ p 2 = true) :=
      hg
    have hT : genD α (.V ![true, true, true]) • genD α (.V ![false, true, true]) • w = 0 := by
      rw [vv_zero_Dm α (bD_vT_eA_Dm α), hw (.V ![true, true, true]) rfl, smul_zero, neg_zero]
    have hB : genD α (.V ![true, false, true]) • genD α (.V ![false, true, true]) • w = 0 := by
      rw [vv_gen_Dm α (bD_eB_eA_Dm α), hw (.V ![true, false, true]) rfl, hw (.E 2) trivial, smul_zero, smul_zero,
        neg_zero, zero_add]
    have hC : genD α (.V ![true, true, false]) • genD α (.V ![false, true, true]) • w = 0 := by
      rw [vv_gen_Dm α (bD_eC_eA_Dm α), hw (.V ![true, true, false]) rfl, hw (.E 1) trivial, smul_zero, smul_zero,
        neg_zero, zero_add]
    have hA : genD α (.V ![false, true, true]) • genD α (.V ![false, true, true]) • w = 0 := by
      have h := smul_V_V α w ![false, true, true] ![false, true, true]
      rw [bD_eA_eA_Dm, zero_smul, add_zero, ← add_eq_zero_iff_eq_neg, ← two_smul K] at h
      exact eq_zero_of_smul_Dm two_ne_zero h
    rw [vec3_eq p]
    revert hg'
    cases p 0 <;> cases p 1 <;> cases p 2 <;> intro hg' <;>
      first | assumption | (simp at hg')

theorem hasWeightD_eA_Dm (hwt : HasWeightD α ![1, -1, -1] w) :
    HasWeightD α (fun _ => 0) (genD α (.V ![false, true, true]) • w) :=
  hasWeightD_V_Dm α hwt _ _ (by intro j; fin_cases j <;> norm_num [sgnD])

include hw in
theorem fA_eA_Dm (hwt : HasWeightD α ![1, -1, -1] w) : genD α (.V ![true, false, false]) • genD α (.V ![false, true, true]) • w = 0 := by
  rw [vv_H_Dm α (bD_fA_eA_Dm α) hwt, hw (.V ![true, false, false]) rfl, smul_zero, neg_zero, zero_add]
  simp only [cD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  module

include hw in
/-- `u_A e_A w = 0`. -/
theorem uA_eA_Dm (hwt : HasWeightD α ![1, -1, -1] w) : uA_Dm α • genD α (.V ![false, true, true]) • w = 0 := by
  rw [uA_smul_Dm, fA_eA_Dm α hw hwt]
  simp only [smul_zero, sub_self]

include hw in
/-- `u_C e_A w = 2 c_1 c_2 ℓ w`. -/
theorem uC_eA_Dm (hwt : HasWeightD α ![1, -1, -1] w) :
    uC_Dm α • genD α (.V ![false, true, true]) • w = (2 * cD K α 1 * cD K α 2) • lowDm α • w := by
  have g2 := vv_gen_Dm α (bD_fA_fC_Dm α) (genD α (.V ![false, true, true]) • w)
  have g3 := vv_gen_Dm α (bD_fA_fB_Dm α) (genD α (.V ![false, false, true]) • genD α (.V ![false, true, true]) • w)
  have g4 := F_V_t_Dm α w (i := 1) (t := ![false, true, true]) rfl
  have g5 := F_V_t_Dm α (genD α (.V ![false, true, true]) • w) (i := 2) (t := ![false, false, true]) rfl
  have g6 := F_V_t_Dm α w (i := 2) (t := ![false, true, true]) rfl
  have g7 := vv_gen_Dm α (bD_fB_fC_Dm α) w
  rw [upd_Dm_9] at g4
  rw [upd_Dm_10] at g5
  rw [upd_Dm_11] at g6
  rw [uC_smul_Dm, g3, g2, fA_eA_Dm α hw hwt, g4, g5, g6]
  simp only [smul_zero, neg_zero, zero_add, smul_neg, smul_add, genD_smul_comm_K]
  rw [g7, lowDm_smul]
  fin_Dm
  generalize genD α (.V ![false, true, false]) • genD α (.V ![false, true, true]) • genD α (.F 1) • w = A0
  generalize genD α (.V ![false, false, true]) • genD α (.V ![false, true, true]) • genD α (.F 2) • w = A1
  generalize genD α (.F 0) • w = A2
  generalize genD α (.V ![false, false, false]) • genD α (.V ![false, true, true]) • w = A3
  generalize genD α (.V ![false, false, true]) • genD α (.V ![false, true, false]) • w = A4
  module

include hw in
/-- `E_0 ℓ w = (c_0 λ_0 - c_1 λ_1 - c_2 λ_2) w`. -/
theorem E0_low_Dm {lam : Fin 3 → K} (hwt : HasWeightD α lam w) :
    genD α (.E 0) • lowDm α • w = (cD K α 0 * lam 0 - cD K α 1 * lam 1 - cD K α 2 * lam 2) • w := by
  have hE0 : genD α (.E 0) • w = 0 := hw (.E 0) trivial
  have j1 := E_V_f_Dm α (genD α (.V ![false, true, true]) • genD α (.F 1) • w) (i := 0) (t := ![false, true, false]) rfl
  have j2 := E_V_f_Dm α (genD α (.F 1) • w) (i := 0) (t := ![false, true, true]) rfl
  have j3 : genD α (.E 0) • genD α (.F 1) • w = 0 := by
    rw [E_F_ne α (by decide : (0 : Fin 3) ≠ 1), hE0, smul_zero]
  have j4 := V_F_t_Dm α w (i := 1) (t := ![true, true, true]) rfl
  have j5 := vv_gen_Dm α (bD_eC_eA_Dm α) (genD α (.F 1) • w)
  have j6 := V_F_t_Dm α w (i := 1) (t := ![true, true, false]) rfl
  have j7 := E_F_w α hw hwt 1
  have j8 := E_V_f_Dm α (genD α (.V ![false, true, true]) • genD α (.F 2) • w) (i := 0) (t := ![false, false, true]) rfl
  have j9 := E_V_f_Dm α (genD α (.F 2) • w) (i := 0) (t := ![false, true, true]) rfl
  have j10 : genD α (.E 0) • genD α (.F 2) • w = 0 := by
    rw [E_F_ne α (by decide : (0 : Fin 3) ≠ 2), hE0, smul_zero]
  have j11 := V_F_t_Dm α w (i := 2) (t := ![true, true, true]) rfl
  have j12 := vv_gen_Dm α (bD_eB_eA_Dm α) (genD α (.F 2) • w)
  have j13 := V_F_t_Dm α w (i := 2) (t := ![true, false, true]) rfl
  have j14 := E_F_w α hw hwt 2
  have j15 := E_F_w α hw hwt 0
  have j16 := E_V_f_Dm α (genD α (.V ![false, true, true]) • w) (i := 0) (t := ![false, false, false]) rfl
  have j17 := E_V_f_Dm α w (i := 0) (t := ![false, true, true]) rfl
  have j18 := vv_H_Dm α (bD_fA_eA_Dm α) hwt
  rw [upd_Dm_1] at j1
  rw [upd_Dm_2] at j2 j9 j17
  rw [upd_Dm_5] at j4
  rw [upd_Dm_7] at j6
  rw [upd_Dm_3] at j8
  rw [upd_Dm_6] at j11
  rw [upd_Dm_8] at j13
  rw [upd_Dm_4] at j16
  rw [hw (.V ![true, true, true]) rfl, hw (.V ![true, false, true]) rfl, smul_zero, sub_zero] at j4
  rw [hw (.V ![true, true, false]) rfl, hw (.V ![true, false, false]) rfl, smul_zero, sub_zero] at j6
  rw [hw (.V ![true, true, true]) rfl, hw (.V ![true, true, false]) rfl, smul_zero, sub_zero] at j11
  rw [hw (.V ![true, false, true]) rfl, hw (.V ![true, false, false]) rfl, smul_zero, sub_zero] at j13
  rw [hE0, hw (.V ![true, true, true]) rfl, smul_zero, add_zero] at j17
  rw [hw (.V ![true, false, false]) rfl, smul_zero, neg_zero, zero_add] at j18
  rw [lowDm_smul, smul_add, smul_add, smul_add, genD_smul_comm_K, j1, j2, j3, j5, j6, j7, j8, j9,
    j10, j12, j13, j14, j15, j16, j17, j18]
  rw [j4, j11]
  fin_Dm
  module

end Reflection

end Module

end OddSingularVector
