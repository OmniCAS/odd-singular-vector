/-
Odd reflections between the Borel subalgebra of `D(2,1;α)` with three odd simple roots
(`Defs/D21Mixed.lean`) and the Borel subalgebras `k` with one odd simple root (`Defs/D21Borel.lean`).

Notation: `f_k = V(sfDm k)` (`true` exactly at `k`), `e_k = V(seDm k)` (`false` exactly at `k`), and
`h_k(μ) = ∑_j c_j μ_j - 2 c_k μ_k` (`hDm`), the scalar by which `[e_k, f_k]` acts on vectors of weight `μ`.

* `ef_Dm`: `e_k f_k X = -f_k e_k X + h_k(ν) X`; `ef_ne_Dm`: `e_i f_j = -f_j e_i` for `i ≠ j`.
* `isPrimitiveDk_f_Dm`: if `X` is annihilated by `n⁺` (three odd simple roots), then `f_k X` is annihilated
  by the positive generators of the Borel subalgebra `k`; `isPrimitiveDm_e_Dm`: conversely for `e_k Y`.
* `phiRDm : M_k(λ') → M(λ)`, `v' ↦ f_k v`, and `psiRDm : M(λ) → M_k(λ')`, `v ↦ e_k v'`, with
  `λ' = λ - α_k` (`lamFDm`); both composites are `h_k(λ)` times the identity (`psi_phi_Dm`, `phi_psi_Dm`).
* `off_refl_Dm`, `line_refl_Dm`: the vectors of weight `λ - β` annihilated by `n⁺` when
  `h_k(λ) ≠ 0` and `h_k(λ - β) ≠ 0` for some `k`: none off the hyperplane, a line on it (the Borel
  subalgebra `k` results of `D21/BorelMain.lean`).
-/
import OddSingularVector.D21Mixed.Main

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] (α : K)

/-! ### Notation -/

/-- The signs of `f_k`: `true` exactly at `k`. -/
def sfDm (k : Fin 3) : Fin 3 → Bool := fun j => decide (j = k)

/-- The signs of `e_k`: `false` exactly at `k`. -/
def seDm (k : Fin 3) : Fin 3 → Bool := fun j => !decide (j = k)

theorem sfDm_0 : sfDm 0 = ![true, false, false] := by decide
theorem sfDm_1 : sfDm 1 = ![false, true, false] := by decide
theorem sfDm_2 : sfDm 2 = ![false, false, true] := by decide
theorem seDm_0 : seDm 0 = ![false, true, true] := by decide
theorem seDm_1 : seDm 1 = ![true, false, true] := by decide
theorem seDm_2 : seDm 2 = ![true, true, false] := by decide

theorem sfDm_self (k : Fin 3) : sfDm k k = true := by simp [sfDm]

theorem seDm_apply_ne {j k : Fin 3} (h : j ≠ k) : seDm j k = true := by simp [seDm, Ne.symm h]

theorem sgnD_true : sgnD K true = 1 := rfl

theorem sgnD_false : sgnD K false = -1 := rfl

/-- At least two of the signs are `true`. -/
def posBDm (s : Fin 3 → Bool) : Bool := (s 0 && s 1) || (s 0 && s 2) || (s 1 && s 2)

theorem isPosDm_V {s : Fin 3 → Bool} (h : posBDm s = true) : IsPosDm (.V s) := by
  show (s 0 = true ∧ s 1 = true) ∨ (s 0 = true ∧ s 2 = true) ∨ (s 1 = true ∧ s 2 = true)
  revert h
  unfold posBDm
  cases s 0 <;> cases s 1 <;> cases s 2 <;> simp

theorem isPosDm_se (j : Fin 3) : IsPosDm (.V (seDm j)) :=
  isPosDm_V (by fin_cases j <;> rfl)

theorem upd_sf_posB : ∀ k i : Fin 3, sfDm k i = false →
    posBDm (Function.update (sfDm k) i true) = true := by decide

theorem cases_sk_Dm : ∀ (k : Fin 3) (s : Fin 3 → Bool), s k = true →
    s = sfDm k ∨ s = seDm (k + 1) ∨ s = seDm (k + 2) ∨ s = ![true, true, true] := by
  decide +kernel

theorem succ_ne_Dm (k : Fin 3) : k + 1 ≠ k := by fin_cases k <;> decide

theorem succ2_ne_Dm (k : Fin 3) : k + 2 ≠ k := by fin_cases k <;> decide

/-- `h_k(μ) = ∑_j c_j μ_j - 2 c_k μ_k`. -/
def hDm (k : Fin 3) (mu : Fin 3 → K) : K := ∑ j, cD K α j * mu j - 2 * cD K α k * mu k

theorem cD_sum_Dm : cD K α 0 + cD K α 1 + cD K α 2 = 0 := by
  simp only [cD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem cD_ne_Dm [CharZero K] {α : K} (hα0 : α ≠ 0) (hα1 : α ≠ -1) (k : Fin 3) : cD K α k ≠ 0 := by
  fin_cases k
  · exact cD0_ne_Dm hα1
  · exact cD1_ne_Dm
  · exact cD2_ne_Dm hα0

/-- `λ - α_k`: the highest weight for the Borel subalgebra `k` after the odd reflection. -/
def lamFDm (lam : Fin 3 → K) (k : Fin 3) : Fin 3 → K := fun i => lam i + sgnD K (sfDm k i)

theorem lamFDm_seDm (lam : Fin 3 → K) (k j : Fin 3) :
    lam j = lamFDm lam k j + sgnD K (seDm k j) := by
  by_cases h : j = k <;> simp [lamFDm, sfDm, seDm, sgnD, h]

theorem shiftD_lamFDm (lam : Fin 3 → K) (k : Fin 3) :
    shiftD (lamFDm lam k) (fun _ => true) = lamFDm (shiftD lam (fun _ => true)) k := by
  funext i
  simp only [shiftD, lamFDm]
  ring

theorem hDm_lamF (lam : Fin 3 → K) (k : Fin 3) : hDm α k (lamFDm lam k) = hDm α k lam := by
  have hs := cD_sum_Dm α
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  all_goals
    simp only [hDm, lamFDm, Fin.sum_univ_three, sfDm_0, sfDm_1, sfDm_2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sgnD_true,
      sgnD_false]
    linear_combination -hs

theorem hDm_shift (lam : Fin 3 → K) (k : Fin 3) :
    hDm α k (shiftD lam (fun _ => true)) = hDm α k lam + 2 * cD K α k := by
  have hs := cD_sum_Dm α
  simp only [hDm, shiftD, Fin.sum_univ_three, sgnD_true]
  linear_combination -hs

theorem sum_hDm (lam : Fin 3 → K) :
    hDm α 0 lam + hDm α 1 lam + hDm α 2 lam = ∑ j, cD K α j * lam j := by
  simp only [hDm, Fin.sum_univ_three]
  ring

theorem atypDm_sum (lam : Fin 3 → K) :
    AtypicalDm α lam (fun _ => true) ↔ ∑ j, cD K α j * lam j = 0 := by
  simp only [AtypicalDm, sgnD_true, mul_one]

theorem hDm_atyp {lam : Fin 3 → K} (h : AtypicalDm α lam (fun _ => true)) (k : Fin 3) :
    hDm α k lam = -2 * cD K α k * lam k := by
  rw [atypDm_sum] at h
  simp only [hDm, h]
  ring

theorem atypDk_lamF (lam : Fin 3 → K) (k : Fin 3) :
    AtypicalDk α k (lamFDm lam k) (fun _ => true) ↔ AtypicalDm α lam (fun _ => true) := by
  have e : ∀ i, lamFDm lam k i + rhoDk K k i = lam i := by
    intro i
    by_cases h : i = k <;> simp [lamFDm, rhoDk, sfDm, sgnD, h]
  simp only [AtypicalDk, AtypicalDm, e]

/-! ### Brackets -/

section Brackets

theorem bD_vT_fA_Dm : bD α (.V ![true, true, true]) (.V ![true, false, false]) = (2 * cD K α 0) • genD α (.E 0) := by
  bdvv_Dm

theorem bD_vT_fB_Dm : bD α (.V ![true, true, true]) (.V ![false, true, false]) = (2 * cD K α 1) • genD α (.E 1) := by
  bdvv_Dm

theorem bD_vT_fC_Dm : bD α (.V ![true, true, true]) (.V ![false, false, true]) = (2 * cD K α 2) • genD α (.E 2) := by
  bdvv_Dm

theorem bD_fA_fA_Dm : bD α (.V ![true, false, false]) (.V ![true, false, false]) = 0 := by bdvv_Dm

theorem bD_fB_fB_Dm : bD α (.V ![false, true, false]) (.V ![false, true, false]) = 0 := by bdvv_Dm

theorem bD_fC_fC_Dm : bD α (.V ![false, false, true]) (.V ![false, false, true]) = 0 := by bdvv_Dm

theorem bD_eB_eB_Dm : bD α (.V ![true, false, true]) (.V ![true, false, true]) = 0 := by bdvv_Dm

theorem bD_eC_eC_Dm : bD α (.V ![true, true, false]) (.V ![true, true, false]) = 0 := by bdvv_Dm

theorem bD_eC_eB_Dm : bD α (.V ![true, true, false]) (.V ![true, false, true]) = (-2 * cD K α 0) • genD α (.E 0) := by
  bdvv_Dm

end Brackets

/-! ### Moving `e_i` past `f_j` -/

section Module

variable {M : Type v} [AddCommGroup M] [Module (UD α) M] [Module K M] [IsScalarTower K (UD α) M]

theorem ef_Dm (k : Fin 3) {ν : Fin 3 → K} {X : M} (hX : HasWeightD α ν X) :
    genD α (.V (seDm k)) • genD α (.V (sfDm k)) • X = -(genD α (.V (sfDm k)) • genD α (.V (seDm k)) • X) + hDm α k ν • X := by
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · rw [seDm_0, sfDm_0, vv_H_Dm α (bD_eA_fA_Dm α) hX]
    congr 2
    simp only [hDm, Fin.sum_univ_three]
    ring
  · rw [seDm_1, sfDm_1, vv_H_Dm α (bD_eB_fB_Dm α) hX]
    congr 2
    simp only [hDm, Fin.sum_univ_three]
    ring
  · rw [seDm_2, sfDm_2, vv_H_Dm α (bD_eC_fC_Dm α) hX]
    congr 2
    simp only [hDm, Fin.sum_univ_three]
    ring

theorem fe_Dm (k : Fin 3) {ν : Fin 3 → K} {X : M} (hX : HasWeightD α ν X) :
    genD α (.V (sfDm k)) • genD α (.V (seDm k)) • X = -(genD α (.V (seDm k)) • genD α (.V (sfDm k)) • X) + hDm α k ν • X := by
  rw [ef_Dm α k hX, neg_add, neg_neg, neg_add_cancel_right]

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem ef_ne_Dm {i j : Fin 3} (h : i ≠ j) (X : M) :
    genD α (.V (seDm i)) • genD α (.V (sfDm j)) • X = -(genD α (.V (sfDm j)) • genD α (.V (seDm i)) • X) := by
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  all_goals simp only [seDm_0, seDm_1, seDm_2, sfDm_0, sfDm_1, sfDm_2]
  · exact absurd rfl h
  · exact vv_zero_Dm α (bD_eA_fB_Dm α) X
  · exact vv_zero_Dm α (bD_eA_fC_Dm α) X
  · exact vv_zero_Dm α (bD_eB_fA_Dm α) X
  · exact absurd rfl h
  · exact vv_zero_Dm α (bD_eB_fC_Dm α) X
  · exact vv_zero_Dm α (bD_eC_fA_Dm α) X
  · exact vv_zero_Dm α (bD_eC_fB_Dm α) X
  · exact absurd rfl h

theorem ff_self_Dm [CharZero K] (k : Fin 3) (X : M) : genD α (.V (sfDm k)) • genD α (.V (sfDm k)) • X = 0 := by
  have hb : bD α (.V (sfDm k)) (.V (sfDm k)) = 0 := by
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · rw [sfDm_0]; exact bD_fA_fA_Dm α
    · rw [sfDm_1]; exact bD_fB_fB_Dm α
    · rw [sfDm_2]; exact bD_fC_fC_Dm α
  have h := vv_zero_Dm α hb X
  rw [← add_eq_zero_iff_eq_neg, ← two_smul K] at h
  exact eq_zero_of_smul_Dm two_ne_zero h

theorem ee_self_Dm [CharZero K] (k : Fin 3) (X : M) : genD α (.V (seDm k)) • genD α (.V (seDm k)) • X = 0 := by
  have hb : bD α (.V (seDm k)) (.V (seDm k)) = 0 := by
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · rw [seDm_0]; exact bD_eA_eA_Dm α
    · rw [seDm_1]; exact bD_eB_eB_Dm α
    · rw [seDm_2]; exact bD_eC_eC_Dm α
  have h := vv_zero_Dm α hb X
  rw [← add_eq_zero_iff_eq_neg, ← two_smul K] at h
  exact eq_zero_of_smul_Dm two_ne_zero h

theorem vT_f_Dm (k : Fin 3) (X : M) :
    genD α (.V ![true, true, true]) • genD α (.V (sfDm k)) • X = -(genD α (.V (sfDm k)) • genD α (.V ![true, true, true]) • X) + (2 * cD K α k) • genD α (.E k) • X := by
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · rw [sfDm_0]; exact vv_gen_Dm α (bD_vT_fA_Dm α) X
  · rw [sfDm_1]; exact vv_gen_Dm α (bD_vT_fB_Dm α) X
  · rw [sfDm_2]; exact vv_gen_Dm α (bD_vT_fC_Dm α) X

theorem ee_ne_E_Dm {j k : Fin 3} (h : j ≠ k) {Y : M} (hE : ∀ i, genD α (.E i) • Y = 0) :
    genD α (.V (seDm j)) • genD α (.V (seDm k)) • Y = -(genD α (.V (seDm k)) • genD α (.V (seDm j)) • Y) := by
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  all_goals obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  all_goals simp only [seDm_0, seDm_1, seDm_2]
  · exact absurd rfl h
  · rw [vv_gen_Dm α (bD_eA_eB_Dm α) Y, hE, smul_zero, add_zero]
  · rw [vv_gen_Dm α (bD_eA_eC_Dm α) Y, hE, smul_zero, add_zero]
  · rw [vv_gen_Dm α (bD_eB_eA_Dm α) Y, hE, smul_zero, add_zero]
  · exact absurd rfl h
  · rw [vv_gen_Dm α (bD_eB_eC_Dm α) Y, hE, smul_zero, add_zero]
  · rw [vv_gen_Dm α (bD_eC_eA_Dm α) Y, hE, smul_zero, add_zero]
  · rw [vv_gen_Dm α (bD_eC_eB_Dm α) Y, hE, smul_zero, add_zero]
  · exact absurd rfl h

/-! ### The odd reflections of primitive vectors -/

/-- `f_k X` is annihilated by the positive generators of the Borel subalgebra `k`. -/
theorem isPrimitiveDk_f_Dm [CharZero K] (k : Fin 3) {X : M} (hX : IsPrimitiveDm α X) :
    IsPrimitiveDk α k (genD α (.V (sfDm k)) • X) := by
  intro g hg
  cases g with
  | E i =>
    rw [smul_E_Vx α X i (sfDm k), hX (.E i) trivial, smul_zero, zero_add]
    split_ifs with h
    · rfl
    · exact hX _ (isPosDm_V (upd_sf_posB k i (by simpa using h)))
  | F i => exact False.elim hg
  | H i => exact False.elim hg
  | V s =>
    have hs : s k = true := hg
    rcases cases_sk_Dm k s hs with rfl | rfl | rfl | rfl
    · exact ff_self_Dm α k X
    · rw [ef_ne_Dm α (succ_ne_Dm k) X, hX _ (isPosDm_se _), smul_zero, neg_zero]
    · rw [ef_ne_Dm α (succ2_ne_Dm k) X, hX _ (isPosDm_se _), smul_zero, neg_zero]
    · rw [vT_f_Dm α k X, hX (.V ![true, true, true]) (isPosDm_V rfl), hX (.E k) trivial, smul_zero, smul_zero, neg_zero,
        zero_add]

/-- `e_k Y` is annihilated by `n⁺` of the Borel subalgebra with three odd simple roots. -/
theorem isPrimitiveDm_e_Dm [CharZero K] (hα0 : α ≠ 0) (hα1 : α ≠ -1) (k : Fin 3) {Y : M}
    (hY : IsPrimitiveDk α k Y) : IsPrimitiveDm α (genD α (.V (seDm k)) • Y) := by
  have hE : ∀ i, genD α (.E i) • Y = 0 := fun i => hY (.E i) trivial
  have key : ∀ j, genD α (.V (seDm j)) • genD α (.V (seDm k)) • Y = 0 := by
    intro j
    by_cases h : j = k
    · subst h
      exact ee_self_Dm α j Y
    · rw [ee_ne_E_Dm α h hE, hY (.V (seDm j)) (seDm_apply_ne h), smul_zero, neg_zero]
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  rw [seDm_0] at k0
  rw [seDm_1] at k1
  rw [seDm_2] at k2
  exact primDm_of_simple α (cD0_ne_Dm hα1) cD1_ne_Dm (cD2_ne_Dm hα0) k0 k1 k2

end Module

/-! ### The maps between the Verma modules -/

section Maps

variable [CharZero K] (hα0 : α ≠ 0) (hα1 : α ≠ -1) (k : Fin 3) (lam : Fin 3 → K)

theorem hasWeightD_f_hwvDm : HasWeightD α (lamFDm lam k) (genD α (.V (sfDm k)) • hwvDm α lam) :=
  hasWeightD_V_Dm α (hasWeightD_hwvDm α lam) _ _ (fun _ => rfl)

theorem hasWeightD_e_hwvDk : HasWeightD α lam (genD α (.V (seDm k)) • hwvDk α k (lamFDm lam k)) :=
  hasWeightD_V_Dm α (hasWeightD_hwvDk α k _) _ _ (lamFDm_seDm lam k)

/-- `φ_k : M_k(λ - α_k) → M(λ)`, `v' ↦ f_k v`. -/
noncomputable def phiRDm : VermaDk α k (lamFDm lam k) →ₗ[UD α] VermaDm α lam :=
  vermaLiftDk (lamFDm lam k) _ (isPrimitiveDk_f_Dm α k (isPrimitiveDm_hwvDm α lam))
    (hasWeightD_f_hwvDm α k lam)

/-- `ψ_k : M(λ) → M_k(λ - α_k)`, `v ↦ e_k v'`. -/
noncomputable def psiRDm : VermaDm α lam →ₗ[UD α] VermaDk α k (lamFDm lam k) :=
  vermaDmLift α lam _ (isPrimitiveDm_e_Dm α hα0 hα1 k (isPrimitiveDk_hwvDk α k _))
    (hasWeightD_e_hwvDk α k lam)

theorem phiRDm_hwv : phiRDm α k lam (hwvDk α k (lamFDm lam k)) = genD α (.V (sfDm k)) • hwvDm α lam :=
  vermaLiftDk_hwvDk _ _ _ _

theorem psiRDm_hwv : psiRDm α hα0 hα1 k lam (hwvDm α lam) = genD α (.V (seDm k)) • hwvDk α k (lamFDm lam k) :=
  vermaDmLift_hwvDm α _ _ _ _

theorem psi_phi_Dm (y : VermaDk α k (lamFDm lam k)) :
    psiRDm α hα0 hα1 k lam (phiRDm α k lam y) = hDm α k lam • y := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← smul_hwvDk, map_smul, map_smul, phiRDm_hwv, map_smul, psiRDm_hwv,
    fe_Dm α k (hasWeightD_hwvDk α k _), isPrimitiveDk_hwvDk α k _ (.V (sfDm k)) (sfDm_self k), smul_zero,
    neg_zero, zero_add, hDm_lamF, genD_smul_comm_K]

theorem phi_psi_Dm (x : VermaDm α lam) :
    phiRDm α k lam (psiRDm α hα0 hα1 k lam x) = hDm α k lam • x := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← smul_hwvDm, map_smul, map_smul, psiRDm_hwv, map_smul, phiRDm_hwv,
    ef_Dm α k (hasWeightD_hwvDm α lam), isPrimitiveDm_hwvDm α lam _ (isPosDm_se k), smul_zero,
    neg_zero, zero_add, genD_smul_comm_K]

omit [CharZero K] in
theorem hasWeightD_fw_Dm {w : VermaDm α lam} (hwt : HasWeightD α (shiftD lam (fun _ => true)) w) :
    HasWeightD α (shiftD (lamFDm lam k) (fun _ => true)) (genD α (.V (sfDm k)) • w) :=
  hasWeightD_V_Dm α hwt _ _ (fun j => by simp only [shiftD, lamFDm]; ring)

include hα0 hα1 in
/-- Off the hyperplane, when `h_k(λ) ≠ 0` and `h_k(λ - β) ≠ 0`: no vector of weight `λ - β` is
annihilated by `n⁺`, except `0`. -/
theorem off_refl_Dm (hlam : ¬ AtypicalDm α lam (fun _ => true)) (h1 : hDm α k lam ≠ 0)
    (h2 : hDm α k (shiftD lam (fun _ => true)) ≠ 0) (w : VermaDm α lam) (hw : IsPrimitiveDm α w)
    (hwt : HasWeightD α (shiftD lam (fun _ => true)) w) : w = 0 := by
  have hXP := isPrimitiveDk_f_Dm α k hw
  have hXW := hasWeightD_fw_Dm α k lam hwt
  have hψ : psiRDm α hα0 hα1 k lam (genD α (.V (sfDm k)) • w) = 0 := by
    refine d21k_off_all α k (s := fun _ => true) rfl (lamFDm lam k)
      (by rwa [atypDk_lamF]) _ ?_ ?_
    · intro g hg
      rw [← map_smul, hXP g hg, map_zero]
    · intro i
      rw [← map_smul, hXW i, map_smul]
  have hX : genD α (.V (sfDm k)) • w = 0 := by
    have e := phi_psi_Dm α hα0 hα1 k lam (genD α (.V (sfDm k)) • w)
    rw [hψ, map_zero] at e
    exact eq_zero_of_smul_Dm h1 e.symm
  have e := ef_Dm α k hwt
  rw [hX, smul_zero, hw _ (isPosDm_se k), smul_zero, neg_zero, zero_add] at e
  exact eq_zero_of_smul_Dm h2 e.symm

include hα0 hα1 in
/-- On the hyperplane, when `h_k(λ) ≠ 0` and `h_k(λ - β) ≠ 0`: the vectors of weight `λ - β`
annihilated by `n⁺` form a line, spanned by `e_k φ_k(W_k v')`. -/
theorem line_refl_Dm (hlam : AtypicalDm α lam (fun _ => true)) (h1 : hDm α k lam ≠ 0)
    (h2 : hDm α k (shiftD lam (fun _ => true)) ≠ 0) :
    ∃ w₀ : VermaDm α lam, w₀ ≠ 0 ∧ IsPrimitiveDm α w₀ ∧
      HasWeightD α (shiftD lam (fun _ => true)) w₀ ∧
      ∀ w : VermaDm α lam, IsPrimitiveDm α w → HasWeightD α (shiftD lam (fun _ => true)) w →
        ∃ c : K, w = algebraMap K (UD α) c • w₀ := by
  have hat : AtypicalDk α k (lamFDm lam k) (fun _ => true) := (atypDk_lamF α lam k).mpr hlam
  have hWP := d21k_primitive_all α k (s := fun _ => true) rfl (lamFDm lam k) hat
  have hWW := WDk_weight α k (hasWeightD_hwvDk α k (lamFDm lam k)) (fun _ => true)
  have hW0 := d21k_ne_zero_all α k (s := fun _ => true) rfl (lamFDm lam k)
  set W := WDk α k (lamFDm lam k) (fun _ => true) • hwvDk α k (lamFDm lam k) with hWdef
  set φ := phiRDm α k lam with hφ
  have hφP : IsPrimitiveDk α k (φ W) := by
    intro g hg
    rw [← map_smul, hWP g hg, map_zero]
  have hφW : HasWeightD α (shiftD (lamFDm lam k) (fun _ => true)) (φ W) := by
    intro i
    rw [← map_smul, hWW i, map_smul]
  have h2' : hDm α k (shiftD (lamFDm lam k) (fun _ => true)) ≠ 0 := by
    rwa [shiftD_lamFDm, hDm_lamF]
  have hP0 := isPrimitiveDm_e_Dm α hα0 hα1 k hφP
  have hW0' : HasWeightD α (shiftD lam (fun _ => true)) (genD α (.V (seDm k)) • φ W) :=
    hasWeightD_V_Dm α hφW _ _ (fun j => by
      have := lamFDm_seDm lam k j
      simp only [shiftD]
      linear_combination this)
  refine ⟨genD α (.V (seDm k)) • φ W, ?_, hP0, hW0', ?_⟩
  · intro h0
    have hf : genD α (.V (sfDm k)) • φ W = 0 := by
      rw [← map_smul, hWP (.V (sfDm k)) (sfDm_self k), map_zero]
    have e := fe_Dm α k hφW
    rw [h0, smul_zero, hf, smul_zero, neg_zero, zero_add] at e
    have hφ0 : φ W = 0 := eq_zero_of_smul_Dm h2' e.symm
    have e2 := psi_phi_Dm α hα0 hα1 k lam W
    rw [← hφ, hφ0, map_zero] at e2
    exact hW0 (eq_zero_of_smul_Dm h1 e2.symm)
  · intro w hw hwt
    have hXP := isPrimitiveDk_f_Dm α k hw
    have hXW := hasWeightD_fw_Dm α k lam hwt
    obtain ⟨c, hc⟩ := d21k_unique_all α k (s := fun _ => true) rfl (lamFDm lam k)
      (psiRDm α hα0 hα1 k lam (genD α (.V (sfDm k)) • w))
      (fun g hg => by rw [← map_smul, hXP g hg, map_zero])
      (fun i => by rw [← map_smul, hXW i, map_smul])
    have e1 : hDm α k lam • (genD α (.V (sfDm k)) • w) = c • φ W := by
      rw [← phi_psi_Dm α hα0 hα1 k lam, hc, map_smul, algebraMap_smul]
    have e2 := ef_Dm α k hwt
    rw [hw _ (isPosDm_se k), smul_zero, neg_zero, zero_add] at e2
    have hne : hDm α k lam * hDm α k (shiftD lam (fun _ => true)) ≠ 0 := mul_ne_zero h1 h2
    have key : (hDm α k lam * hDm α k (shiftD lam (fun _ => true))) • w = c • (genD α (.V (seDm k)) • φ W) := by
      calc (hDm α k lam * hDm α k (shiftD lam (fun _ => true))) • w
          = hDm α k lam • (hDm α k (shiftD lam (fun _ => true)) • w) := mul_smul _ _ _
        _ = hDm α k lam • (genD α (.V (seDm k)) • genD α (.V (sfDm k)) • w) := by rw [e2]
        _ = genD α (.V (seDm k)) • (hDm α k lam • (genD α (.V (sfDm k)) • w)) :=
          (genD_smul_comm_K α _ _ _).symm
        _ = genD α (.V (seDm k)) • (c • φ W) := by rw [e1]
        _ = c • (genD α (.V (seDm k)) • φ W) := genD_smul_comm_K α _ _ _
    refine ⟨c / (hDm α k lam * hDm α k (shiftD lam (fun _ => true))), ?_⟩
    rw [algebraMap_smul, div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ hne, one_smul]

end Maps

end OddSingularVector
