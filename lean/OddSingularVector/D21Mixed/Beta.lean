/-
For `λ = β` the two vectors `w'_1 = ∑_j (u_1)_j P_j v` and `w'_2 = ∑_j (u_2)_j P_j v` of weight `0`
annihilated by `n⁺` (`D21Mixed/Plane.lean`) are linearly independent (`indepB_Dm`).

The odd reflection at `e_A` gives `θ : M(β) → F`, `v ↦ e_A f₀`, into the Fock model of `D21/Model.lean` with
the highest weight `(2, 0, 0)`. With `f_A e_A f₀ = -2 c_0 f₀` and `2 c_k F_k = f_i f_j + f_j f_i`:
`θ(w'_1) = 2 c_0 c_1 (f_B f_C - f_B F_1 e_A) f₀` and `θ(w'_2) = 2 c_0 c_2 (f_C F_2 e_A - f_C f_B) f₀`
(`img1_Dm`, `img2_Dm`). These lowering elements act on the models independently of the highest weight; at
the highest weight `(2, -1, -1)`, `E_1` then `e_B`, `f_A` detect the first coefficient and `E_2` then `e_C`,
`f_A` the second (`detectB_Dm`).
-/
import OddSingularVector.D21Mixed.Plane

namespace OddSingularVector

universe u v

variable {K : Type u} [Field K] (α : K)

theorem upd_Dm_b1 : Function.update ![false, false, true] 1 true = ![false, true, true] := by decide
theorem upd_Dm_b2 : Function.update ![false, true, false] 2 true = ![false, true, true] := by decide
theorem upd_Dm_b3 : Function.update ![false, true, true] 2 false = ![false, true, false] := by decide
theorem upd_Dm_b4 : Function.update ![false, true, true] 1 false = ![false, false, true] := by decide

section Module

variable {M : Type v} [AddCommGroup M] [Module (UD α) M] [Module K M] [IsScalarTower K (UD α) M]

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem E_V_t_Dm (X : M) {i : Fin 3} {t : Fin 3 → Bool} (ht : t i = true) :
    genD α (.E i) • genD α (.V t) • X = genD α (.V t) • genD α (.E i) • X := by
  rw [smul_E_Vx, if_pos ht, add_zero]

theorem map_XvDm {N : Type v} [AddCommGroup N] [Module (UD α) N] [Module K N]
    [IsScalarTower K (UD α) N] (f : M →ₗ[UD α] N) (x : Fin 6 → K) (X : M) :
    f (XvDm α x X) = XvDm α x (f X) := by
  simp only [XvDm_eq, map_add, LinearMap.map_smul_of_tower, map_smul]

variable {α}

/-- `θ(w'_1)`, for `Y` annihilated by the positive generators of `Defs/D21.lean`, of weight `(2, 0, 0)`. -/
theorem img1_Dm {Y : M} (hYP : IsPrimitiveD α Y) (hYW : HasWeightD α ![2, 0, 0] Y) :
    XvDm α (u1Dm α) (genD α (.V ![false, true, true]) • Y)
      = (2 * cD K α 0 * cD K α 1) •
          (genD α (.V ![false, true, false]) • genD α (.V ![false, false, true]) • Y)
        - (2 * cD K α 0 * cD K α 1) • (genD α (.V ![false, true, false]) • genD α (.F 1) •
          genD α (.V ![false, true, true]) • Y) := by
  have hfA : genD α (.V ![true, false, false]) • genD α (.V ![false, true, true]) • Y
      = (-2 * cD K α 0) • Y := by
    rw [vv_H_Dm α (bD_fA_eA_Dm α) hYW, hYP (.V ![true, false, false]) rfl, smul_zero, neg_zero,
      zero_add]
    congr 1
    simp only [Matrix.cons_val]
    ring
  have hF : genD α (.V ![true, false, false]) • genD α (.V ![false, false, true]) •
      genD α (.V ![false, true, true]) • Y
      = (2 * cD K α 1) • genD α (.F 1) • genD α (.V ![false, true, true]) • Y
        - genD α (.V ![false, false, true]) • genD α (.V ![true, false, false]) •
          genD α (.V ![false, true, true]) • Y := by
    rw [FF1_Dm α, sfDm_0, sfDm_2]
    abel
  rw [XvDm_eq]
  simp only [u1Dm, Matrix.cons_val, zero_smul, zero_add, add_zero, sfDm_0, sfDm_1, sfDm_2]
  rw [hF, hfA]
  simp only [smul_sub, genD_smul_comm_K]
  generalize genD α (.V ![false, true, false]) • genD α (.V ![false, false, true]) • Y = R1
  generalize genD α (.V ![false, true, false]) • genD α (.F 1) • genD α (.V ![false, true, true]) • Y
    = R2
  simp only [cD, Matrix.cons_val]
  module

/-- `θ(w'_2)`. -/
theorem img2_Dm {Y : M} (hYP : IsPrimitiveD α Y) (hYW : HasWeightD α ![2, 0, 0] Y) :
    XvDm α (u2Dm α) (genD α (.V ![false, true, true]) • Y)
      = (2 * cD K α 0 * cD K α 2) • (genD α (.V ![false, false, true]) • genD α (.F 2) •
          genD α (.V ![false, true, true]) • Y)
        - (2 * cD K α 0 * cD K α 2) •
          (genD α (.V ![false, false, true]) • genD α (.V ![false, true, false]) • Y) := by
  have hfA : genD α (.V ![true, false, false]) • genD α (.V ![false, true, true]) • Y
      = (-2 * cD K α 0) • Y := by
    rw [vv_H_Dm α (bD_fA_eA_Dm α) hYW, hYP (.V ![true, false, false]) rfl, smul_zero, neg_zero,
      zero_add]
    congr 1
    simp only [Matrix.cons_val]
    ring
  have hF : genD α (.V ![true, false, false]) • genD α (.V ![false, true, false]) •
      genD α (.V ![false, true, true]) • Y
      = (2 * cD K α 2) • genD α (.F 2) • genD α (.V ![false, true, true]) • Y
        - genD α (.V ![false, true, false]) • genD α (.V ![true, false, false]) •
          genD α (.V ![false, true, true]) • Y := by
    rw [FF2_Dm α, sfDm_0, sfDm_1]
    abel
  rw [XvDm_eq]
  simp only [u2Dm, Matrix.cons_val, zero_smul, zero_add, add_zero, sfDm_0, sfDm_1, sfDm_2]
  rw [hF, hfA]
  simp only [smul_sub, genD_smul_comm_K]
  generalize genD α (.V ![false, false, true]) • genD α (.V ![false, true, false]) • Y = R3
  generalize genD α (.V ![false, false, true]) • genD α (.F 2) • genD α (.V ![false, true, true]) • Y
    = R4
  simp only [cD, Matrix.cons_val]
  module

/-- At the highest weight `(2, -1, -1)`: `E_1`, `E_2`, then `e_B`, `e_C` and `f_A` detect the two
coefficients. -/
theorem detectB_Dm [CharZero K] (hα1 : α ≠ -1) {Y : M} (hYP : IsPrimitiveD α Y)
    (hYW : HasWeightD α ![2, -1, -1] Y) (hY : ∀ c : K, c • Y = 0 → c = 0) (A B : K)
    (h : A • (genD α (.V ![false, true, false]) • genD α (.V ![false, false, true]) • Y
          - genD α (.V ![false, true, false]) • genD α (.F 1) • genD α (.V ![false, true, true]) • Y)
        + B • (genD α (.V ![false, false, true]) • genD α (.F 2) • genD α (.V ![false, true, true]) • Y
          - genD α (.V ![false, false, true]) • genD α (.V ![false, true, false]) • Y) = 0) :
    A = 0 ∧ B = 0 := by
  have hZP := isPrimitiveDm_eA_Dm α hYP
  have hZW : HasWeightD α ![1, 0, 0] (genD α (.V ![false, true, true]) • Y) :=
    hasWeightD_V_Dm α hYW _ _ (by intro j; fin_cases j <;> norm_num [sgnD] <;> (try ring))
  have hE1Y : genD α (.E 1) • Y = 0 := hYP (.E 1) trivial
  have hE2Y : genD α (.E 2) • Y = 0 := hYP (.E 2) trivial
  have hE1Z : genD α (.E 1) • genD α (.V ![false, true, true]) • Y = 0 := by
    rw [E_V_t_Dm α Y (i := 1) (t := ![false, true, true]) rfl, hE1Y, smul_zero]
  have hE2Z : genD α (.E 2) • genD α (.V ![false, true, true]) • Y = 0 := by
    rw [E_V_t_Dm α Y (i := 2) (t := ![false, true, true]) rfl, hE2Y, smul_zero]
  have hAA : genD α (.V ![false, true, true]) • genD α (.V ![false, true, true]) • Y = 0 := by
    have e := ee_self_Dm α 0 Y
    rwa [seDm_0] at e
  have hfA : genD α (.V ![true, false, false]) • genD α (.V ![false, true, true]) • Y
      = (-2 * cD K α 0 - cD K α 1 - cD K α 2) • Y := by
    rw [vv_H_Dm α (bD_fA_eA_Dm α) hYW, hYP (.V ![true, false, false]) rfl, smul_zero, neg_zero,
      zero_add]
    congr 1
    simp only [Matrix.cons_val]
    ring
  have heB : genD α (.V ![true, false, true]) • genD α (.V ![false, true, false]) •
      genD α (.V ![false, true, true]) • Y = cD K α 0 • genD α (.V ![false, true, true]) • Y := by
    rw [vv_H_Dm α (bD_eB_fB_Dm α) hZW, hZP (.V ![true, false, true]) (isPosDm_V rfl), smul_zero,
      neg_zero, zero_add]
    congr 1
    simp only [Matrix.cons_val]
    ring
  have heC : genD α (.V ![true, true, false]) • genD α (.V ![false, false, true]) •
      genD α (.V ![false, true, true]) • Y = cD K α 0 • genD α (.V ![false, true, true]) • Y := by
    rw [vv_H_Dm α (bD_eC_fC_Dm α) hZW, hZP (.V ![true, true, false]) (isPosDm_V rfl), smul_zero,
      neg_zero, zero_add]
    congr 1
    simp only [Matrix.cons_val]
    ring
  have a1 : genD α (.E 1) • genD α (.V ![false, true, false]) • genD α (.V ![false, false, true]) • Y
      = genD α (.V ![false, true, false]) • genD α (.V ![false, true, true]) • Y := by
    rw [E_V_t_Dm α _ (i := 1) (t := ![false, true, false]) rfl,
      E_V_f_Dm α Y (i := 1) (t := ![false, false, true]) rfl, upd_Dm_b1, hE1Y, smul_zero, zero_add]
  have a2 : genD α (.E 1) • genD α (.V ![false, true, false]) • genD α (.F 1) •
      genD α (.V ![false, true, true]) • Y = 0 := by
    rw [E_V_t_Dm α _ (i := 1) (t := ![false, true, false]) rfl, smul_E_F,
      if_pos (rfl : (1 : Fin 3) = 1), hE1Z, smul_zero, zero_add,
      smul_H_V α hYW 1 ![false, true, true]]
    simp [sgnD]
  have a3 : genD α (.E 1) • genD α (.V ![false, false, true]) • genD α (.F 2) •
      genD α (.V ![false, true, true]) • Y
      = -(genD α (.V ![false, true, false]) • genD α (.V ![false, true, true]) • Y) := by
    rw [E_V_f_Dm α _ (i := 1) (t := ![false, false, true]) rfl, upd_Dm_b1,
      E_F_ne α (by decide : (1 : Fin 3) ≠ 2), hE1Z, smul_zero, smul_zero, zero_add,
      V_F_t_Dm α _ (i := 2) (t := ![false, true, true]) rfl, upd_Dm_b3, hAA, smul_zero, zero_sub]
  have a4 : genD α (.E 1) • genD α (.V ![false, false, true]) • genD α (.V ![false, true, false]) • Y
      = -(genD α (.V ![false, true, false]) • genD α (.V ![false, true, true]) • Y) := by
    rw [E_V_f_Dm α _ (i := 1) (t := ![false, false, true]) rfl, upd_Dm_b1,
      E_V_t_Dm α Y (i := 1) (t := ![false, true, false]) rfl, hE1Y, smul_zero, smul_zero, zero_add,
      vv_zero_Dm α (bD_eA_fB_Dm α) Y]
  have b1 : genD α (.E 2) • genD α (.V ![false, true, false]) • genD α (.V ![false, false, true]) • Y
      = -(genD α (.V ![false, false, true]) • genD α (.V ![false, true, true]) • Y) := by
    rw [E_V_f_Dm α _ (i := 2) (t := ![false, true, false]) rfl, upd_Dm_b2,
      E_V_t_Dm α Y (i := 2) (t := ![false, false, true]) rfl, hE2Y, smul_zero, smul_zero, zero_add,
      vv_zero_Dm α (bD_eA_fC_Dm α) Y]
  have b2 : genD α (.E 2) • genD α (.V ![false, true, false]) • genD α (.F 1) •
      genD α (.V ![false, true, true]) • Y
      = -(genD α (.V ![false, false, true]) • genD α (.V ![false, true, true]) • Y) := by
    rw [E_V_f_Dm α _ (i := 2) (t := ![false, true, false]) rfl, upd_Dm_b2,
      E_F_ne α (by decide : (2 : Fin 3) ≠ 1), hE2Z, smul_zero, smul_zero, zero_add,
      V_F_t_Dm α _ (i := 1) (t := ![false, true, true]) rfl, upd_Dm_b4, hAA, smul_zero, zero_sub]
  have b3 : genD α (.E 2) • genD α (.V ![false, false, true]) • genD α (.F 2) •
      genD α (.V ![false, true, true]) • Y = 0 := by
    rw [E_V_t_Dm α _ (i := 2) (t := ![false, false, true]) rfl, smul_E_F,
      if_pos (rfl : (2 : Fin 3) = 2), hE2Z, smul_zero, zero_add,
      smul_H_V α hYW 2 ![false, true, true]]
    simp [sgnD]
  have b4 : genD α (.E 2) • genD α (.V ![false, false, true]) • genD α (.V ![false, true, false]) • Y
      = genD α (.V ![false, false, true]) • genD α (.V ![false, true, true]) • Y := by
    rw [E_V_t_Dm α _ (i := 2) (t := ![false, false, true]) rfl,
      E_V_f_Dm α Y (i := 2) (t := ![false, true, false]) rfl, upd_Dm_b2, hE2Y, smul_zero, zero_add]
  have h1 := congrArg (fun W => genD α (.E 1) • W) h
  simp only [smul_add, smul_sub, smul_zero, genD_smul_comm_K] at h1
  rw [a1, a2, a3, a4] at h1
  have h2 := congrArg (fun W => genD α (.E 2) • W) h
  simp only [smul_add, smul_sub, smul_zero, genD_smul_comm_K] at h2
  rw [b1, b2, b3, b4] at h2
  have hA : A • (genD α (.V ![false, true, false]) • genD α (.V ![false, true, true]) • Y) = 0 := by
    generalize genD α (.V ![false, true, false]) • genD α (.V ![false, true, true]) • Y = R at h1 ⊢
    linear_combination (norm := module) h1
  have hB : B • (genD α (.V ![false, false, true]) • genD α (.V ![false, true, true]) • Y) = 0 := by
    generalize genD α (.V ![false, false, true]) • genD α (.V ![false, true, true]) • Y = S at h2 ⊢
    linear_combination (norm := module) -h2
  have hA2 := congrArg (fun W => genD α (.V ![true, false, false]) • genD α (.V ![true, false, true]) • W) hA
  simp only [smul_zero, genD_smul_comm_K] at hA2
  rw [heB, genD_smul_comm_K α _ (cD K α 0), hfA, smul_smul, smul_smul] at hA2
  have hB2 := congrArg (fun W => genD α (.V ![true, false, false]) • genD α (.V ![true, true, false]) • W) hB
  simp only [smul_zero, genD_smul_comm_K] at hB2
  rw [heC, genD_smul_comm_K α _ (cD K α 0), hfA, smul_smul, smul_smul] at hB2
  have hA3 := hY _ hA2
  have hB3 := hY _ hB2
  simp only [cD, Matrix.cons_val] at hA3 hB3
  have h1α : (1 + α) ≠ 0 := fun e => hα1 (by linear_combination e)
  have hA4 : A * (1 + α) ^ 2 = 0 := by linear_combination -hA3
  have hB4 : B * (1 + α) ^ 2 = 0 := by linear_combination -hB3
  exact ⟨(mul_eq_zero.mp hA4).resolve_right (pow_ne_zero 2 h1α),
    (mul_eq_zero.mp hB4).resolve_right (pow_ne_zero 2 h1α)⟩

end Module

variable {α} [CharZero K]

/-- **For `λ = β`, `w'_1` and `w'_2` are linearly independent.** -/
theorem indepB_Dm (hα0 : α ≠ 0) (hα1 : α ≠ -1) (a b : K)
    (h : a • XvDm α (u1Dm α) (hwvDm α fun _ => (1 : K))
      + b • XvDm α (u2Dm α) (hwvDm α fun _ => (1 : K)) = 0) : a = 0 ∧ b = 0 := by
  have hP := isPrimitiveDm_eA_Dm α (isPrimitiveD_f₀ (fockModelD α) ![2, 0, 0])
  have hW : HasWeightD α (fun _ => (1 : K)) (genD α (.V ![false, true, true]) •
      toF (fockModelD α) ![2, 0, 0] (fockModelD α).f₀) :=
    hasWeightD_V_Dm α (hasWeightD_f₀ (fockModelD α) _) _ _
      (by intro j; fin_cases j <;> norm_num [sgnD] <;> (try ring))
  have e := congrArg (vermaDmLift α (fun _ => (1 : K)) _ hP hW) h
  rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, map_XvDm, map_XvDm,
    vermaDmLift_hwvDm, map_zero,
    img1_Dm (isPrimitiveD_f₀ (fockModelD α) _) (hasWeightD_f₀ (fockModelD α) _),
    img2_Dm (isPrimitiveD_f₀ (fockModelD α) _) (hasWeightD_f₀ (fockModelD α) _)] at e
  have hV : ∀ t : Fin 3 → Bool, t 0 = false → IsLowU (fockModelD α) (genD α (.V t)) :=
    fun _ ht => isLowU_V (fockModelD α) ht
  have hF : ∀ i : Fin 3, IsLowU (fockModelD α) (genD α (.F i)) :=
    fun i => isLowU_F (fockModelD α) i
  have hlow : IsLowU (fockModelD α)
      ((a * (2 * cD K α 0 * cD K α 1)) • (genD α (.V ![false, true, false]) *
          genD α (.V ![false, false, true]) - genD α (.V ![false, true, false]) *
          (genD α (.F 1) * genD α (.V ![false, true, true])))
        + (b * (2 * cD K α 0 * cD K α 2)) • (genD α (.V ![false, false, true]) *
          (genD α (.F 2) * genD α (.V ![false, true, true])) - genD α (.V ![false, false, true]) *
          genD α (.V ![false, true, false]))) :=
    ((((hV _ rfl).mul (hV _ rfl)).sub ((hV _ rfl).mul ((hF 1).mul (hV _ rfl)))).smul _).add
      ((((hV _ rfl).mul ((hF 2).mul (hV _ rfl))).sub ((hV _ rfl).mul (hV _ rfl))).smul _)
  have hU : ((a * (2 * cD K α 0 * cD K α 1)) • (genD α (.V ![false, true, false]) *
          genD α (.V ![false, false, true]) - genD α (.V ![false, true, false]) *
          (genD α (.F 1) * genD α (.V ![false, true, true])))
        + (b * (2 * cD K α 0 * cD K α 2)) • (genD α (.V ![false, false, true]) *
          (genD α (.F 2) * genD α (.V ![false, true, true])) - genD α (.V ![false, false, true]) *
          genD α (.V ![false, true, false]))) • toF (fockModelD α) ![2, 0, 0] (fockModelD α).f₀
      = 0 := by
    simp only [add_smul, sub_smul, smul_assoc, mul_smul]
    generalize genD α (.V ![false, true, false]) • genD α (.V ![false, false, true]) •
      toF (fockModelD α) ![2, 0, 0] (fockModelD α).f₀ = R1 at e ⊢
    generalize genD α (.V ![false, true, false]) • genD α (.F 1) • genD α (.V ![false, true, true]) •
      toF (fockModelD α) ![2, 0, 0] (fockModelD α).f₀ = R2 at e ⊢
    generalize genD α (.V ![false, false, true]) • genD α (.V ![false, true, false]) •
      toF (fockModelD α) ![2, 0, 0] (fockModelD α).f₀ = R3 at e ⊢
    generalize genD α (.V ![false, false, true]) • genD α (.F 2) • genD α (.V ![false, true, true]) •
      toF (fockModelD α) ![2, 0, 0] (fockModelD α).f₀ = R4 at e ⊢
    linear_combination (norm := module) e
  rw [smul_toF] at hU
  have ht := low_transfer (fockModelD α) hlow (lam := ![2, 0, 0]) hU ![2, -1, -1]
  obtain ⟨hA, hB⟩ := detectB_Dm hα1 (isPrimitiveD_f₀ (fockModelD α) _)
    (hasWeightD_f₀ (fockModelD α) _) (fun c hc => smul_f₀_eq_zero (fockModelD α) hc)
    (a * (2 * cD K α 0 * cD K α 1)) (b * (2 * cD K α 0 * cD K α 2))
    (by simpa only [add_smul, sub_smul, smul_assoc, mul_smul] using ht)
  exact ⟨(mul_eq_zero.mp hA).resolve_right
      (mul_ne_zero (mul_ne_zero two_ne_zero (cD0_ne_Dm hα1)) cD1_ne_Dm),
    (mul_eq_zero.mp hB).resolve_right
      (mul_ne_zero (mul_ne_zero two_ne_zero (cD0_ne_Dm hα1)) (cD2_ne_Dm hα0))⟩

end OddSingularVector
