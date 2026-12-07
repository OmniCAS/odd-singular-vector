/-
The action of the simple root vectors `e_i` (`V (seDm i)`) on the weight space `λ - β` of
`D21Mixed/Span.lean`, and the relation between the six vectors `P_j`.

* `e_pos1_Dm`, `e_pos2_Dm`, `e_pos3_Dm`: `e_i f_a f_b f_c X` for `X` annihilated by `n⁺` of weight `ν` and
  `(a, b, c)` a permutation of `(0, 1, 2)`, according to the position of `i` among `a, b, c`;
* `e0_Xv_Dm`, `e1_Xv_Dm`, `e2_Xv_Dm`: `e_i (∑_j x_j P_j)` is a combination of `f_a f_b X` and `f_b f_a X`,
  `{a, b} = {0, 1, 2} \ {i}`, with coefficients linear in `x` and in `h_i(ν)`;
* `XvDm_rel`: `∑_j r_j P_j = 0` for `r = (-c_1, c_2, c_0, -c_2, -c_0, c_1)`, from
  `2 c_k F_k = f_i f_j + f_j f_i` and `f_β = F_0 f_0 - f_0 F_0 = F_1 f_1 - f_1 F_1`.
-/
import OddSingularVector.D21Mixed.Span

namespace OddSingularVector

universe u v

variable {K : Type u} [Field K] (α : K)

theorem hDm_sf (i c : Fin 3) (h : i ≠ c) (ν ν' : Fin 3 → K)
    (hν : ∀ j, ν' j = ν j + sgnD K (sfDm c j)) :
    hDm α i ν' = hDm α i ν + 2 * cD K α c + 2 * cD K α i := by
  obtain rfl : ν' = fun j => ν j + sgnD K (sfDm c j) := funext hν
  have hS := cD_sum_Dm α
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
  all_goals first
    | exact absurd rfl h
    | (simp only [hDm, Fin.sum_univ_three, sfDm_0, sfDm_1, sfDm_2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sgnD_true,
        sgnD_false]
       linear_combination -hS)

/-- The six vectors satisfy one linear relation, in any module. -/
theorem rel_abs_Dm {N : Type v} [AddCommGroup N] [Module K N] (c0 c1 c2 : K) (hS : c0 + c1 + c2 = 0)
    (P0 P1 P2 P3 P4 P5 A B C D T : N)
    (e0 : (2 * c0) • B = P0 + P1) (e2 : (2 * c1) • D = P2 + P3) (e3 : (2 * c0) • A = P3 + P5)
    (e1 : (2 * c1) • C = P1 + P4) (eA : T = A - B) (eC : T = C - D) :
    (-c1) • P0 + c2 • P1 + c0 • P2 + (-c2) • P3 + (-c0) • P4 + c1 • P5 = 0 := by
  linear_combination (norm := module) c1 • e0 - c0 • e2 - c1 • e3 + c0 • e1 - (2 * c0 * c1) • eA
    + (2 * c0 * c1) • eC + hS • (P1 - P3)

section Module

variable {M : Type v} [AddCommGroup M] [Module (UD α) M] [Module K M] [IsScalarTower K (UD α) M]

theorem XvDm_congr6 {x y : Fin 6 → K} (X : M) (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2)
    (h3 : x 3 = y 3) (h4 : x 4 = y 4) (h5 : x 5 = y 5) : XvDm α x X = XvDm α y X := by
  rw [XvDm_eq, XvDm_eq, h0, h1, h2, h3, h4, h5]

/-- **The relation** `∑_j r_j P_j = 0`. -/
theorem XvDm_rel (X : M) :
    XvDm α ![-cD K α 1, cD K α 2, cD K α 0, -cD K α 2, -cD K α 0, cD K α 1] X = 0 := by
  rw [XvDm_eq]
  simp only [Matrix.cons_val]
  have e0 := congrArg (fun Y => genD α (.V (sfDm 0)) • Y) (FF0_Dm α X)
  have e2 := congrArg (fun Y => genD α (.V (sfDm 1)) • Y) (FF1_Dm α X)
  have e3 := FF0_Dm α (genD α (.V (sfDm 0)) • X)
  have e1 := FF1_Dm α (genD α (.V (sfDm 1)) • X)
  simp only [smul_add, genD_smul_comm_K] at e0 e2
  exact rel_abs_Dm _ _ _ (cD_sum_Dm α) _ _ _ _ _ _ _ _ _ _ _ e0 e2 e3 e1 (fT_eq_Dm α X)
    (fT_eq1_Dm α X)

variable {α} {ν : Fin 3 → K} {X : M}

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem e_f_X_Dm (hP : IsPrimitiveDm α X) {i c : Fin 3} (h : i ≠ c) :
    genD α (.V (seDm i)) • genD α (.V (sfDm c)) • X = 0 := by
  rw [ef_ne_Dm α h X, hP _ (isPosDm_se i), smul_zero, neg_zero]

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem e_ff_X_Dm (hP : IsPrimitiveDm α X) {i b c : Fin 3} (hb : i ≠ b) (hc : i ≠ c) :
    genD α (.V (seDm i)) • genD α (.V (sfDm b)) • genD α (.V (sfDm c)) • X = 0 := by
  rw [ef_ne_Dm α hb, e_f_X_Dm hP hc, smul_zero, neg_zero]

/-- `e_i f_i f_b f_c X`. -/
theorem e_pos1_Dm (hP : IsPrimitiveDm α X) (hX : HasWeightD α ν X) {i b c : Fin 3} (hb : i ≠ b)
    (hc : i ≠ c) :
    genD α (.V (seDm i)) • genD α (.V (sfDm i)) • genD α (.V (sfDm b)) • genD α (.V (sfDm c)) • X
      = (hDm α i ν + 2 * cD K α c + 2 * cD K α i + 2 * cD K α b + 2 * cD K α i) •
          genD α (.V (sfDm b)) • genD α (.V (sfDm c)) • X := by
  have hY := hasWeightD_V_Dm α (hasWeightD_V_Dm α hX (sfDm c) (fun j => ν j + sgnD K (sfDm c j))
    (fun _ => rfl)) (sfDm b) (fun j => ν j + sgnD K (sfDm c j) + sgnD K (sfDm b j)) (fun _ => rfl)
  rw [ef_Dm α i hY, e_ff_X_Dm hP hb hc, smul_zero, neg_zero, zero_add,
    hDm_sf α i b hb (fun j => ν j + sgnD K (sfDm c j))
      (fun j => ν j + sgnD K (sfDm c j) + sgnD K (sfDm b j)) (fun _ => rfl),
    hDm_sf α i c hc ν (fun j => ν j + sgnD K (sfDm c j)) (fun _ => rfl)]

/-- `e_i f_a f_i f_c X`. -/
theorem e_pos2_Dm (hP : IsPrimitiveDm α X) (hX : HasWeightD α ν X) {i a c : Fin 3} (ha : i ≠ a)
    (hc : i ≠ c) :
    genD α (.V (seDm i)) • genD α (.V (sfDm a)) • genD α (.V (sfDm i)) • genD α (.V (sfDm c)) • X
      = -((hDm α i ν + 2 * cD K α c + 2 * cD K α i) •
          genD α (.V (sfDm a)) • genD α (.V (sfDm c)) • X) := by
  have hY := hasWeightD_V_Dm α hX (sfDm c) (fun j => ν j + sgnD K (sfDm c j)) (fun _ => rfl)
  rw [ef_ne_Dm α ha, ef_Dm α i hY, e_f_X_Dm hP hc, smul_zero, neg_zero, zero_add, genD_smul_comm_K,
    hDm_sf α i c hc ν (fun j => ν j + sgnD K (sfDm c j)) (fun _ => rfl)]

/-- `e_i f_a f_b f_i X`. -/
theorem e_pos3_Dm (hP : IsPrimitiveDm α X) (hX : HasWeightD α ν X) {i a b : Fin 3} (ha : i ≠ a)
    (hb : i ≠ b) :
    genD α (.V (seDm i)) • genD α (.V (sfDm a)) • genD α (.V (sfDm b)) • genD α (.V (sfDm i)) • X
      = hDm α i ν • genD α (.V (sfDm a)) • genD α (.V (sfDm b)) • X := by
  rw [ef_ne_Dm α ha, ef_ne_Dm α hb, ef_Dm α i hX, hP _ (isPosDm_se i), smul_zero, neg_zero, zero_add,
    smul_neg, neg_neg, genD_smul_comm_K, genD_smul_comm_K]

/-- `e_0 (∑_j x_j P_j)`. -/
theorem e0_Xv_Dm (hP : IsPrimitiveDm α X) (hX : HasWeightD α ν X) (x : Fin 6 → K) :
    genD α (.V (seDm 0)) • XvDm α x X
      = (x 0 * (hDm α 0 ν + 2 * cD K α 2 + 2 * cD K α 0 + 2 * cD K α 1 + 2 * cD K α 0)
          - x 2 * (hDm α 0 ν + 2 * cD K α 2 + 2 * cD K α 0) + x 3 * hDm α 0 ν) •
          (genD α (.V (sfDm 1)) • genD α (.V (sfDm 2)) • X)
        + (x 1 * (hDm α 0 ν + 2 * cD K α 1 + 2 * cD K α 0 + 2 * cD K α 2 + 2 * cD K α 0)
          - x 4 * (hDm α 0 ν + 2 * cD K α 1 + 2 * cD K α 0) + x 5 * hDm α 0 ν) •
          (genD α (.V (sfDm 2)) • genD α (.V (sfDm 1)) • X) := by
  rw [XvDm_eq]
  simp only [smul_add, genD_smul_comm_K]
  rw [e_pos1_Dm hP hX (i := 0) (b := 1) (c := 2) (by decide) (by decide),
    e_pos1_Dm hP hX (i := 0) (b := 2) (c := 1) (by decide) (by decide),
    e_pos2_Dm hP hX (i := 0) (a := 1) (c := 2) (by decide) (by decide),
    e_pos3_Dm hP hX (i := 0) (a := 1) (b := 2) (by decide) (by decide),
    e_pos2_Dm hP hX (i := 0) (a := 2) (c := 1) (by decide) (by decide),
    e_pos3_Dm hP hX (i := 0) (a := 2) (b := 1) (by decide) (by decide)]
  generalize genD α (.V (sfDm 1)) • genD α (.V (sfDm 2)) • X = Q1
  generalize genD α (.V (sfDm 2)) • genD α (.V (sfDm 1)) • X = Q2
  module

/-- `e_1 (∑_j x_j P_j)`. -/
theorem e1_Xv_Dm (hP : IsPrimitiveDm α X) (hX : HasWeightD α ν X) (x : Fin 6 → K) :
    genD α (.V (seDm 1)) • XvDm α x X
      = (-(x 0 * (hDm α 1 ν + 2 * cD K α 2 + 2 * cD K α 1)) + x 1 * hDm α 1 ν
          + x 2 * (hDm α 1 ν + 2 * cD K α 2 + 2 * cD K α 1 + 2 * cD K α 0 + 2 * cD K α 1)) •
          (genD α (.V (sfDm 0)) • genD α (.V (sfDm 2)) • X)
        + (x 3 * (hDm α 1 ν + 2 * cD K α 0 + 2 * cD K α 1 + 2 * cD K α 2 + 2 * cD K α 1)
          + x 4 * hDm α 1 ν - x 5 * (hDm α 1 ν + 2 * cD K α 0 + 2 * cD K α 1)) •
          (genD α (.V (sfDm 2)) • genD α (.V (sfDm 0)) • X) := by
  rw [XvDm_eq]
  simp only [smul_add, genD_smul_comm_K]
  rw [e_pos2_Dm hP hX (i := 1) (a := 0) (c := 2) (by decide) (by decide),
    e_pos3_Dm hP hX (i := 1) (a := 0) (b := 2) (by decide) (by decide),
    e_pos1_Dm hP hX (i := 1) (b := 0) (c := 2) (by decide) (by decide),
    e_pos1_Dm hP hX (i := 1) (b := 2) (c := 0) (by decide) (by decide),
    e_pos3_Dm hP hX (i := 1) (a := 2) (b := 0) (by decide) (by decide),
    e_pos2_Dm hP hX (i := 1) (a := 2) (c := 0) (by decide) (by decide)]
  generalize genD α (.V (sfDm 0)) • genD α (.V (sfDm 2)) • X = Q1
  generalize genD α (.V (sfDm 2)) • genD α (.V (sfDm 0)) • X = Q2
  module

/-- `e_2 (∑_j x_j P_j)`. -/
theorem e2_Xv_Dm (hP : IsPrimitiveDm α X) (hX : HasWeightD α ν X) (x : Fin 6 → K) :
    genD α (.V (seDm 2)) • XvDm α x X
      = (x 0 * hDm α 2 ν - x 1 * (hDm α 2 ν + 2 * cD K α 1 + 2 * cD K α 2)
          + x 4 * (hDm α 2 ν + 2 * cD K α 1 + 2 * cD K α 2 + 2 * cD K α 0 + 2 * cD K α 2)) •
          (genD α (.V (sfDm 0)) • genD α (.V (sfDm 1)) • X)
        + (x 2 * hDm α 2 ν - x 3 * (hDm α 2 ν + 2 * cD K α 0 + 2 * cD K α 2)
          + x 5 * (hDm α 2 ν + 2 * cD K α 0 + 2 * cD K α 2 + 2 * cD K α 1 + 2 * cD K α 2)) •
          (genD α (.V (sfDm 1)) • genD α (.V (sfDm 0)) • X) := by
  rw [XvDm_eq]
  simp only [smul_add, genD_smul_comm_K]
  rw [e_pos3_Dm hP hX (i := 2) (a := 0) (b := 1) (by decide) (by decide),
    e_pos2_Dm hP hX (i := 2) (a := 0) (c := 1) (by decide) (by decide),
    e_pos3_Dm hP hX (i := 2) (a := 1) (b := 0) (by decide) (by decide),
    e_pos2_Dm hP hX (i := 2) (a := 1) (c := 0) (by decide) (by decide),
    e_pos1_Dm hP hX (i := 2) (b := 0) (c := 1) (by decide) (by decide),
    e_pos1_Dm hP hX (i := 2) (b := 1) (c := 0) (by decide) (by decide)]
  generalize genD α (.V (sfDm 0)) • genD α (.V (sfDm 1)) • X = Q1
  generalize genD α (.V (sfDm 1)) • genD α (.V (sfDm 0)) • X = Q2
  module

end Module

end OddSingularVector
