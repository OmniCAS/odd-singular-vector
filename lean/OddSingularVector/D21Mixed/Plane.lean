/-
The linear algebra on the weight space `λ - β`: a vector `∑_j x_j P_j v` annihilated by `n⁺` satisfies six
linear equations (`eqs_Dm`: `e_i` of it is a combination of two vectors which are linearly independent by
`D21Mixed/Pair.lean`). Their solutions:

* `off_LA_Dm`: when `h_k(λ) ∈ {0, -2 c_k}` for every `k` and `λ` is off the hyperplane (the weights where no
  odd reflection applies), `x` is proportional to the relation `r`, so the vector is `0`;
* `span0_Dm`: for `λ = 0`, `x ∈ ⟨x_A, x_C, r⟩`, so the vector is a combination of `w_A`, `w_C`;
* `spanB_Dm`: for `λ = β`, `x ∈ ⟨u_1, u_2, r⟩`;
* `isPrimitiveDm_u1`, `isPrimitiveDm_u2`: for `λ = β` the vectors of `u_1`, `u_2` are annihilated by `n⁺`.

The coefficients of the linear combinations were computed with a computer algebra system; the proofs only
check them (`linear_combination`).
-/
import OddSingularVector.D21Mixed.Pair

namespace OddSingularVector

universe u v

variable {K : Type u} [Field K] (α : K)

/-! ### The six equations -/

/-- The coefficient of `f_1 f_2 v` in `e_0 (∑_j x_j P_j v)`, with `l = h_0(λ)`. -/
def E01Dm (l : K) (x : Fin 6 → K) : K :=
  x 0 * (l + 2 * cD K α 2 + 2 * cD K α 0 + 2 * cD K α 1 + 2 * cD K α 0)
    - x 2 * (l + 2 * cD K α 2 + 2 * cD K α 0) + x 3 * l

/-- The coefficient of `f_2 f_1 v` in `e_0 (∑_j x_j P_j v)`. -/
def E02Dm (l : K) (x : Fin 6 → K) : K :=
  x 1 * (l + 2 * cD K α 1 + 2 * cD K α 0 + 2 * cD K α 2 + 2 * cD K α 0)
    - x 4 * (l + 2 * cD K α 1 + 2 * cD K α 0) + x 5 * l

/-- The coefficient of `f_0 f_2 v` in `e_1 (∑_j x_j P_j v)`. -/
def E10Dm (l : K) (x : Fin 6 → K) : K :=
  -(x 0 * (l + 2 * cD K α 2 + 2 * cD K α 1)) + x 1 * l
    + x 2 * (l + 2 * cD K α 2 + 2 * cD K α 1 + 2 * cD K α 0 + 2 * cD K α 1)

/-- The coefficient of `f_2 f_0 v` in `e_1 (∑_j x_j P_j v)`. -/
def E12Dm (l : K) (x : Fin 6 → K) : K :=
  x 3 * (l + 2 * cD K α 0 + 2 * cD K α 1 + 2 * cD K α 2 + 2 * cD K α 1) + x 4 * l
    - x 5 * (l + 2 * cD K α 0 + 2 * cD K α 1)

/-- The coefficient of `f_0 f_1 v` in `e_2 (∑_j x_j P_j v)`. -/
def E20Dm (l : K) (x : Fin 6 → K) : K :=
  x 0 * l - x 1 * (l + 2 * cD K α 1 + 2 * cD K α 2)
    + x 4 * (l + 2 * cD K α 1 + 2 * cD K α 2 + 2 * cD K α 0 + 2 * cD K α 2)

/-- The coefficient of `f_1 f_0 v` in `e_2 (∑_j x_j P_j v)`. -/
def E21Dm (l : K) (x : Fin 6 → K) : K :=
  x 2 * l - x 3 * (l + 2 * cD K α 0 + 2 * cD K α 2)
    + x 5 * (l + 2 * cD K α 0 + 2 * cD K α 2 + 2 * cD K α 1 + 2 * cD K α 2)

section Eqs

variable {α} [CharZero K] (hα0 : α ≠ 0) (hα1 : α ≠ -1)
include hα0 hα1

/-- **A vector `∑_j x_j P_j v` annihilated by `n⁺` satisfies the six equations.** -/
theorem eqs_Dm (lam : Fin 3 → K) (x : Fin 6 → K)
    (hP : IsPrimitiveDm α (XvDm α x (hwvDm α lam))) :
    E01Dm α (hDm α 0 lam) x = 0 ∧ E02Dm α (hDm α 0 lam) x = 0 ∧ E10Dm α (hDm α 1 lam) x = 0 ∧
      E12Dm α (hDm α 1 lam) x = 0 ∧ E20Dm α (hDm α 2 lam) x = 0 ∧ E21Dm α (hDm α 2 lam) x = 0 := by
  have h0 := e0_Xv_Dm (isPrimitiveDm_hwvDm α lam) (hasWeightD_hwvDm α lam) x
  have h1 := e1_Xv_Dm (isPrimitiveDm_hwvDm α lam) (hasWeightD_hwvDm α lam) x
  have h2 := e2_Xv_Dm (isPrimitiveDm_hwvDm α lam) (hasWeightD_hwvDm α lam) x
  rw [hP _ (isPosDm_se 0)] at h0
  rw [hP _ (isPosDm_se 1)] at h1
  rw [hP _ (isPosDm_se 2)] at h2
  obtain ⟨a1, a2⟩ := pair12_Dm hα1 lam _ _ h0.symm
  obtain ⟨b1, b2⟩ := pair02_Dm hα0 hα1 lam _ _ h1.symm
  obtain ⟨c1, c2⟩ := pair01_Dm hα0 lam _ _ h2.symm
  exact ⟨a1, a2, b1, b2, c1, c2⟩

end Eqs

/-! ### From the coefficients to the vectors -/

section Module

variable {M : Type v} [AddCommGroup M] [Module (UD α) M] [Module K M] [IsScalarTower K (UD α) M]

theorem decomp_Dm (D A B T : K) (hD : D ≠ 0) (x y z r : Fin 6 → K) (X : M) (hr : XvDm α r X = 0)
    (h0 : D * x 0 = A * y 0 + B * z 0 + T * r 0) (h1 : D * x 1 = A * y 1 + B * z 1 + T * r 1)
    (h2 : D * x 2 = A * y 2 + B * z 2 + T * r 2) (h3 : D * x 3 = A * y 3 + B * z 3 + T * r 3)
    (h4 : D * x 4 = A * y 4 + B * z 4 + T * r 4) (h5 : D * x 5 = A * y 5 + B * z 5 + T * r 5) :
    XvDm α x X = (D⁻¹ * A) • XvDm α y X + (D⁻¹ * B) • XvDm α z X := by
  have e : D • XvDm α x X = A • XvDm α y X + B • XvDm α z X := by
    rw [← XvDm_smul, XvDm_congr6 α (x := fun j => D * x j)
      (y := fun j => A * y j + B * z j + T * r j) X h0 h1 h2 h3 h4 h5, XvDm_comb, hr, smul_zero,
      add_zero]
  calc XvDm α x X = D⁻¹ • D • XvDm α x X := by rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
    _ = _ := by rw [e, smul_add, smul_smul, smul_smul]

theorem zero_of_rel_Dm (D t : K) (hD : D ≠ 0) (x r : Fin 6 → K) (X : M) (hr : XvDm α r X = 0)
    (h0 : D * x 0 = t * r 0) (h1 : D * x 1 = t * r 1) (h2 : D * x 2 = t * r 2)
    (h3 : D * x 3 = t * r 3) (h4 : D * x 4 = t * r 4) (h5 : D * x 5 = t * r 5) :
    XvDm α x X = 0 := by
  have e : D • XvDm α x X = t • XvDm α r X := by
    rw [← XvDm_smul, ← XvDm_smul]
    exact XvDm_congr6 α (x := fun j => D * x j) (y := fun j => t * r j) X h0 h1 h2 h3 h4 h5
  rw [hr, smul_zero] at e
  exact eq_zero_of_smul_Dm hD e

theorem XvDm_uA (X : M) : XvDm α ![0, 0, 0, cD K α 2, 0, -cD K α 1] X = uA_Dm α • X := by
  rw [XvDm_eq, uA_Dm, sub_smul, smul_assoc, smul_assoc, mul_smul, mul_smul, mul_smul, mul_smul]
  simp only [Matrix.cons_val, zero_smul, zero_add, add_zero, sfDm_0, sfDm_1, sfDm_2, neg_smul,
    ← sub_eq_add_neg]

theorem XvDm_uC (X : M) : XvDm α ![cD K α 1, 0, -cD K α 0, 0, 0, 0] X = uC_Dm α • X := by
  rw [XvDm_eq, uC_Dm, sub_smul, smul_assoc, smul_assoc, mul_smul, mul_smul, mul_smul, mul_smul]
  simp only [Matrix.cons_val, zero_smul, zero_add, add_zero, sfDm_0, sfDm_1, sfDm_2, neg_smul,
    ← sub_eq_add_neg]

/-- **Off the hyperplane, at the weights where no odd reflection applies, the solutions are multiples
of the relation.** -/
theorem off_LA_Dm (hα0 : α ≠ 0) (hα1 : α ≠ -1) [CharZero K] (l0 l1 l2 : K) (x : Fin 6 → K) (X : M)
    (hl0 : l0 = 0 ∨ l0 = -2 * cD K α 0) (hl1 : l1 = 0 ∨ l1 = -2 * cD K α 1)
    (hl2 : l2 = 0 ∨ l2 = -2 * cD K α 2) (hS : l0 + l1 + l2 ≠ 0)
    (h01 : E01Dm α l0 x = 0) (h02 : E02Dm α l0 x = 0) (h10 : E10Dm α l1 x = 0)
    (h12 : E12Dm α l1 x = 0) (h20 : E20Dm α l2 x = 0) (h21 : E21Dm α l2 x = 0) :
    XvDm α x X = 0 := by
  have hD : (2 * α * (α + 1) : K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hα0) (fun e => hα1 (by linear_combination e))
  have hr := XvDm_rel α X
  rcases hl0 with rfl | rfl <;> rcases hl1 with rfl | rfl <;> rcases hl2 with rfl | rfl <;>
    simp only [E01Dm, E02Dm, E10Dm, E12Dm, E20Dm, E21Dm, cD, Matrix.cons_val] at h01 h02 h10 h12 h20 h21 hS
  · exact absurd (by ring) hS
  · -- pattern (0,0,1)
    refine zero_of_rel_Dm α (2 * α * (α + 1)) (-(2 * α * (α + 1) * x 0)) hD x _ X hr ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [cD, Matrix.cons_val]
    · linear_combination
    · linear_combination (-α*(α + 1)) * h20
    · linear_combination (α*(α + 1)) * h01
    · linear_combination (α^2) * h01 + (α) * h21
    · linear_combination (α + 1) * h02 + (-(α + 1)^2) * h20
    · linear_combination (-α) * h01 + (α + 1) * h12 + (-1) * h21
  · -- pattern (0,1,0)
    refine zero_of_rel_Dm α (2 * α * (α + 1)) (-(2 * α * (α + 1) * x 0)) hD x _ X hr ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [cD, Matrix.cons_val]
    · linear_combination
    · linear_combination (-α*(α + 1)) * h10
    · linear_combination (α*(α + 1)) * h01
    · linear_combination (-α) * h02 + (α*(α + 1)) * h10 + (-α^2) * h12 + (α*(α + 1)) * h21
    · linear_combination (α + 1) * h02 + (-(α + 1)^2) * h10
    · linear_combination (1) * h02 + (-α - 1) * h10 + (α) * h12
  · -- pattern (0,1,1)
    refine zero_of_rel_Dm α (2 * α * (α + 1)) (-(2 * α * (α + 1) * x 0)) hD x _ X hr ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [cD, Matrix.cons_val]
    · linear_combination
    · linear_combination (-α*(α + 1)) * h10
    · linear_combination (α*(α + 1)) * h01
    · linear_combination (α^2) * h01 + (α) * h21
    · linear_combination (α + 1) * h02 + (-(α + 1)^2) * h10
    · linear_combination (1) * h02 + (-α - 1) * h10 + (α) * h12
  · -- pattern (1,0,0)
    refine zero_of_rel_Dm α (2 * α * (α + 1)) (-(2 * α * (α + 1) * x 0)) hD x _ X hr ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [cD, Matrix.cons_val]
    · linear_combination
    · linear_combination (-α) * h01 + (-α^2) * h02 + (-α^2) * h10 + (α*(α + 1)) * h12 + (-α) * h20
    · linear_combination (α*(α + 1)) * h10
    · linear_combination (α) * h01 + (α^2) * h10
    · linear_combination (-α - 1) * h01 + (-α*(α + 1)) * h02 + (-α*(α + 1)) * h10 + ((α + 1)^2) * h12
    · linear_combination (-1) * h01 + (-α) * h10 + (α + 1) * h12
  · -- pattern (1,0,1)
    refine zero_of_rel_Dm α (2 * α * (α + 1)) (-(2 * α * (α + 1) * x 0)) hD x _ X hr ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [cD, Matrix.cons_val]
    · linear_combination
    · linear_combination (-α*(α + 1)) * h20
    · linear_combination (α*(α + 1)) * h10
    · linear_combination (α) * h01 + (α^2) * h10
    · linear_combination (-α - 1) * h01 + (-α*(α + 1)) * h02 + (-α*(α + 1)) * h10 + ((α + 1)^2) * h12
    · linear_combination (-1) * h01 + (-α) * h10 + (α + 1) * h12
  · -- pattern (1,1,0)
    refine zero_of_rel_Dm α (2 * α * (α + 1)) (-(2 * α * (α + 1) * x 0)) hD x _ X hr ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [cD, Matrix.cons_val]
    · linear_combination
    · linear_combination (-α*(α + 1)) * h10
    · linear_combination (-α - 1) * h01 + (-α*(α + 1)) * h02 + ((α + 1)^2) * h10 + (-α - 1) * h20 + ((α + 1)^2) * h21
    · linear_combination (-α^2) * h02 + (α*(α + 1)) * h10 + (-α) * h20 + (α*(α + 1)) * h21
    · linear_combination (-(α + 1)^2) * h10 + (α + 1) * h20
    · linear_combination (α) * h02 + (-α - 1) * h10 + (1) * h20
  · exact absurd (by ring) hS

end Module

/-! ### `λ = 0` and `λ = β` -/

/-- `u_1 = (0, 0, -c_0, c_2, 0, 0)`. -/
def u1Dm : Fin 6 → K := ![0, 0, -cD K α 0, cD K α 2, 0, 0]

/-- `u_2 = (0, 0, 0, 0, c_0, -c_1)`. -/
def u2Dm : Fin 6 → K := ![0, 0, 0, 0, cD K α 0, -cD K α 1]

/-- `λ = β` lies on the hyperplane of `β`. -/
theorem atypB_Dm : AtypicalDm α (fun _ => (1 : K)) (fun _ => true) := by
  simp only [AtypicalDm, Fin.sum_univ_three, sgnD_true, mul_one]
  exact cD_sum_Dm α

section Plane

variable {α} [CharZero K] (hα0 : α ≠ 0) (hα1 : α ≠ -1)
include hα0 hα1

theorem hDm_zero_Dm (i : Fin 3) : hDm α i (fun _ => (0 : K)) = 0 := by
  simp [hDm]

/-- **For `λ = 0`: the vectors of weight `-β` annihilated by `n⁺` are combinations of `w_A`, `w_C`.** -/
theorem span0_Dm (x : Fin 6 → K) (hP : IsPrimitiveDm α (XvDm α x (hwvDm α fun _ => (0 : K)))) :
    XvDm α x (hwvDm α fun _ => (0 : K))
      = (α⁻¹ * (x 3 + x 1)) • (uA_Dm α • hwvDm α fun _ => (0 : K))
        + (α⁻¹ * (α * x 0 + x 1)) • (uC_Dm α • hwvDm α fun _ => (0 : K)) := by
  obtain ⟨h01, h02, h10, h12, h20, h21⟩ := eqs_Dm hα0 hα1 _ x hP
  rw [hDm_zero_Dm hα0 hα1] at h01 h02 h10 h12 h20 h21
  simp only [E01Dm, E02Dm, E10Dm, E12Dm, E20Dm, E21Dm, cD, Matrix.cons_val] at h01 h02 h10 h12 h20 h21
  rw [decomp_Dm α α (x 3 + x 1) (α * x 0 + x 1) (x 1) hα0 x ![0, 0, 0, cD K α 2, 0, -cD K α 1]
    ![cD K α 1, 0, -cD K α 0, 0, 0, 0] _ _ (XvDm_rel α _)
      (by simp only [cD, Matrix.cons_val]; linear_combination)
      (by simp only [cD, Matrix.cons_val]; linear_combination)
      (by simp only [cD, Matrix.cons_val]; linear_combination (α/2) * h01)
      (by simp only [cD, Matrix.cons_val]; linear_combination)
      (by simp only [cD, Matrix.cons_val]; linear_combination (1/2) * h02)
      (by simp only [cD, Matrix.cons_val]; linear_combination (1/2) * h12)
    , XvDm_uA, XvDm_uC]

theorem hDm_one_Dm (i : Fin 3) : hDm α i (fun _ => (1 : K)) = -2 * cD K α i := by
  rw [hDm_atyp α (atypB_Dm α) i, mul_one]

/-- **For `λ = β`: the vectors of weight `0` annihilated by `n⁺` are combinations of `u_1`, `u_2`.** -/
theorem spanB_Dm (x : Fin 6 → K) (hP : IsPrimitiveDm α (XvDm α x (hwvDm α fun _ => (1 : K)))) :
    XvDm α x (hwvDm α fun _ => (1 : K))
      = ((-α * (α + 1))⁻¹ * ((α + 1) * (α * x 0 - x 3))) • XvDm α (u1Dm α) (hwvDm α fun _ => (1 : K))
        + ((-α * (α + 1))⁻¹ * (α * (α * x 0 + x 0 + x 4))) •
          XvDm α (u2Dm α) (hwvDm α fun _ => (1 : K)) := by
  obtain ⟨h01, h02, h10, h12, h20, h21⟩ := eqs_Dm hα0 hα1 _ x hP
  rw [hDm_one_Dm hα0 hα1] at h01 h02 h10 h12 h20 h21
  simp only [E01Dm, E02Dm, E10Dm, E12Dm, E20Dm, E21Dm, cD, Matrix.cons_val] at h01 h02 h10 h12 h20 h21
  have hD : (-α * (α + 1) : K) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hα0) (fun e => hα1 (by linear_combination e))
  exact decomp_Dm α (-α * (α + 1)) ((α + 1) * (α * x 0 - x 3)) (α * (α * x 0 + x 0 + x 4))
    (α * x 0 * (α + 1)) hD x (u1Dm α) (u2Dm α) _ _ (XvDm_rel α _)
      (by simp only [u1Dm, u2Dm, cD, Matrix.cons_val]; linear_combination)
      (by simp only [u1Dm, u2Dm, cD, Matrix.cons_val]; linear_combination (α*(α + 1)/2) * h10)
      (by simp only [u1Dm, u2Dm, cD, Matrix.cons_val]; linear_combination ((α + 1)/2) * h01)
      (by simp only [u1Dm, u2Dm, cD, Matrix.cons_val]; linear_combination)
      (by simp only [u1Dm, u2Dm, cD, Matrix.cons_val]; linear_combination)
      (by simp only [u1Dm, u2Dm, cD, Matrix.cons_val]; linear_combination (-α/2) * h02)

theorem isPrimitiveDm_uB_Dm (u : Fin 6 → K)
    (h01 : E01Dm α (-2 * cD K α 0) u = 0) (h02 : E02Dm α (-2 * cD K α 0) u = 0)
    (h10 : E10Dm α (-2 * cD K α 1) u = 0) (h12 : E12Dm α (-2 * cD K α 1) u = 0)
    (h20 : E20Dm α (-2 * cD K α 2) u = 0) (h21 : E21Dm α (-2 * cD K α 2) u = 0) :
    IsPrimitiveDm α (XvDm α u (hwvDm α fun _ => (1 : K))) := by
  have hP := isPrimitiveDm_hwvDm α (fun _ => (1 : K))
  have hW := hasWeightD_hwvDm α (fun _ => (1 : K))
  refine primDm_of_simple α (cD0_ne_Dm hα1) cD1_ne_Dm (cD2_ne_Dm hα0) ?_ ?_ ?_
  · have e := e0_Xv_Dm hP hW u
    rw [seDm_0] at e
    rw [e]
    change E01Dm α (hDm α 0 _) u • _ + E02Dm α (hDm α 0 _) u • _ = 0
    rw [hDm_one_Dm hα0 hα1, h01, h02, zero_smul, zero_smul, add_zero]
  · have e := e1_Xv_Dm hP hW u
    rw [seDm_1] at e
    rw [e]
    change E10Dm α (hDm α 1 _) u • _ + E12Dm α (hDm α 1 _) u • _ = 0
    rw [hDm_one_Dm hα0 hα1, h10, h12, zero_smul, zero_smul, add_zero]
  · have e := e2_Xv_Dm hP hW u
    rw [seDm_2] at e
    rw [e]
    change E20Dm α (hDm α 2 _) u • _ + E21Dm α (hDm α 2 _) u • _ = 0
    rw [hDm_one_Dm hα0 hα1, h20, h21, zero_smul, zero_smul, add_zero]

theorem isPrimitiveDm_u1_Dm : IsPrimitiveDm α (XvDm α (u1Dm α) (hwvDm α fun _ => (1 : K))) := by
  apply isPrimitiveDm_uB_Dm hα0 hα1 <;>
    simp only [E01Dm, E02Dm, E10Dm, E12Dm, E20Dm, E21Dm, u1Dm, cD, Matrix.cons_val] <;> ring

theorem isPrimitiveDm_u2_Dm : IsPrimitiveDm α (XvDm α (u2Dm α) (hwvDm α fun _ => (1 : K))) := by
  apply isPrimitiveDm_uB_Dm hα0 hα1 <;>
    simp only [E01Dm, E02Dm, E10Dm, E12Dm, E20Dm, E21Dm, u2Dm, cD, Matrix.cons_val] <;> ring

end Plane

end OddSingularVector
