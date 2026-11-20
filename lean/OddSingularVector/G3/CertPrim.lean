import OddSingularVector.G3.Basic

set_option linter.unusedSimpArgs false

namespace OddSingularVector

universe u v

variable {K : Type u} [Field K] [CharZero K]
variable {M : Type v} [AddCommGroup M] [Module (UG K) M] [Module K M] [IsScalarTower K (UG K) M]

theorem bsG_12_11 (X : M) :
    genG K (.G (.S false 0)) • genG K (.G (.L 1 0 (by decide))) • X
      = genG K (.G (.L 1 0 (by decide))) • genG K (.G (.S false 0)) • X + (-1 : K) • genG K (.G (.S false 1)) • X := by
  rw [bsG_list _ _ [(9, -2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtG_0, genAtG_1, genAtG_2, genAtG_3, genAtG_4, genAtG_5, genAtG_6, genAtG_7, genAtG_8, genAtG_9, genAtG_10, genAtG_11, genAtG_12, genAtG_13, genAtG_14, genAtG_15, genAtG_16, genAtG_17, genAtG_18, genAtG_19, genAtG_20, genAtG_21, genAtG_22, genAtG_23, genAtG_24, genAtG_25, genAtG_26, genAtG_27, genAtG_28, genAtG_29, genAtG_30, sgG, gparG, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsG_12_13 (X : M) :
    genG K (.G (.S false 0)) • genG K (.V (some (false, 2)) false) • X
      = genG K (.V (some (false, 2)) false) • genG K (.G (.S false 0)) • X + (1 : K) • genG K (.V (some (true, 1)) false) • X := by
  rw [bsG_list _ _ [(10, 2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtG_0, genAtG_1, genAtG_2, genAtG_3, genAtG_4, genAtG_5, genAtG_6, genAtG_7, genAtG_8, genAtG_9, genAtG_10, genAtG_11, genAtG_12, genAtG_13, genAtG_14, genAtG_15, genAtG_16, genAtG_17, genAtG_18, genAtG_19, genAtG_20, genAtG_21, genAtG_22, genAtG_23, genAtG_24, genAtG_25, genAtG_26, genAtG_27, genAtG_28, genAtG_29, genAtG_30, sgG, gparG, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsG_11_10 (X : M) :
    genG K (.G (.L 1 0 (by decide))) • genG K (.V (some (true, 1)) false) • X
      = genG K (.V (some (true, 1)) false) • genG K (.G (.L 1 0 (by decide))) • X + (-1 : K) • genG K (.V (some (true, 0)) false) • X := by
  rw [bsG_list _ _ [(8, -2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtG_0, genAtG_1, genAtG_2, genAtG_3, genAtG_4, genAtG_5, genAtG_6, genAtG_7, genAtG_8, genAtG_9, genAtG_10, genAtG_11, genAtG_12, genAtG_13, genAtG_14, genAtG_15, genAtG_16, genAtG_17, genAtG_18, genAtG_19, genAtG_20, genAtG_21, genAtG_22, genAtG_23, genAtG_24, genAtG_25, genAtG_26, genAtG_27, genAtG_28, genAtG_29, genAtG_30, sgG, gparG, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsG_12_9 (X : M) :
    genG K (.G (.S false 0)) • genG K (.G (.S false 1)) • X
      = genG K (.G (.S false 1)) • genG K (.G (.S false 0)) • X + (-2 : K) • genG K (.G (.S true 2)) • X := by
  rw [bsG_list _ _ [(7, -4)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtG_0, genAtG_1, genAtG_2, genAtG_3, genAtG_4, genAtG_5, genAtG_6, genAtG_7, genAtG_8, genAtG_9, genAtG_10, genAtG_11, genAtG_12, genAtG_13, genAtG_14, genAtG_15, genAtG_16, genAtG_17, genAtG_18, genAtG_19, genAtG_20, genAtG_21, genAtG_22, genAtG_23, genAtG_24, genAtG_25, genAtG_26, genAtG_27, genAtG_28, genAtG_29, genAtG_30, sgG, gparG, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsG_12_8 (X : M) :
    genG K (.G (.S false 0)) • genG K (.V (some (true, 0)) false) • X
      = genG K (.V (some (true, 0)) false) • genG K (.G (.S false 0)) • X + (-1 : K) • genG K (.V none false) • X := by
  rw [bsG_list _ _ [(6, -2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtG_0, genAtG_1, genAtG_2, genAtG_3, genAtG_4, genAtG_5, genAtG_6, genAtG_7, genAtG_8, genAtG_9, genAtG_10, genAtG_11, genAtG_12, genAtG_13, genAtG_14, genAtG_15, genAtG_16, genAtG_17, genAtG_18, genAtG_19, genAtG_20, genAtG_21, genAtG_22, genAtG_23, genAtG_24, genAtG_25, genAtG_26, genAtG_27, genAtG_28, genAtG_29, genAtG_30, sgG, gparG, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsG_9_7 (X : M) :
    genG K (.G (.S false 1)) • genG K (.G (.S true 2)) • X
      = genG K (.G (.S true 2)) • genG K (.G (.S false 1)) • X + ((-3 : K) / 2) • genG K (.G (.L 1 2 (by decide))) • X := by
  rw [bsG_list _ _ [(3, -3)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtG_0, genAtG_1, genAtG_2, genAtG_3, genAtG_4, genAtG_5, genAtG_6, genAtG_7, genAtG_8, genAtG_9, genAtG_10, genAtG_11, genAtG_12, genAtG_13, genAtG_14, genAtG_15, genAtG_16, genAtG_17, genAtG_18, genAtG_19, genAtG_20, genAtG_21, genAtG_22, genAtG_23, genAtG_24, genAtG_25, genAtG_26, genAtG_27, genAtG_28, genAtG_29, genAtG_30, sgG, gparG, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsG_9_6 (X : M) :
    genG K (.G (.S false 1)) • genG K (.V none false) • X
      = genG K (.V none false) • genG K (.G (.S false 1)) • X + (1 : K) • genG K (.V (some (false, 1)) false) • X := by
  rw [bsG_list _ _ [(2, 2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtG_0, genAtG_1, genAtG_2, genAtG_3, genAtG_4, genAtG_5, genAtG_6, genAtG_7, genAtG_8, genAtG_9, genAtG_10, genAtG_11, genAtG_12, genAtG_13, genAtG_14, genAtG_15, genAtG_16, genAtG_17, genAtG_18, genAtG_19, genAtG_20, genAtG_21, genAtG_22, genAtG_23, genAtG_24, genAtG_25, genAtG_26, genAtG_27, genAtG_28, genAtG_29, genAtG_30, sgG, gparG, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsG_10_7 (X : M) :
    genG K (.V (some (true, 1)) false) • genG K (.G (.S true 2)) • X
      = genG K (.G (.S true 2)) • genG K (.V (some (true, 1)) false) • X + ((-1 : K) / 2) • genG K (.V (some (false, 0)) false) • X := by
  rw [bsG_list _ _ [(4, -1)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtG_0, genAtG_1, genAtG_2, genAtG_3, genAtG_4, genAtG_5, genAtG_6, genAtG_7, genAtG_8, genAtG_9, genAtG_10, genAtG_11, genAtG_12, genAtG_13, genAtG_14, genAtG_15, genAtG_16, genAtG_17, genAtG_18, genAtG_19, genAtG_20, genAtG_21, genAtG_22, genAtG_23, genAtG_24, genAtG_25, genAtG_26, genAtG_27, genAtG_28, genAtG_29, genAtG_30, sgG, gparG, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsG_10_3 (X : M) :
    genG K (.V (some (true, 1)) false) • genG K (.G (.L 1 2 (by decide))) • X
      = genG K (.G (.L 1 2 (by decide))) • genG K (.V (some (true, 1)) false) • X + (1 : K) • genG K (.V (some (true, 2)) false) • X := by
  rw [bsG_list _ _ [(1, 2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtG_0, genAtG_1, genAtG_2, genAtG_3, genAtG_4, genAtG_5, genAtG_6, genAtG_7, genAtG_8, genAtG_9, genAtG_10, genAtG_11, genAtG_12, genAtG_13, genAtG_14, genAtG_15, genAtG_16, genAtG_17, genAtG_18, genAtG_19, genAtG_20, genAtG_21, genAtG_22, genAtG_23, genAtG_24, genAtG_25, genAtG_26, genAtG_27, genAtG_28, genAtG_29, genAtG_30, sgG, gparG, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsG_10_2 (X : M) :
    genG K (.V (some (true, 1)) false) • genG K (.V (some (false, 1)) false) • X
      = -(genG K (.V (some (false, 1)) false) • genG K (.V (some (true, 1)) false) • X) + (2 : K) • genG K (.E) • X := by
  rw [bsG_list _ _ [(0, 4)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtG_0, genAtG_1, genAtG_2, genAtG_3, genAtG_4, genAtG_5, genAtG_6, genAtG_7, genAtG_8, genAtG_9, genAtG_10, genAtG_11, genAtG_12, genAtG_13, genAtG_14, genAtG_15, genAtG_16, genAtG_17, genAtG_18, genAtG_19, genAtG_20, genAtG_21, genAtG_22, genAtG_23, genAtG_24, genAtG_25, genAtG_26, genAtG_27, genAtG_28, genAtG_29, genAtG_30, sgG, gparG, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsG_12_7 (X : M) :
    genG K (.G (.S false 0)) • genG K (.G (.S true 2)) • X
      = genG K (.G (.S true 2)) • genG K (.G (.S false 0)) • X + ((-3 : K) / 2) • genG K (.G (.L 0 2 (by decide))) • X := by
  rw [bsG_list _ _ [(5, -3)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtG_0, genAtG_1, genAtG_2, genAtG_3, genAtG_4, genAtG_5, genAtG_6, genAtG_7, genAtG_8, genAtG_9, genAtG_10, genAtG_11, genAtG_12, genAtG_13, genAtG_14, genAtG_15, genAtG_16, genAtG_17, genAtG_18, genAtG_19, genAtG_20, genAtG_21, genAtG_22, genAtG_23, genAtG_24, genAtG_25, genAtG_26, genAtG_27, genAtG_28, genAtG_29, genAtG_30, sgG, gparG, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

/-- A vector annihilated by `E_1 = S false 0`, `E_2 = L 1 0` and `e_* = V (some (false, 2)) false` is annihilated by all the positive generators. -/
theorem primG_of_simple {X : M} (h1 : genG K (.G (.S false 0)) • X = 0)
    (h2 : genG K (.G (.L 1 0 (by decide))) • X = 0)
    (hs : genG K (.V (some (false, 2)) false) • X = 0) : IsPrimitiveG K X := by
  have k0 : genG K (.G (.S false 1)) • X = 0 := by
    have e := bsG_12_11 (K := K) X
    rw [h2, smul_zero, h1, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k1 : genG K (.V (some (true, 1)) false) • X = 0 := by
    have e := bsG_12_13 (K := K) X
    rw [hs, smul_zero, h1, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k2 : genG K (.V (some (true, 0)) false) • X = 0 := by
    have e := bsG_11_10 (K := K) X
    rw [k1, smul_zero, h2, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k3 : genG K (.G (.S true 2)) • X = 0 := by
    have e := bsG_12_9 (K := K) X
    rw [k0, smul_zero, h1, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k4 : genG K (.V none false) • X = 0 := by
    have e := bsG_12_8 (K := K) X
    rw [k2, smul_zero, h1, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k5 : genG K (.G (.L 1 2 (by decide))) • X = 0 := by
    have e := bsG_9_7 (K := K) X
    rw [k3, smul_zero, k0, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k6 : genG K (.V (some (false, 1)) false) • X = 0 := by
    have e := bsG_9_6 (K := K) X
    rw [k4, smul_zero, k0, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k7 : genG K (.V (some (false, 0)) false) • X = 0 := by
    have e := bsG_10_7 (K := K) X
    rw [k3, smul_zero, k1, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k8 : genG K (.V (some (true, 2)) false) • X = 0 := by
    have e := bsG_10_3 (K := K) X
    rw [k5, smul_zero, k1, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k9 : genG K (.E) • X = 0 := by
    have e := bsG_10_2 (K := K) X
    rw [k6, smul_zero, k1, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k10 : genG K (.G (.L 0 2 (by decide))) • X = 0 := by
    have e := bsG_12_7 (K := K) X
    rw [k3, smul_zero, h1, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  intro g hg
  rw [isPosG_iff] at hg
  have e : ∀ n, n < 14 → genG K (genAtG n) • X = 0 := by
    intro n hn
    interval_cases n
    · rw [genAtG_0]; exact k9
    · rw [genAtG_1]; exact k8
    · rw [genAtG_2]; exact k6
    · rw [genAtG_3]; exact k5
    · rw [genAtG_4]; exact k7
    · rw [genAtG_5]; exact k10
    · rw [genAtG_6]; exact k4
    · rw [genAtG_7]; exact k3
    · rw [genAtG_8]; exact k2
    · rw [genAtG_9]; exact k0
    · rw [genAtG_10]; exact k1
    · rw [genAtG_11]; exact h2
    · rw [genAtG_12]; exact h1
    · rw [genAtG_13]; exact hs
  have := e (posNG g) hg
  rwa [genAtG_posNG] at this

end OddSingularVector
