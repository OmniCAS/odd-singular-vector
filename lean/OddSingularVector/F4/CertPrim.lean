import OddSingularVector.F4.Basic

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace OddSingularVector

universe u v

variable {K : Type u} [Field K] [CharZero K]
variable {M : Type v} [AddCommGroup M] [Module (UF4 K) M] [Module K M] [IsScalarTower K (UF4 K) M]

theorem bsF_14_15p (X : M) :
    genF K (.G (.T 0 1)) • genF K (.G (.T 1 2)) • X
      = genF K (.G (.T 1 2)) • genF K (.G (.T 0 1)) • X + (1 : K) • genF K (.G (.T 0 2)) • X := by
  rw [bsF_list _ _ [(11, 2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtF_0, genAtF_1, genAtF_2, genAtF_3, genAtF_4, genAtF_5, genAtF_6, genAtF_7, genAtF_8, genAtF_9, genAtF_10, genAtF_11, genAtF_12, genAtF_13, genAtF_14, genAtF_15, genAtF_16, genAtF_17, genAtF_18, genAtF_19, genAtF_20, genAtF_21, genAtF_22, genAtF_23, genAtF_24, genAtF_25, genAtF_26, genAtF_27, genAtF_28, genAtF_29, genAtF_30, genAtF_31, genAtF_32, genAtF_33, genAtF_34, genAtF_35, genAtF_36, genAtF_37, genAtF_38, genAtF_39, sgF, gparF, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsF_15_16p (X : M) :
    genF K (.G (.T 1 2)) • genF K (.G (.Rp 2)) • X
      = genF K (.G (.Rp 2)) • genF K (.G (.T 1 2)) • X + (1 : K) • genF K (.G (.Rp 1)) • X := by
  rw [bsF_list _ _ [(12, 2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtF_0, genAtF_1, genAtF_2, genAtF_3, genAtF_4, genAtF_5, genAtF_6, genAtF_7, genAtF_8, genAtF_9, genAtF_10, genAtF_11, genAtF_12, genAtF_13, genAtF_14, genAtF_15, genAtF_16, genAtF_17, genAtF_18, genAtF_19, genAtF_20, genAtF_21, genAtF_22, genAtF_23, genAtF_24, genAtF_25, genAtF_26, genAtF_27, genAtF_28, genAtF_29, genAtF_30, genAtF_31, genAtF_32, genAtF_33, genAtF_34, genAtF_35, genAtF_36, genAtF_37, genAtF_38, genAtF_39, sgF, gparF, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsF_16_17p (X : M) :
    genF K (.G (.Rp 2)) • genF K (.V ![false, false, false] false) • X
      = genF K (.V ![false, false, false] false) • genF K (.G (.Rp 2)) • X + (1 : K) • genF K (.V ![false, false, true] false) • X := by
  rw [bsF_list _ _ [(13, 2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtF_0, genAtF_1, genAtF_2, genAtF_3, genAtF_4, genAtF_5, genAtF_6, genAtF_7, genAtF_8, genAtF_9, genAtF_10, genAtF_11, genAtF_12, genAtF_13, genAtF_14, genAtF_15, genAtF_16, genAtF_17, genAtF_18, genAtF_19, genAtF_20, genAtF_21, genAtF_22, genAtF_23, genAtF_24, genAtF_25, genAtF_26, genAtF_27, genAtF_28, genAtF_29, genAtF_30, genAtF_31, genAtF_32, genAtF_33, genAtF_34, genAtF_35, genAtF_36, genAtF_37, genAtF_38, genAtF_39, sgF, gparF, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsF_16_11p (X : M) :
    genF K (.G (.Rp 2)) • genF K (.G (.T 0 2)) • X
      = genF K (.G (.T 0 2)) • genF K (.G (.Rp 2)) • X + (-1 : K) • genF K (.G (.Rp 0)) • X := by
  rw [bsF_list _ _ [(9, -2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtF_0, genAtF_1, genAtF_2, genAtF_3, genAtF_4, genAtF_5, genAtF_6, genAtF_7, genAtF_8, genAtF_9, genAtF_10, genAtF_11, genAtF_12, genAtF_13, genAtF_14, genAtF_15, genAtF_16, genAtF_17, genAtF_18, genAtF_19, genAtF_20, genAtF_21, genAtF_22, genAtF_23, genAtF_24, genAtF_25, genAtF_26, genAtF_27, genAtF_28, genAtF_29, genAtF_30, genAtF_31, genAtF_32, genAtF_33, genAtF_34, genAtF_35, genAtF_36, genAtF_37, genAtF_38, genAtF_39, sgF, gparF, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsF_16_12p (X : M) :
    genF K (.G (.Rp 2)) • genF K (.G (.Rp 1)) • X
      = genF K (.G (.Rp 1)) • genF K (.G (.Rp 2)) • X + (1 : K) • genF K (.G (.P 1 2 (by decide))) • X := by
  rw [bsF_list _ _ [(8, 2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtF_0, genAtF_1, genAtF_2, genAtF_3, genAtF_4, genAtF_5, genAtF_6, genAtF_7, genAtF_8, genAtF_9, genAtF_10, genAtF_11, genAtF_12, genAtF_13, genAtF_14, genAtF_15, genAtF_16, genAtF_17, genAtF_18, genAtF_19, genAtF_20, genAtF_21, genAtF_22, genAtF_23, genAtF_24, genAtF_25, genAtF_26, genAtF_27, genAtF_28, genAtF_29, genAtF_30, genAtF_31, genAtF_32, genAtF_33, genAtF_34, genAtF_35, genAtF_36, genAtF_37, genAtF_38, genAtF_39, sgF, gparF, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsF_17_12p (X : M) :
    genF K (.V ![false, false, false] false) • genF K (.G (.Rp 1)) • X
      = genF K (.G (.Rp 1)) • genF K (.V ![false, false, false] false) • X + (-1 : K) • genF K (.V ![false, true, false] false) • X := by
  rw [bsF_list _ _ [(10, -2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtF_0, genAtF_1, genAtF_2, genAtF_3, genAtF_4, genAtF_5, genAtF_6, genAtF_7, genAtF_8, genAtF_9, genAtF_10, genAtF_11, genAtF_12, genAtF_13, genAtF_14, genAtF_15, genAtF_16, genAtF_17, genAtF_18, genAtF_19, genAtF_20, genAtF_21, genAtF_22, genAtF_23, genAtF_24, genAtF_25, genAtF_26, genAtF_27, genAtF_28, genAtF_29, genAtF_30, genAtF_31, genAtF_32, genAtF_33, genAtF_34, genAtF_35, genAtF_36, genAtF_37, genAtF_38, genAtF_39, sgF, gparF, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsF_17_9p (X : M) :
    genF K (.V ![false, false, false] false) • genF K (.G (.Rp 0)) • X
      = genF K (.G (.Rp 0)) • genF K (.V ![false, false, false] false) • X + (-1 : K) • genF K (.V ![true, false, false] false) • X := by
  rw [bsF_list _ _ [(7, -2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtF_0, genAtF_1, genAtF_2, genAtF_3, genAtF_4, genAtF_5, genAtF_6, genAtF_7, genAtF_8, genAtF_9, genAtF_10, genAtF_11, genAtF_12, genAtF_13, genAtF_14, genAtF_15, genAtF_16, genAtF_17, genAtF_18, genAtF_19, genAtF_20, genAtF_21, genAtF_22, genAtF_23, genAtF_24, genAtF_25, genAtF_26, genAtF_27, genAtF_28, genAtF_29, genAtF_30, genAtF_31, genAtF_32, genAtF_33, genAtF_34, genAtF_35, genAtF_36, genAtF_37, genAtF_38, genAtF_39, sgF, gparF, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsF_17_8p (X : M) :
    genF K (.V ![false, false, false] false) • genF K (.G (.P 1 2 (by decide))) • X
      = genF K (.G (.P 1 2 (by decide))) • genF K (.V ![false, false, false] false) • X + (-2 : K) • genF K (.V ![false, true, true] false) • X := by
  rw [bsF_list _ _ [(6, -4)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtF_0, genAtF_1, genAtF_2, genAtF_3, genAtF_4, genAtF_5, genAtF_6, genAtF_7, genAtF_8, genAtF_9, genAtF_10, genAtF_11, genAtF_12, genAtF_13, genAtF_14, genAtF_15, genAtF_16, genAtF_17, genAtF_18, genAtF_19, genAtF_20, genAtF_21, genAtF_22, genAtF_23, genAtF_24, genAtF_25, genAtF_26, genAtF_27, genAtF_28, genAtF_29, genAtF_30, genAtF_31, genAtF_32, genAtF_33, genAtF_34, genAtF_35, genAtF_36, genAtF_37, genAtF_38, genAtF_39, sgF, gparF, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsF_14_8p (X : M) :
    genF K (.G (.T 0 1)) • genF K (.G (.P 1 2 (by decide))) • X
      = genF K (.G (.P 1 2 (by decide))) • genF K (.G (.T 0 1)) • X + (1 : K) • genF K (.G (.P 0 2 (by decide))) • X := by
  rw [bsF_list _ _ [(5, 2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtF_0, genAtF_1, genAtF_2, genAtF_3, genAtF_4, genAtF_5, genAtF_6, genAtF_7, genAtF_8, genAtF_9, genAtF_10, genAtF_11, genAtF_12, genAtF_13, genAtF_14, genAtF_15, genAtF_16, genAtF_17, genAtF_18, genAtF_19, genAtF_20, genAtF_21, genAtF_22, genAtF_23, genAtF_24, genAtF_25, genAtF_26, genAtF_27, genAtF_28, genAtF_29, genAtF_30, genAtF_31, genAtF_32, genAtF_33, genAtF_34, genAtF_35, genAtF_36, genAtF_37, genAtF_38, genAtF_39, sgF, gparF, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsF_14_6p (X : M) :
    genF K (.G (.T 0 1)) • genF K (.V ![false, true, true] false) • X
      = genF K (.V ![false, true, true] false) • genF K (.G (.T 0 1)) • X + (1 : K) • genF K (.V ![true, false, true] false) • X := by
  rw [bsF_list _ _ [(4, 2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtF_0, genAtF_1, genAtF_2, genAtF_3, genAtF_4, genAtF_5, genAtF_6, genAtF_7, genAtF_8, genAtF_9, genAtF_10, genAtF_11, genAtF_12, genAtF_13, genAtF_14, genAtF_15, genAtF_16, genAtF_17, genAtF_18, genAtF_19, genAtF_20, genAtF_21, genAtF_22, genAtF_23, genAtF_24, genAtF_25, genAtF_26, genAtF_27, genAtF_28, genAtF_29, genAtF_30, genAtF_31, genAtF_32, genAtF_33, genAtF_34, genAtF_35, genAtF_36, genAtF_37, genAtF_38, genAtF_39, sgF, gparF, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsF_15_5p (X : M) :
    genF K (.G (.T 1 2)) • genF K (.G (.P 0 2 (by decide))) • X
      = genF K (.G (.P 0 2 (by decide))) • genF K (.G (.T 1 2)) • X + (1 : K) • genF K (.G (.P 0 1 (by decide))) • X := by
  rw [bsF_list _ _ [(3, 2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtF_0, genAtF_1, genAtF_2, genAtF_3, genAtF_4, genAtF_5, genAtF_6, genAtF_7, genAtF_8, genAtF_9, genAtF_10, genAtF_11, genAtF_12, genAtF_13, genAtF_14, genAtF_15, genAtF_16, genAtF_17, genAtF_18, genAtF_19, genAtF_20, genAtF_21, genAtF_22, genAtF_23, genAtF_24, genAtF_25, genAtF_26, genAtF_27, genAtF_28, genAtF_29, genAtF_30, genAtF_31, genAtF_32, genAtF_33, genAtF_34, genAtF_35, genAtF_36, genAtF_37, genAtF_38, genAtF_39, sgF, gparF, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsF_15_4p (X : M) :
    genF K (.G (.T 1 2)) • genF K (.V ![true, false, true] false) • X
      = genF K (.V ![true, false, true] false) • genF K (.G (.T 1 2)) • X + (1 : K) • genF K (.V ![true, true, false] false) • X := by
  rw [bsF_list _ _ [(2, 2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtF_0, genAtF_1, genAtF_2, genAtF_3, genAtF_4, genAtF_5, genAtF_6, genAtF_7, genAtF_8, genAtF_9, genAtF_10, genAtF_11, genAtF_12, genAtF_13, genAtF_14, genAtF_15, genAtF_16, genAtF_17, genAtF_18, genAtF_19, genAtF_20, genAtF_21, genAtF_22, genAtF_23, genAtF_24, genAtF_25, genAtF_26, genAtF_27, genAtF_28, genAtF_29, genAtF_30, genAtF_31, genAtF_32, genAtF_33, genAtF_34, genAtF_35, genAtF_36, genAtF_37, genAtF_38, genAtF_39, sgF, gparF, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsF_16_2p (X : M) :
    genF K (.G (.Rp 2)) • genF K (.V ![true, true, false] false) • X
      = genF K (.V ![true, true, false] false) • genF K (.G (.Rp 2)) • X + (1 : K) • genF K (.V ![true, true, true] false) • X := by
  rw [bsF_list _ _ [(1, 2)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtF_0, genAtF_1, genAtF_2, genAtF_3, genAtF_4, genAtF_5, genAtF_6, genAtF_7, genAtF_8, genAtF_9, genAtF_10, genAtF_11, genAtF_12, genAtF_13, genAtF_14, genAtF_15, genAtF_16, genAtF_17, genAtF_18, genAtF_19, genAtF_20, genAtF_21, genAtF_22, genAtF_23, genAtF_24, genAtF_25, genAtF_26, genAtF_27, genAtF_28, genAtF_29, genAtF_30, genAtF_31, genAtF_32, genAtF_33, genAtF_34, genAtF_35, genAtF_36, genAtF_37, genAtF_38, genAtF_39, sgF, gparF, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

theorem bsF_17_1p (X : M) :
    genF K (.V ![false, false, false] false) • genF K (.V ![true, true, true] false) • X
      = -(genF K (.V ![true, true, true] false) • genF K (.V ![false, false, false] false) • X) + (3 : K) • genF K (.E) • X := by
  rw [bsF_list _ _ [(0, 6)] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add,
    smul_smul, genAtF_0, genAtF_1, genAtF_2, genAtF_3, genAtF_4, genAtF_5, genAtF_6, genAtF_7, genAtF_8, genAtF_9, genAtF_10, genAtF_11, genAtF_12, genAtF_13, genAtF_14, genAtF_15, genAtF_16, genAtF_17, genAtF_18, genAtF_19, genAtF_20, genAtF_21, genAtF_22, genAtF_23, genAtF_24, genAtF_25, genAtF_26, genAtF_27, genAtF_28, genAtF_29, genAtF_30, genAtF_31, genAtF_32, genAtF_33, genAtF_34, genAtF_35, genAtF_36, genAtF_37, genAtF_38, genAtF_39, sgF, gparF, Bool.and_false, Bool.false_and, Bool.and_self,
    ite_false, ite_true, Bool.false_eq_true, one_smul, neg_one_smul]
  try norm_num
  try abel

/-- A vector annihilated by `E_1 = T 0 1`, `E_2 = T 1 2`, `E_3 = Rp 2` and `e_* = V ![false, false, false] false` is annihilated by all the positive generators. -/
theorem primF_of_simple {X : M} (h1 : genF K (.G (.T 0 1)) • X = 0)
    (h2 : genF K (.G (.T 1 2)) • X = 0) (h3 : genF K (.G (.Rp 2)) • X = 0)
    (hs : genF K (.V ![false, false, false] false) • X = 0) : IsPrimitiveF K X := by
  have k0 : genF K (.G (.T 0 2)) • X = 0 := by
    have e := bsF_14_15p (K := K) X
    rw [h2, smul_zero, h1, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k1 : genF K (.G (.Rp 1)) • X = 0 := by
    have e := bsF_15_16p (K := K) X
    rw [h3, smul_zero, h2, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k2 : genF K (.V ![false, false, true] false) • X = 0 := by
    have e := bsF_16_17p (K := K) X
    rw [hs, smul_zero, h3, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k3 : genF K (.G (.Rp 0)) • X = 0 := by
    have e := bsF_16_11p (K := K) X
    rw [k0, smul_zero, h3, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k4 : genF K (.G (.P 1 2 (by decide))) • X = 0 := by
    have e := bsF_16_12p (K := K) X
    rw [k1, smul_zero, h3, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k5 : genF K (.V ![false, true, false] false) • X = 0 := by
    have e := bsF_17_12p (K := K) X
    rw [k1, smul_zero, hs, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k6 : genF K (.V ![true, false, false] false) • X = 0 := by
    have e := bsF_17_9p (K := K) X
    rw [k3, smul_zero, hs, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k7 : genF K (.V ![false, true, true] false) • X = 0 := by
    have e := bsF_17_8p (K := K) X
    rw [k4, smul_zero, hs, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k8 : genF K (.G (.P 0 2 (by decide))) • X = 0 := by
    have e := bsF_14_8p (K := K) X
    rw [k4, smul_zero, h1, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k9 : genF K (.V ![true, false, true] false) • X = 0 := by
    have e := bsF_14_6p (K := K) X
    rw [k7, smul_zero, h1, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k10 : genF K (.G (.P 0 1 (by decide))) • X = 0 := by
    have e := bsF_15_5p (K := K) X
    rw [k8, smul_zero, h2, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k11 : genF K (.V ![true, true, false] false) • X = 0 := by
    have e := bsF_15_4p (K := K) X
    rw [k9, smul_zero, h2, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k12 : genF K (.V ![true, true, true] false) • X = 0 := by
    have e := bsF_16_2p (K := K) X
    rw [k11, smul_zero, h3, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have k13 : genF K (.E) • X = 0 := by
    have e := bsF_17_1p (K := K) X
    rw [k12, smul_zero, hs, smul_zero] at e
    simp only [neg_zero, zero_add] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  intro g hg
  rw [isPosF_iff] at hg
  have e : ∀ n, n < 18 → genF K (genAtF n) • X = 0 := by
    intro n hn
    interval_cases n
    · rw [genAtF_0]; exact k13
    · rw [genAtF_1]; exact k12
    · rw [genAtF_2]; exact k11
    · rw [genAtF_3]; exact k10
    · rw [genAtF_4]; exact k9
    · rw [genAtF_5]; exact k8
    · rw [genAtF_6]; exact k7
    · rw [genAtF_7]; exact k6
    · rw [genAtF_8]; exact k4
    · rw [genAtF_9]; exact k3
    · rw [genAtF_10]; exact k5
    · rw [genAtF_11]; exact k0
    · rw [genAtF_12]; exact k1
    · rw [genAtF_13]; exact k2
    · rw [genAtF_14]; exact h1
    · rw [genAtF_15]; exact h2
    · rw [genAtF_16]; exact h3
    · rw [genAtF_17]; exact hs
  have := e (posNF g) hg
  rwa [genAtF_posNF] at this

end OddSingularVector
