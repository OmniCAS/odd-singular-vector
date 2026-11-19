/-
`E 1`, `E 2` on the vectors `F_1^a F_2^b V(t) w` (`w` annihilated by the positive generators, of
weight `λ`, in any module), used for the uniqueness of the singular vector.
-/
import OddSingularVector.D21.WtSpace

set_option linter.unusedSimpArgs false

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] (α : K)

variable {M : Type v} [AddCommGroup M] [Module (UD α) M] [Module K M] [IsScalarTower K (UD α) M]

variable {lam : Fin 3 → K} {w : M} (hw : IsPrimitiveD α w) (hwt : HasWeightD α lam w)

include hw hwt in
theorem E_F_V_same {i : Fin 3} {t : Fin 3 → Bool} (ht : t i = true) :
    genD α (.E i) • genD α (.F i) • genD α (.V t) • w = (lam i + 1) • genD α (.V t) • w := by
  rw [smul_E_F, ite_pos' rfl, smul_E_V α hw, ht, ite_pos' rfl, smul_zero, zero_add,
    smul_H_V α hwt, ht]
  simp [sgnD]

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem E_F_ne {i j : Fin 3} (h : i ≠ j) (X : M) :
    genD α (.E i) • genD α (.F j) • X = genD α (.F j) • genD α (.E i) • X := by
  rw [smul_E_F, ite_neg' h, add_zero]

omit [Module K M] [IsScalarTower K (UD α) M] in
include hw in
theorem E_V_false {i : Fin 3} {t : Fin 3 → Bool} (ht : t i = false) :
    genD α (.E i) • genD α (.V t) • w = genD α (.V (Function.update t i true)) • w := by
  rw [smul_E_V α hw, ht]
  rfl

omit [Module K M] [IsScalarTower K (UD α) M] in
include hw in
theorem E_V_true {i : Fin 3} {t : Fin 3 → Bool} (ht : t i = true) :
    genD α (.E i) • genD α (.V t) • w = 0 := by
  rw [smul_E_V α hw, ht]
  rfl

include hw hwt in
theorem E_F_w (i : Fin 3) : genD α (.E i) • genD α (.F i) • w = lam i • w := by
  rw [smul_E_F, ite_pos' rfl, hw (.E i) trivial, smul_zero, zero_add, hasWeightD_apply α hwt]

include hw in
/-- `E 1` on `F_2 V(-,+,+) w` is zero. -/
theorem E1_F2_V_ftt : genD α (.E 1) • genD α (.F 2) • genD α (.V ![false, true, true]) • w = 0 := by
  rw [E_F_ne α (by decide : (1 : Fin 3) ≠ 2), E_V_true α hw rfl, smul_zero]

include hw in
theorem E2_F1_V_ftt : genD α (.E 2) • genD α (.F 1) • genD α (.V ![false, true, true]) • w = 0 := by
  rw [E_F_ne α (by decide : (2 : Fin 3) ≠ 1), E_V_true α hw rfl, smul_zero]

include hw hwt in
theorem E1_F1F2_V_ftt : genD α (.E 1) • genD α (.F 1) • genD α (.F 2) • genD α (.V ![false, true, true]) • w
    = (lam 1 + 1) • genD α (.F 2) • genD α (.V ![false, true, true]) • w := by
  rw [smul_E_F, ite_pos' rfl, E1_F2_V_ftt α hw, smul_zero, zero_add, smul_H_F, ite_neg' (by decide),
    add_zero, smul_H_V α hwt]
  simp [sgnD, genD_smul_comm_K]

include hw hwt in
theorem E2_F1F2_V_ftt : genD α (.E 2) • genD α (.F 1) • genD α (.F 2) • genD α (.V ![false, true, true]) • w
    = (lam 2 + 1) • genD α (.F 1) • genD α (.V ![false, true, true]) • w := by
  rw [E_F_ne α (by decide : (2 : Fin 3) ≠ 1), E_F_V_same α hw hwt (i := 2) rfl, genD_smul_comm_K]

include hw in
theorem E1_F2_V_fft : genD α (.E 1) • genD α (.F 2) • genD α (.V ![false, false, true]) • w
    = genD α (.F 2) • genD α (.V ![false, true, true]) • w := by
  rw [E_F_ne α (by decide : (1 : Fin 3) ≠ 2), E_V_false α hw (i := 1) rfl,
    show Function.update ![false, false, true] 1 true = ![false, true, true] by decide]

include hw in
theorem E2_F1_V_ftf : genD α (.E 2) • genD α (.F 1) • genD α (.V ![false, true, false]) • w
    = genD α (.F 1) • genD α (.V ![false, true, true]) • w := by
  rw [E_F_ne α (by decide : (2 : Fin 3) ≠ 1), E_V_false α hw (i := 2) rfl,
    show Function.update ![false, true, false] 2 true = ![false, true, true] by decide]

include hw in
theorem E1_V_fff : genD α (.E 1) • genD α (.V ![false, false, false]) • w
    = genD α (.V ![false, true, false]) • w := by
  rw [E_V_false α hw (i := 1) rfl,
    show Function.update ![false, false, false] 1 true = ![false, true, false] by decide]

include hw in
theorem E2_V_fff : genD α (.E 2) • genD α (.V ![false, false, false]) • w
    = genD α (.V ![false, false, true]) • w := by
  rw [E_V_false α hw (i := 2) rfl,
    show Function.update ![false, false, false] 2 true = ![false, false, true] by decide]

include hw in
theorem E1_V_fft : genD α (.E 1) • genD α (.V ![false, false, true]) • w
    = genD α (.V ![false, true, true]) • w := by
  rw [E_V_false α hw (i := 1) rfl,
    show Function.update ![false, false, true] 1 true = ![false, true, true] by decide]

include hw in
theorem E2_V_ftf : genD α (.E 2) • genD α (.V ![false, true, false]) • w
    = genD α (.V ![false, true, true]) • w := by
  rw [E_V_false α hw (i := 2) rfl,
    show Function.update ![false, true, false] 2 true = ![false, true, true] by decide]

end OddSingularVector
