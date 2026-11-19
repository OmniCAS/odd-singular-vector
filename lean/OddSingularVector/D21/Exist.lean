/-
The vector of Definition 8.6 for `D(2,1;α)`: its expansion, its weight, and that it is annihilated
by `n⁺` on the hyperplane.

For a vector `w` annihilated by the positive generators and of weight `λ` (in any module), and the
four odd positive roots `β` (`s = (+, ±, ±)`):

* `W_ff`, `W_tf`, `W_ft`, `W_tt`: `W(λ) w` as a combination of `F_1^a F_2^b V(t) w`;
* `E_WD`: `E 0`, `E 1`, `E 2` annihilate `W(λ) w` for every `λ`;
* `estar_WD`: the simple odd root vector `e_* = V(+,-,-)` sends `W(λ) w` to
  `-(2^k atD) F_1^{[s 1]} F_2^{[s 2]} w`, where `atD` is the left side of `AtypicalD`;
* `WD_primitive`, `WD_weight`.
-/
import OddSingularVector.D21.Calc

set_option linter.unusedSimpArgs false

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] (α : K)

variable {M : Type v} [AddCommGroup M] [Module (UD α) M] [Module K M] [IsScalarTower K (UD α) M]

/-- The left side of `AtypicalD`. -/
def atD (lam : Fin 3 → K) (s : Fin 3 → Bool) : K :=
  ∑ i : Fin 3, cD K α i * (lam i + rhoD K i) * sgnD K (s i)

theorem atypicalD_iff (lam : Fin 3 → K) (s : Fin 3 → Bool) : AtypicalD α lam s ↔ atD α lam s = 0 :=
  Iff.rfl

theorem prod_erase_0 (f : Fin 3 → K) : ∏ j ∈ univ.erase (0 : Fin 3), f j = f 1 * f 2 := by
  rw [show univ.erase (0 : Fin 3) = {1, 2} by decide, prod_pair (by decide)]

theorem prod_erase_1 (f : Fin 3 → K) : ∏ j ∈ univ.erase (1 : Fin 3), f j = f 0 * f 2 := by
  rw [show univ.erase (1 : Fin 3) = {0, 2} by decide, prod_pair (by decide)]

theorem prod_erase_2 (f : Fin 3 → K) : ∏ j ∈ univ.erase (2 : Fin 3), f j = f 0 * f 1 := by
  rw [show univ.erase (2 : Fin 3) = {0, 1} by decide, prod_pair (by decide)]

section Vectors

variable {lam : Fin 3 → K} {w : M} (hw : IsPrimitiveD α w) (hwt : HasWeightD α lam w)

omit [Module K M] [IsScalarTower K (UD α) M] in
include hw in
theorem estar_kill : genD α (.V ![true, false, false]) • w = 0 := hw _ rfl

/-! ### The simple odd root vector on `V t • w` -/

include hw hwt in
theorem estar_V_tt : genD α (.V ![true, false, false]) • genD α (.V ![false, true, true]) • w
    = (-(cD K α 0) * lam 0 + cD K α 1 * lam 1 + cD K α 2 * lam 2) • w := by
  rw [smul_V_V, estar_kill α hw, smul_zero, neg_zero, zero_add, bD_V_V, Fin.sum_univ_three,
    prod_erase_0, prod_erase_1, prod_erase_2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, psiD, momU_tf, momU_ft, add_smul, smul_assoc, neg_smul,
    smul_neg]
  rw [hasWeightD_apply α hwt, hasWeightD_apply α hwt, hasWeightD_apply α hwt]
  simp only [smul_smul]
  module

include hw in
theorem estar_V_ft : genD α (.V ![true, false, false]) • genD α (.V ![false, false, true]) • w
    = (2 * cD K α 1) • genD α (.F 1) • w := by
  rw [smul_V_V, estar_kill α hw, smul_zero, neg_zero, zero_add, bD_V_V, Fin.sum_univ_three,
    prod_erase_0, prod_erase_1, prod_erase_2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, psiD, momU_tf, momU_ft, momU_ff, add_smul, smul_assoc,
    neg_smul, smul_neg, mul_zero, zero_mul, zero_smul, zero_add, add_zero, smul_zero]
  simp only [smul_smul]
  generalize genD α (.F _) • w = A
  module

include hw in
theorem estar_V_tf : genD α (.V ![true, false, false]) • genD α (.V ![false, true, false]) • w
    = (2 * cD K α 2) • genD α (.F 2) • w := by
  rw [smul_V_V, estar_kill α hw, smul_zero, neg_zero, zero_add, bD_V_V, Fin.sum_univ_three,
    prod_erase_0, prod_erase_1, prod_erase_2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, psiD, momU_tf, momU_ft, momU_ff, add_smul, smul_assoc,
    neg_smul, smul_neg, mul_zero, zero_mul, zero_smul, zero_add, add_zero, smul_zero]
  simp only [smul_smul]
  generalize genD α (.F _) • w = A
  module

omit [Module K M] [IsScalarTower K (UD α) M] in
include hw in
theorem estar_V_ff : genD α (.V ![true, false, false]) • genD α (.V ![false, false, false]) • w
    = 0 := by
  rw [smul_V_V, estar_kill α hw, smul_zero, neg_zero, zero_add, bD_V_V, Fin.sum_univ_three,
    prod_erase_0, prod_erase_1, prod_erase_2]
  simp [psiD]

/-! ### The expansions of `W(λ) w` -/

variable [CharZero K]

theorem notD_ttt : (fun i => !(![true, true, true] : Fin 3 → Bool) i) = ![false, false, false] := by
  decide

theorem notD_ttf : (fun i => !(![true, true, false] : Fin 3 → Bool) i) = ![false, false, true] := by
  decide

theorem notD_tft : (fun i => !(![true, false, true] : Fin 3 → Bool) i) = ![false, true, false] := by
  decide

theorem notD_tff : (fun i => !(![true, false, false] : Fin 3 → Bool) i) = ![false, true, true] := by
  decide

theorem facD_of_false {s : Fin 3 → Bool} {i : Fin 3} (h : s i = false) : facD α lam s i = 1 := by
  unfold facD
  rw [h]
  rfl

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem W_ff : WD α lam ![true, false, false] • w = genD α (.V ![false, true, true]) • w := by
  unfold WD
  rw [mul_smul, mul_smul, notD_tff, facD_of_false α (i := 1) rfl, facD_of_false α (i := 2) rfl,
    one_smul, one_smul]

include hw hwt in
theorem W_tf : WD α lam ![true, true, false] • w
    = (2 : K) • genD α (.F 1) • genD α (.V ![false, true, true]) • w
      - (2 * (lam 1 + 1)) • genD α (.V ![false, false, true]) • w := by
  unfold WD
  rw [mul_smul, mul_smul, notD_ttf, facD_of_false α (i := 2) rfl, one_smul,
    facD_smul_V α hw hwt (i := 1) rfl rfl,
    show Function.update ![false, false, true] 1 true = ![false, true, true] by decide]

include hw hwt in
theorem W_ft : WD α lam ![true, false, true] • w
    = (2 : K) • genD α (.F 2) • genD α (.V ![false, true, true]) • w
      - (2 * (lam 2 + 1)) • genD α (.V ![false, true, false]) • w := by
  unfold WD
  rw [mul_smul, mul_smul, notD_tft, facD_smul_V α hw hwt (i := 2) rfl rfl,
    show Function.update ![false, true, false] 2 true = ![false, true, true] by decide,
    facD_of_false α (i := 1) rfl, one_smul]

include hw hwt in
theorem W_tt : WD α lam ![true, true, true] • w
    = (4 : K) • genD α (.F 2) • genD α (.F 1) • genD α (.V ![false, true, true]) • w
      - (4 * (lam 1 + 1)) • genD α (.F 2) • genD α (.V ![false, false, true]) • w
      - (4 * (lam 2 + 1)) • genD α (.F 1) • genD α (.V ![false, true, false]) • w
      + (4 * (lam 1 + 1) * (lam 2 + 1)) • genD α (.V ![false, false, false]) • w := by
  unfold WD
  rw [mul_smul, mul_smul, notD_ttt, facD_smul_V α hw hwt (i := 2) rfl rfl,
    show Function.update ![false, false, false] 2 true = ![false, false, true] by decide,
    smul_sub, genD_smul_comm_K, genD_smul_comm_K,
    ← smul_comm_of_commute α (commute_F_facD α lam _ (by decide : (1 : Fin 3) ≠ 2)),
    facD_smul_V α hw hwt (i := 1) rfl rfl, facD_smul_V α hw hwt (i := 1) rfl rfl,
    show Function.update ![false, false, true] 1 true = ![false, true, true] by decide,
    show Function.update ![false, false, false] 1 true = ![false, true, false] by decide]
  simp only [smul_sub, genD_smul_comm_K]
  generalize genD α (.F 2) • genD α (.F 1) • genD α (.V ![false, true, true]) • w = A
  generalize genD α (.F 2) • genD α (.V ![false, false, true]) • w = B
  generalize genD α (.F 1) • genD α (.V ![false, true, false]) • w = C
  generalize genD α (.V ![false, false, false]) • w = D
  module

/-! ### `E 0`, `E 1`, `E 2` annihilate `W(λ) w` -/

include hw hwt in
theorem E_fac_V {s t : Fin 3 → Bool} {i : Fin 3} (ht : t i = !s i) :
    genD α (.E i) • facD α lam s i • genD α (.V t) • w = 0 := by
  cases hs : s i
  · rw [hs] at ht
    rw [facD_of_false α hs, one_smul, smul_E_V α hw, ht]
    rfl
  · rw [hs] at ht
    have ht' : t i = false := ht
    rw [facD_smul_V α hw hwt hs ht', smul_sub, genD_smul_comm_K, genD_smul_comm_K, smul_E_F,
      ite_pos' rfl, smul_E_V α hw i (Function.update t i true), Function.update_self,
      smul_H_V α hwt, Function.update_self, smul_E_V α hw i t, ht']
    simp only [sgnD, ite_true, Bool.false_eq_true, ite_false, smul_zero, zero_add]
    rw [smul_smul]
    generalize genD α (.V (Function.update t i true)) • w = A
    module

include hw hwt in
theorem E_WD {s : Fin 3 → Bool} (hs0 : s 0 = true) (i : Fin 3) :
    genD α (.E i) • WD α lam s • w = 0 := by
  unfold WD
  rw [mul_smul, mul_smul]
  fin_cases i
  · show genD α (.E 0) • _ = 0
    rw [smul_comm_of_commute α (commute_E_facD α lam s (by decide : (1 : Fin 3) ≠ 0)),
      smul_comm_of_commute α (commute_E_facD α lam s (by decide : (2 : Fin 3) ≠ 0)),
      smul_E_V α hw, hs0]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [hw (.V _) (by simp [IsPosD]), smul_zero, smul_zero]
  · show genD α (.E 1) • _ = 0
    rw [smul_comm_of_commute α (commute_facD_facD α lam s (by decide : (2 : Fin 3) ≠ 1)),
      smul_comm_of_commute α (commute_E_facD α lam s (by decide : (2 : Fin 3) ≠ 1)),
      E_fac_V α hw hwt rfl, smul_zero]
  · show genD α (.E 2) • _ = 0
    rw [smul_comm_of_commute α (commute_E_facD α lam s (by decide : (1 : Fin 3) ≠ 2)),
      E_fac_V α hw hwt rfl, smul_zero]

/-! ### The simple odd root vector on `W(λ) w` -/

omit [Module K M] [IsScalarTower K (UD α) M] [CharZero K] in
theorem estar_F {X : M} {i : Fin 3} (hi : i ≠ 0) :
    genD α (.V ![true, false, false]) • genD α (.F i) • X
      = genD α (.F i) • genD α (.V ![true, false, false]) • X := by
  rw [smul_V_F]
  fin_cases i
  · exact absurd rfl hi
  · simp
  · simp

theorem cD_sum : cD K α 0 + cD K α 1 + cD K α 2 = 0 := by
  simp only [cD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

include hw hwt in
theorem estar_W_ff : genD α (.V ![true, false, false]) • WD α lam ![true, false, false] • w
    = -(atD α lam ![true, false, false]) • w := by
  rw [W_ff, estar_V_tt α hw hwt]
  congr 1
  simp [atD, Fin.sum_univ_three, cD, rhoD, sgnD]
  ring

include hw hwt in
theorem estar_W_tf : genD α (.V ![true, false, false]) • WD α lam ![true, true, false] • w
    = -(2 * atD α lam ![true, true, false]) • genD α (.F 1) • w := by
  rw [W_tf α hw hwt, smul_sub, genD_smul_comm_K, genD_smul_comm_K, estar_F α (by decide),
    estar_V_tt α hw hwt, estar_V_ft α hw, genD_smul_comm_K, smul_smul, smul_smul, ← sub_smul]
  congr 1
  simp [atD, Fin.sum_univ_three, cD, rhoD, sgnD]
  ring

include hw hwt in
theorem estar_W_ft : genD α (.V ![true, false, false]) • WD α lam ![true, false, true] • w
    = -(2 * atD α lam ![true, false, true]) • genD α (.F 2) • w := by
  rw [W_ft α hw hwt, smul_sub, genD_smul_comm_K, genD_smul_comm_K, estar_F α (by decide),
    estar_V_tt α hw hwt, estar_V_tf α hw, genD_smul_comm_K, smul_smul, smul_smul, ← sub_smul]
  congr 1
  simp [atD, Fin.sum_univ_three, cD, rhoD, sgnD]
  ring

include hw hwt in
theorem estar_W_tt : genD α (.V ![true, false, false]) • WD α lam ![true, true, true] • w
    = -(4 * atD α lam ![true, true, true]) • genD α (.F 2) • genD α (.F 1) • w := by
  rw [W_tt α hw hwt, genD_smul_smul α (genD α (.F 2)) (genD α (.F 1)) w]
  simp only [smul_add, smul_sub, genD_smul_comm_K]
  rw [estar_F α (by decide : (2 : Fin 3) ≠ 0), estar_F α (by decide : (1 : Fin 3) ≠ 0),
    estar_F α (by decide : (2 : Fin 3) ≠ 0), estar_F α (by decide : (1 : Fin 3) ≠ 0),
    estar_V_tt α hw hwt, estar_V_ft α hw, estar_V_tf α hw, estar_V_ff α hw]
  simp only [smul_zero, genD_smul_comm_K, smul_smul]
  rw [(commute_F_F α 2 1).eq]
  generalize (genD α (.F 2) * genD α (.F 1)) • w = A
  have e : (4 : K) * (-cD K α 0 * lam 0 + cD K α 1 * lam 1 + cD K α 2 * lam 2)
      - 4 * (lam 1 + 1) * (2 * cD K α 1) - 4 * (lam 2 + 1) * (2 * cD K α 2)
      = -(4 * atD α lam ![true, true, true]) := by
    simp [atD, Fin.sum_univ_three, cD, rhoD, sgnD]
    ring
  rw [← e]
  module

/-! ### Primitive on the hyperplane -/

theorem exists_vec3 {s : Fin 3 → Bool} (hs0 : s 0 = true) : ∃ b₁ b₂ : Bool, s = ![true, b₁, b₂] :=
  ⟨s 1, s 2, by funext k; fin_cases k <;> simp [hs0]⟩

include hw hwt in
/-- **On the hyperplane `W(λ) w` is annihilated by `n⁺`.** -/
theorem WD_primitive {s : Fin 3 → Bool} (hs0 : s 0 = true) (hat : AtypicalD α lam s) :
    IsPrimitiveD α (WD α lam s • w) := by
  refine prim_of_simple α (E_WD α hw hwt hs0 0) (E_WD α hw hwt hs0 1) (E_WD α hw hwt hs0 2) ?_
  rw [atypicalD_iff] at hat
  obtain ⟨b₁, b₂, rfl⟩ := exists_vec3 hs0
  cases b₁ <;> cases b₂
  · rw [estar_W_ff α hw hwt, hat, neg_zero, zero_smul]
  · rw [estar_W_ft α hw hwt, hat, mul_zero, neg_zero, zero_smul]
  · rw [estar_W_tf α hw hwt, hat, mul_zero, neg_zero, zero_smul]
  · rw [estar_W_tt α hw hwt, hat, mul_zero, neg_zero, zero_smul]

/-! ### The weight -/

omit [CharZero K] in
theorem HasWeightD.add' {mu : Fin 3 → K} {X Y : M} (hX : HasWeightD α mu X)
    (hY : HasWeightD α mu Y) : HasWeightD α mu (X + Y) := by
  intro i
  rw [smul_add, smul_add, hX i, hY i]

omit [CharZero K] in
theorem HasWeightD.sub' {mu : Fin 3 → K} {X Y : M} (hX : HasWeightD α mu X)
    (hY : HasWeightD α mu Y) : HasWeightD α mu (X - Y) := by
  intro i
  rw [smul_sub, smul_sub, hX i, hY i]

omit [CharZero K] in
theorem HasWeightD.smul' {mu : Fin 3 → K} {X : M} (hX : HasWeightD α mu X) (c : K) :
    HasWeightD α mu (c • X) := by
  intro i
  rw [genD_smul_comm_K, hX i, genD_smul_comm_K]

omit [CharZero K] in
theorem HasWeightD.congr' {mu nu : Fin 3 → K} {X : M} (hX : HasWeightD α mu X) (e : mu = nu) :
    HasWeightD α nu X := e ▸ hX

omit [CharZero K] in
theorem hasWeightD_F {mu : Fin 3 → K} {X : M} (hX : HasWeightD α mu X) (j : Fin 3) :
    HasWeightD α (fun i => mu i - if i = j then 2 else 0) (genD α (.F j) • X) := by
  intro i
  rw [algebraMap_smul, smul_H_F, hasWeightD_apply α hX, genD_smul_comm_K]
  generalize genD α (.F j) • X = A
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    module
  · simp only [h, ite_false, add_zero, sub_zero]

omit [CharZero K] in
include hwt in
theorem hasWeightD_V (t : Fin 3 → Bool) :
    HasWeightD α (fun i => lam i + sgnD K (t i)) (genD α (.V t) • w) := by
  intro i
  rw [algebraMap_smul, smul_H_V α hwt]

include hw hwt in
/-- **`W(λ) w` has weight `λ - β`.** -/
theorem WD_weight {s : Fin 3 → Bool} (hs0 : s 0 = true) :
    HasWeightD α (shiftD lam s) (WD α lam s • w) := by
  obtain ⟨b₁, b₂, rfl⟩ := exists_vec3 hs0
  have hV := hasWeightD_V α hwt
  cases b₁ <;> cases b₂
  · rw [W_ff]
    refine (hV _).congr' α ?_
    funext i; fin_cases i <;> simp [shiftD, sgnD] <;> ring
  · rw [W_ft α hw hwt]
    have h1 : HasWeightD α (shiftD lam ![true, false, true])
        (genD α (.F 2) • genD α (.V ![false, true, true]) • w) :=
      (hasWeightD_F α (hV _) 2).congr' α (by funext i; fin_cases i <;> simp [shiftD, sgnD] <;> ring)
    have h2 : HasWeightD α (shiftD lam ![true, false, true]) (genD α (.V ![false, true, false]) • w) :=
      (hV _).congr' α (by funext i; fin_cases i <;> simp [shiftD, sgnD] <;> ring)
    exact (h1.smul' α _).sub' α (h2.smul' α _)
  · rw [W_tf α hw hwt]
    have h1 : HasWeightD α (shiftD lam ![true, true, false])
        (genD α (.F 1) • genD α (.V ![false, true, true]) • w) :=
      (hasWeightD_F α (hV _) 1).congr' α (by funext i; fin_cases i <;> simp [shiftD, sgnD] <;> ring)
    have h2 : HasWeightD α (shiftD lam ![true, true, false]) (genD α (.V ![false, false, true]) • w) :=
      (hV _).congr' α (by funext i; fin_cases i <;> simp [shiftD, sgnD] <;> ring)
    exact (h1.smul' α _).sub' α (h2.smul' α _)
  · rw [W_tt α hw hwt]
    have h1 : HasWeightD α (shiftD lam ![true, true, true])
        (genD α (.F 2) • genD α (.F 1) • genD α (.V ![false, true, true]) • w) :=
      (hasWeightD_F α (hasWeightD_F α (hV _) 1) 2).congr' α
        (by funext i; fin_cases i <;> simp [shiftD, sgnD] <;> ring)
    have h2 : HasWeightD α (shiftD lam ![true, true, true])
        (genD α (.F 2) • genD α (.V ![false, false, true]) • w) :=
      (hasWeightD_F α (hV _) 2).congr' α (by funext i; fin_cases i <;> simp [shiftD, sgnD] <;> ring)
    have h3 : HasWeightD α (shiftD lam ![true, true, true])
        (genD α (.F 1) • genD α (.V ![false, true, false]) • w) :=
      (hasWeightD_F α (hV _) 1).congr' α (by funext i; fin_cases i <;> simp [shiftD, sgnD] <;> ring)
    have h4 : HasWeightD α (shiftD lam ![true, true, true])
        (genD α (.V ![false, false, false]) • w) :=
      (hV _).congr' α (by funext i; fin_cases i <;> simp [shiftD, sgnD] <;> ring)
    exact (((h1.smul' α _).sub' α (h2.smul' α _)).sub' α (h3.smul' α _)).add' α (h4.smul' α _)

end Vectors

end OddSingularVector
