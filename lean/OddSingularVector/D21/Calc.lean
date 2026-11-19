/-
Commutation rules of `D(2,1;α)` acting on vectors, and the factors of Definition 8.6.

In a module over `UD α`, for a vector `w` annihilated by the positive generators and of weight
`λ`:

* `smul_E_F`, `smul_H_F`, `smul_F_F`, `smul_E_Vx`, `smul_H_Vx`, `smul_V_F`: moving a generator to the
  right past `F j` or `V t`;
* `smul_H_V`, `smul_E_V`: `H i`, `E i` on `V t • w`;
* `casD_smul_V`, `facD_smul_V`: the Casimir element and the factor `facD` on `V t • w` when
  `t i = false`: `facD i (V t w) = 2 F_i V(t[i ↦ +]) w - 2 (λ_i + 1) V t w`;
* `facD_smul_F`: `facD i` commutes with `F j` for `j ≠ i`;
* `prim_of_simple`: a vector annihilated by `E 0`, `E 1`, `E 2` and `V (+,-,-)` is annihilated by
  all the positive generators.
-/
import OddSingularVector.D21.Basic

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] (α : K)

variable {M : Type v} [AddCommGroup M] [Module (UD α) M] [Module K M] [IsScalarTower K (UD α) M]

/-! ### Moving generators to the right -/

section Move

variable (X : M)

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem smul_E_F (i j : Fin 3) :
    genD α (.E i) • genD α (.F j) • X
      = genD α (.F j) • genD α (.E i) • X + (if i = j then genD α (.H i) • X else 0) := by
  rw [smul_smul, genD_mul_even α rfl, add_smul, mul_smul, bD_E_F]
  split_ifs <;> simp

theorem smul_H_F (i j : Fin 3) :
    genD α (.H i) • genD α (.F j) • X
      = genD α (.F j) • genD α (.H i) • X
        + (if i = j then (-2 : K) • genD α (.F j) • X else 0) := by
  rw [smul_smul, genD_mul_even α rfl, add_smul, mul_smul, bD_H_F]
  split_ifs <;> simp [smul_assoc]

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem smul_F_F (i j : Fin 3) :
    genD α (.F i) • genD α (.F j) • X = genD α (.F j) • genD α (.F i) • X := by
  rw [smul_smul, genD_mul_even α rfl, add_smul, mul_smul, bD_F_F, zero_smul, add_zero]

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem smul_E_Vx (i : Fin 3) (t : Fin 3 → Bool) :
    genD α (.E i) • genD α (.V t) • X = genD α (.V t) • genD α (.E i) • X
      + (if t i then 0 else genD α (.V (Function.update t i true)) • X) := by
  rw [smul_smul, genD_mul_even α rfl, add_smul, mul_smul, bD_E_V]
  split_ifs <;> simp

theorem smul_H_Vx (i : Fin 3) (t : Fin 3 → Bool) :
    genD α (.H i) • genD α (.V t) • X
      = genD α (.V t) • genD α (.H i) • X + sgnD K (t i) • genD α (.V t) • X := by
  rw [smul_smul, genD_mul_even α rfl, add_smul, mul_smul, bD_H_V, smul_assoc]

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem smul_V_F (p : Fin 3 → Bool) (i : Fin 3) :
    genD α (.V p) • genD α (.F i) • X = genD α (.F i) • genD α (.V p) • X
      + (if p i then -(genD α (.V (Function.update p i false)) • X) else 0) := by
  rw [smul_smul, genD_mul_even' α _ rfl, add_smul, mul_smul, bD_V_F]
  split_ifs <;> simp [neg_smul]

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem smul_V_V (p t : Fin 3 → Bool) :
    genD α (.V p) • genD α (.V t) • X
      = -(genD α (.V t) • genD α (.V p) • X) + bD α (.V p) (.V t) • X := by
  rw [smul_smul, genD_mul_VV, add_smul, neg_smul, mul_smul]

end Move

/-! ### On `V t • w` -/

section OnV

variable {lam : Fin 3 → K} {w : M}

theorem smul_H_V (hw : HasWeightD α lam w) (i : Fin 3) (t : Fin 3 → Bool) :
    genD α (.H i) • genD α (.V t) • w = (lam i + sgnD K (t i)) • genD α (.V t) • w := by
  rw [smul_H_Vx, hasWeightD_apply α hw, genD_smul_comm_K, add_smul]

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem smul_E_V (hw : IsPrimitiveD α w) (i : Fin 3) (t : Fin 3 → Bool) :
    genD α (.E i) • genD α (.V t) • w
      = if t i then 0 else genD α (.V (Function.update t i true)) • w := by
  rw [smul_E_Vx, hw (.E i) trivial, smul_zero, zero_add]

theorem casD_smul_V [CharZero K] (hw : IsPrimitiveD α w) (hwt : HasWeightD α lam w) {i : Fin 3}
    {t : Fin 3 → Bool} (ht : t i = false) :
    casD α i • genD α (.V t) • w
      = (2 : K) • genD α (.F i) • genD α (.V (Function.update t i true)) • w
        + cvalD (lam i - 1) • genD α (.V t) • w := by
  have hE := smul_E_V α hw i t
  rw [ht] at hE
  simp only [Bool.false_eq_true, ite_false] at hE
  have hH := smul_H_V α hwt i t
  rw [ht] at hH
  simp only [sgnD, Bool.false_eq_true, ite_false] at hH
  unfold casD
  rw [add_smul, add_smul, smul_assoc, mul_smul, mul_smul, mul_smul, smul_E_F, ite_pos' rfl, hE,
    hH, genD_smul_comm_K, hH]
  generalize genD α (.F i) • genD α (.V (Function.update t i true)) • w = A
  generalize genD α (.V t) • w = B
  unfold cvalD
  module

theorem cvalD_sub [CharZero K] (x : K) : cvalD (x - 1) - cvalD (x + 1) = -(2 * (x + 1)) := by
  unfold cvalD
  field_simp
  ring

theorem facD_smul_V [CharZero K] (hw : IsPrimitiveD α w) (hwt : HasWeightD α lam w)
    {s : Fin 3 → Bool} {i : Fin 3} (hs : s i = true) {t : Fin 3 → Bool} (ht : t i = false) :
    facD α lam s i • genD α (.V t) • w
      = (2 : K) • genD α (.F i) • genD α (.V (Function.update t i true)) • w
        - (2 * (lam i + 1)) • genD α (.V t) • w := by
  unfold facD
  rw [ite_pos' hs, sub_smul, casD_smul_V α hw hwt ht, algebraMap_smul, add_sub_assoc, ← sub_smul,
    cvalD_sub, neg_smul, ← sub_eq_add_neg]

end OnV

/-! ### Commuting elements -/

section Commute

theorem commute_F_E {i j : Fin 3} (h : i ≠ j) : Commute (genD α (.F j)) (genD α (.E i)) := by
  have e := genD_mul_even α (x := .E i) rfl (.F j)
  rw [bD_E_F, ite_neg' h, add_zero] at e
  exact e.symm

theorem commute_F_F (i j : Fin 3) : Commute (genD α (.F j)) (genD α (.F i)) := by
  have e := genD_mul_even α (x := .F i) rfl (.F j)
  rw [bD_F_F, add_zero] at e
  exact e.symm

theorem commute_F_H {i j : Fin 3} (h : i ≠ j) : Commute (genD α (.F j)) (genD α (.H i)) := by
  have e := genD_mul_even α (x := .H i) rfl (.F j)
  rw [bD_H_F, ite_neg' h, add_zero] at e
  exact e.symm

theorem commute_E_E (i j : Fin 3) : Commute (genD α (.E j)) (genD α (.E i)) := by
  have e := genD_mul_even α (x := .E i) rfl (.E j)
  rw [bD_E_E, add_zero] at e
  exact e.symm

theorem commute_E_F {i j : Fin 3} (h : i ≠ j) : Commute (genD α (.E j)) (genD α (.F i)) := by
  have e := genD_mul_even α (x := .F i) rfl (.E j)
  rw [bD_F_E, ite_neg' h, add_zero] at e
  exact e.symm

theorem commute_E_H {i j : Fin 3} (h : i ≠ j) : Commute (genD α (.E j)) (genD α (.H i)) := by
  have e := genD_mul_even α (x := .H i) rfl (.E j)
  rw [bD_H_E, ite_neg' h, add_zero] at e
  exact e.symm

theorem commute_H_E {i j : Fin 3} (h : i ≠ j) : Commute (genD α (.H j)) (genD α (.E i)) := by
  have e := genD_mul_even α (x := .E i) rfl (.H j)
  rw [bD_E_H, ite_neg' h, add_zero] at e
  exact e.symm

theorem commute_H_F {i j : Fin 3} (h : i ≠ j) : Commute (genD α (.H j)) (genD α (.F i)) := by
  have e := genD_mul_even α (x := .F i) rfl (.H j)
  rw [bD_F_H, ite_neg' h, add_zero] at e
  exact e.symm

theorem commute_H_H (i j : Fin 3) : Commute (genD α (.H j)) (genD α (.H i)) := by
  have e := genD_mul_even α (x := .H i) rfl (.H j)
  rw [bD_H_H, add_zero] at e
  exact e.symm

theorem commute_casD {x : UD α} {i : Fin 3} (hE : Commute x (genD α (.E i)))
    (hF : Commute x (genD α (.F i))) (hH : Commute x (genD α (.H i))) :
    Commute x (casD α i) := by
  unfold casD
  exact ((hE.mul_right hF).add_right (hF.mul_right hE)).add_right
    ((hH.mul_right hH).smul_right _)

theorem commute_facD {x : UD α} (lam : Fin 3 → K) (s : Fin 3 → Bool) {i : Fin 3}
    (hE : Commute x (genD α (.E i))) (hF : Commute x (genD α (.F i)))
    (hH : Commute x (genD α (.H i))) : Commute x (facD α lam s i) := by
  unfold facD
  split_ifs
  · exact (commute_casD α hE hF hH).sub_right (Algebra.commutes _ _).symm
  · exact Commute.one_right x

theorem commute_F_facD (lam : Fin 3 → K) (s : Fin 3 → Bool) {i j : Fin 3} (h : i ≠ j) :
    Commute (genD α (.F j)) (facD α lam s i) :=
  commute_facD α lam s (commute_F_E α h) (commute_F_F α i j) (commute_F_H α h)

theorem commute_E_facD (lam : Fin 3 → K) (s : Fin 3 → Bool) {i j : Fin 3} (h : i ≠ j) :
    Commute (genD α (.E j)) (facD α lam s i) :=
  commute_facD α lam s (commute_E_E α i j) (commute_E_F α h) (commute_E_H α h)

theorem commute_H_facD (lam : Fin 3 → K) (s : Fin 3 → Bool) {i j : Fin 3} (h : i ≠ j) :
    Commute (genD α (.H j)) (facD α lam s i) :=
  commute_facD α lam s (commute_H_E α h) (commute_H_F α h) (commute_H_H α i j)

theorem commute_facD_facD (lam : Fin 3 → K) (s : Fin 3 → Bool) {i j : Fin 3} (h : i ≠ j) :
    Commute (facD α lam s j) (facD α lam s i) :=
  commute_facD α lam s (commute_E_facD α lam s (Ne.symm h)).symm
    (commute_F_facD α lam s (Ne.symm h)).symm (commute_H_facD α lam s (Ne.symm h)).symm

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem smul_comm_of_commute {x y : UD α} (h : Commute x y) (X : M) : x • y • X = y • x • X := by
  rw [smul_smul, smul_smul, h.eq]

end Commute

/-! ### Reduction to the simple root vectors -/

section Simple

omit [Module K M] [IsScalarTower K (UD α) M] in
/-- If `E i` and `V p` annihilate `X` and `p i = false`, so does `V (p[i ↦ +])`. -/
theorem kill_update {X : M} {i : Fin 3} {p : Fin 3 → Bool} (hp : p i = false)
    (hE : genD α (.E i) • X = 0) (hV : genD α (.V p) • X = 0) :
    genD α (.V (Function.update p i true)) • X = 0 := by
  have h := smul_E_Vx α X i p
  rw [hV, hE, smul_zero, smul_zero, zero_add, hp] at h
  simp only [Bool.false_eq_true, ite_false] at h
  exact h.symm

theorem vec3_eq (p : Fin 3 → Bool) : p = ![p 0, p 1, p 2] := by
  funext k
  fin_cases k <;> rfl

omit [Module K M] [IsScalarTower K (UD α) M] in
/-- A vector annihilated by `E 0`, `E 1`, `E 2` and `V (+,-,-)` is annihilated by `n⁺`. -/
theorem prim_of_simple {X : M} (h0 : genD α (.E 0) • X = 0) (h1 : genD α (.E 1) • X = 0)
    (h2 : genD α (.E 2) • X = 0) (hs : genD α (.V ![true, false, false]) • X = 0) :
    IsPrimitiveD α X := by
  have htf : genD α (.V ![true, true, false]) • X = 0 := by
    have := kill_update α (i := 1) (p := ![true, false, false]) rfl h1 hs
    rwa [show Function.update ![true, false, false] 1 true = ![true, true, false] by decide]
      at this
  have hft : genD α (.V ![true, false, true]) • X = 0 := by
    have := kill_update α (i := 2) (p := ![true, false, false]) rfl h2 hs
    rwa [show Function.update ![true, false, false] 2 true = ![true, false, true] by decide]
      at this
  have htt : genD α (.V ![true, true, true]) • X = 0 := by
    have := kill_update α (i := 2) (p := ![true, true, false]) rfl h2 htf
    rwa [show Function.update ![true, true, false] 2 true = ![true, true, true] by decide]
      at this
  intro g hg
  cases g with
  | E i => fin_cases i <;> assumption
  | F i => exact False.elim hg
  | H i => exact False.elim hg
  | V p =>
    have hp0 : p 0 = true := hg
    rw [vec3_eq p, hp0]
    cases p 1 <;> cases p 2 <;> assumption

end Simple

end OddSingularVector
