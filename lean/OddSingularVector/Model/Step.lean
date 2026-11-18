/-
One step of the construction of the model of the Verma module: from operators `r a b` on the Fock
space that represent `gl` of the positions `< κ`, to operators `step lam κ r a b` that represent `gl`
of the positions `≤ κ`.

With `y_c = y (κ, c)`, `d_c = d (κ, c)` the creation and annihilation operators of the row `κ`:

  `ρ a b = r a b ∓ y_b d_a`                       (`a, b < κ`)
  `ρ κ b = y_b`                                   (`b < κ`)
  `ρ κ κ = λ_κ + ∑_c y_c d_c`
  `ρ a κ = ∑_c ρ a c * d_c ∓ λ_κ d_a`             (`a < κ`)

This is the module induced from the parabolic subalgebra with Levi factor `gl(κ) ⊕ gl(1)`, written
in coordinates. This file contains the definition and the key identity `step_bracket_row`: the
bracket of `ρ i j` with the creation operator `y_c = ρ κ c` is what the relations of `gl` require.
-/
import OddSingularVector.Model.Fock
import OddSingularVector.Model.Super

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {m n : ℕ} [Parity m n]

variable (K m n) in
/-- Operators on the Fock space. -/
abbrev Op : Type u := Module.End K (Fock K m n)

/-! ### Signs -/

theorem pv_comm (a b : Idx m n) : pv (a, b) = pv (b, a) := by
  simp [pv, Bool.xor_comm]

@[simp] theorem pv_self (a : Idx m n) : pv (a, a) = false := by simp [pv]

/-- `|E_{a,c}| = |E_{a,b}| + |E_{b,c}|`. -/
theorem pv_path (a b c : Idx m n) : pv (a, c) = xor (pv (a, b)) (pv (b, c)) := by
  simp only [pv]
  cases pr a <;> cases pr b <;> cases pr c <;> rfl

theorem sg_path_left (a b c : Idx m n) (q : Bool) :
    sg K (pv (a, c)) q = sg K (pv (a, b)) q * sg K (pv (b, c)) q := by
  rw [pv_path a b c, sg_xor_left]

theorem sg_path_right (p : Bool) (a b c : Idx m n) :
    sg K p (pv (a, c)) = sg K p (pv (a, b)) * sg K p (pv (b, c)) := by
  rw [pv_path a b c, sg_xor_right]

theorem sg_sq (p q : Bool) (c : K) : sg K p q * (sg K p q * c) = c := by
  rw [← mul_assoc, sg_mul_self, one_mul]

/-! ### The canonical relations as brackets -/

theorem sbr_d_y (v v' : Var m n) :
    sbr (sg K (pv v) (pv v')) (d v : Op K m n) (y v') = if v = v' then 1 else 0 := by
  rw [sbr, d_mul_y]; abel

theorem sbr_y_y (v v' : Var m n) : sbr (sg K (pv v) (pv v')) (y v : Op K m n) (y v') = 0 := by
  rw [sbr, y_mul_y]; abel

theorem sbr_d_d (v v' : Var m n) : sbr (sg K (pv v) (pv v')) (d v : Op K m n) (d v') = 0 := by
  rw [sbr, d_mul_d]; abel

theorem sbr_y_d (v v' : Var m n) (h : v ≠ v') :
    sbr (sg K (pv v) (pv v')) (y v : Op K m n) (d v') = 0 := by
  have e := sbr_d_y (K := K) v' v
  rw [ite_neg' (fun e' => h e'.symm)] at e
  rw [sg_comm, sbr_swap _ (sg_mul_self _ _), e]
  simp

/-- If `x` and `y` both super-commute with `z`, so does `x * y`. -/
theorem sbr_mul_eq_zero {ε₁ ε₂ ε : K} {x y z : Op K m n} (h : ε = ε₁ * ε₂) (h1 : sbr ε₁ x z = 0)
    (h2 : sbr ε₂ y z = 0) : sbr ε (x * y) z = 0 := by
  rw [h, sbr_mul_left, h1, h2]; simp

/-! ### The step -/

/-- `ρ a b` for `a, b < κ`. -/
noncomputable def stepLL (κ : Idx m n) (r : Idx m n → Idx m n → Op K m n) (a b : Idx m n) :
    Op K m n :=
  r a b - sg K (pv (a, b)) (pv (κ, a)) • (y (κ, b) * d (κ, a))

/-- The operators of the next stage. -/
noncomputable def step (lam : Idx m n → K) (κ : Idx m n) (r : Idx m n → Idx m n → Op K m n)
    (a b : Idx m n) : Op K m n :=
  if a < κ then
    if b < κ then stepLL κ r a b
    else if b = κ then
      ∑ c ∈ Iio κ, stepLL κ r a c * d (κ, c) - (sg K (pv (κ, a)) (pv (κ, a)) * lam κ) • d (κ, a)
    else 0
  else if a = κ then
    if b < κ then y (κ, b)
    else if b = κ then lam κ • 1 + ∑ c ∈ Iio κ, y (κ, c) * d (κ, c)
    else 0
  else 0

variable {lam : Idx m n → K} {κ : Idx m n} {r : Idx m n → Idx m n → Op K m n}

theorem step_LL {a b : Idx m n} (ha : a < κ) (hb : b < κ) :
    step lam κ r a b = r a b - sg K (pv (a, b)) (pv (κ, a)) • (y (κ, b) * d (κ, a)) := by
  simp [step, stepLL, ha, hb]

theorem step_row {b : Idx m n} (hb : b < κ) : step lam κ r κ b = y (κ, b) := by
  simp [step, hb]

theorem step_diag : step lam κ r κ κ = lam κ • 1 + ∑ c ∈ Iio κ, y (κ, c) * d (κ, c) := by
  simp [step]

theorem step_col {a : Idx m n} (ha : a < κ) :
    step lam κ r a κ = ∑ c ∈ Iio κ, step lam κ r a c * d (κ, c)
      - (sg K (pv (κ, a)) (pv (κ, a)) * lam κ) • d (κ, a) := by
  have e : ∑ c ∈ Iio κ, step lam κ r a c * d (κ, c) = ∑ c ∈ Iio κ, stepLL κ r a c * d (κ, c) := by
    refine sum_congr rfl fun c hc => ?_
    rw [step, ite_pos' ha, ite_pos' (mem_Iio.mp hc)]
  rw [e]
  simp [step, ha]

theorem step_of_lt_left {a b : Idx m n} (ha : κ < a) : step lam κ r a b = 0 := by
  simp [step, not_lt_of_gt ha, ne_of_gt ha]

theorem step_of_lt_right {a b : Idx m n} (hb : κ < b) : step lam κ r a b = 0 := by
  simp only [step, not_lt_of_gt hb, ne_of_gt hb, ite_false]
  split_ifs <;> rfl

/-- The bracket of `y_b d_a` with `y_c` (all in the row `κ`). -/
theorem sbr_yd_y (κ a b c : Idx m n) :
    sbr (sg K (pv (a, b)) (pv (κ, c))) (y (κ, b) * d (κ, a) : Op K m n) (y (κ, c))
      = if c = a then y (κ, b) else 0 := by
  have hs : sg K (pv (a, b)) (pv (κ, c))
      = sg K (pv (κ, b)) (pv (κ, c)) * sg K (pv (κ, a)) (pv (κ, c)) := by
    rw [pv_comm a b, sg_path_left b κ a, pv_comm b κ]
  rw [hs, sbr_mul_left, sbr_d_y, sbr_y_y]
  by_cases hca : c = a
  · subst hca; simp
  · have h1 : ¬((κ, a) : Var m n) = (κ, c) := fun e => hca (Prod.ext_iff.mp e).2.symm
    simp [h1, hca]

/-- The bracket with `y_c` in the case `a, b < κ`. -/
theorem step_bracket_row_LL (lam : Idx m n → K) (κ : Idx m n) (r : Idx m n → Idx m n → Op K m n)
    (hloc : ∀ a b, a < κ → b < κ → ∀ c, c < κ →
      sbr (sg K (pv (a, b)) (pv (κ, c))) (r a b) (y (κ, c)) = 0)
    {a b c : Idx m n} (ha : a < κ) (hb : b < κ) (hc : c < κ) :
    sbr (sg K (pv (a, b)) (pv (κ, c))) (step lam κ r a b) (y (κ, c))
      = -(sg K (pv (a, b)) (pv (κ, c)) • (if c = a then y (κ, b) else 0)) := by
  rw [step_LL (lam := lam) (r := r) ha hb, sbr_sub_left, hloc a b ha hb c hc, sbr_smul_left,
    sbr_yd_y]
  by_cases hca : c = a
  · subst hca
    simp only [ite_true]
    module
  · simp only [ite_neg' hca, smul_zero]
    module

/-- **The bracket with the creation operators of the new row.** For `i, j ≤ κ` and `c < κ`:
`⟦ρ i j, y_c⟧ = δ_{j,κ} ρ i c ∓ δ_{c,i} ρ κ j`, as the relations of `gl` require
(`y_c = ρ κ c`). -/
theorem step_bracket_row (lam : Idx m n → K) (κ : Idx m n) (r : Idx m n → Idx m n → Op K m n)
    (hloc : ∀ a b, a < κ → b < κ → ∀ c, c < κ →
      sbr (sg K (pv (a, b)) (pv (κ, c))) (r a b) (y (κ, c)) = 0)
    {i j c : Idx m n} (hi : i ≤ κ) (hj : j ≤ κ) (hc : c < κ) :
    sbr (sg K (pv (i, j)) (pv (κ, c))) (step lam κ r i j) (y (κ, c))
      = (if j = κ then step lam κ r i c else 0)
        - sg K (pv (i, j)) (pv (κ, c)) • (if c = i then step lam κ r κ j else 0) := by
  rcases lt_or_eq_of_le hi with hi' | hi'
  · rcases lt_or_eq_of_le hj with hj' | hj'
    · -- `i, j < κ`
      rw [step_bracket_row_LL lam κ r hloc hi' hj' hc, ite_neg' (ne_of_lt hj'),
        step_row (lam := lam) (r := r) hj']
      module
    · -- `i < κ`, `j = κ`
      subst hj'
      rw [step_col (lam := lam) (r := r) hi', sbr_sub_left, sbr_smul_left, sbr_sum_left,
        ite_pos' rfl, step_diag (lam := lam) (r := r)]
      have hterm : ∀ e ∈ Iio j,
          sbr (sg K (pv (i, j)) (pv (j, c))) (step lam j r i e * d (j, e) : Op K m n) (y (j, c))
            = (if e = c then step lam j r i e else 0)
              - sg K (pv (i, j)) (pv (j, c)) • (if c = i then y (j, e) * d (j, e) else 0) := by
        intro e he
        have he' := mem_Iio.mp he
        have hs : sg K (pv (i, j)) (pv (j, c))
            = sg K (pv (i, e)) (pv (j, c)) * sg K (pv (j, e)) (pv (j, c)) := by
          rw [sg_path_left i e j, pv_comm e j]
        rw [sbr_mul_left' hs, sbr_d_y, step_bracket_row_LL lam j r hloc hi' he' hc]
        by_cases hec : e = c
        · subst hec
          by_cases hci : e = i
          · subst hci
            simp only [ite_true, mul_one, neg_mul, smul_neg]
            rw [hs, smul_mul_assoc]
            module
          · simp [hci]
        · have h1 : ¬((j, e) : Var m n) = (j, c) := fun e' => hec (Prod.ext_iff.mp e').2
          by_cases hci : c = i
          · subst hci
            simp only [h1, hec, ite_false, mul_zero, zero_add, ite_true, neg_mul, smul_neg, zero_sub]
            rw [hs, smul_mul_assoc]
            module
          · simp [h1, hec, hci]
      rw [sum_congr rfl hterm, sum_sub_distrib, sum_ite_eq' (Iio j) c, ite_pos' (mem_Iio.mpr hc),
        ← smul_sum]
      have hsd : sg K (pv (i, j)) (pv (j, c)) = sg K (pv (j, i)) (pv (j, c)) := by rw [pv_comm]
      rw [hsd, sbr_d_y]
      by_cases hci : c = i
      · subst hci
        simp only [ite_true, smul_add, smul_smul]
        module
      · have h1 : ¬((j, i) : Var m n) = (j, c) := fun e' => hci (Prod.ext_iff.mp e').2.symm
        simp [hci, h1]
  · subst hi'
    rcases lt_or_eq_of_le hj with hj' | hj'
    · -- `i = κ`, `j < κ`
      rw [step_row (lam := lam) (r := r) hj', sbr_y_y, ite_neg' (ne_of_lt hj'),
        ite_neg' (ne_of_lt hc)]
      module
    · -- `i = j = κ`
      subst hj'
      rw [step_diag (lam := lam) (r := r), ite_pos' rfl, ite_neg' (ne_of_lt hc),
        step_row (lam := lam) (r := r) hc, pv_self, sg_false_left, sbr_add_left, sbr_smul_left,
        sbr_sum_left]
      have h0 : sbr (1 : K) (1 : Op K m n) (y (j, c)) = 0 := by
        simp only [sbr, one_mul, mul_one, one_smul]
        module
      have hterm : ∀ e ∈ Iio j, sbr (1 : K) (y (j, e) * d (j, e) : Op K m n) (y (j, c))
          = if e = c then y (j, e) else 0 := by
        intro e _
        have hs : (1 : K) = sg K (pv (j, e)) (pv (j, c)) * sg K (pv (j, e)) (pv (j, c)) := by
          rw [sg_mul_self]
        rw [sbr_mul_left' hs, sbr_d_y, sbr_y_y]
        by_cases hec : e = c
        · subst hec
          simp only [ite_true, mul_one, zero_mul, smul_zero]
          module
        · have h1 : ¬((j, e) : Var m n) = (j, c) := fun e' => hec (Prod.ext_iff.mp e').2
          simp only [ite_neg' h1, ite_neg' hec, mul_zero, zero_mul, smul_zero]
          module
      rw [h0, sum_congr rfl hterm, sum_ite_eq' (Iio j) c, ite_pos' (mem_Iio.mpr hc)]
      module

end OddSingularVector
