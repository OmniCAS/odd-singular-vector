/-
Strictly lower triangular matrices of `osp` are combinations of the lowering generators.

The basis of `V` is ordered by `posV`; a matrix `X` is *lower* (`LowM`) when `X i j ≠ 0` only for
`posV j < posV i`. The `δ`-degree `dO` of a basis vector is `1` on the `(0,a)` with `a` a `δ`, `-1`
on the `(1,a)` with `a` a `δ`, and `0` otherwise; a matrix has degree `k` (`DegM k`) when
`X i j ≠ 0` only for `dO i - dO j = k`. The even part `g_0 = gl(N) ⊕ so` is the degree `0`, the odd
lowering generators have degree `-1`.

`decL`: a lower matrix with `X* = -X` is the combination `cL X` of the matrices of the generators
`T a b` (`b < a`), `Q a b` (`a ≤ b`) and `Rm a`, with coefficients read off from the entries of
`X`. Consequently the super bracket of two lowering generators is an explicit combination of
lowering generators in the enveloping algebra (`gen_bracket_low`).
-/
import OddSingularVector.OSP.Star

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The order of the basis -/

theorem posV_lt_ff (a b : Idx N M) :
    (posV (some (false, b)) : Idx (DV N M) 0) < posV (some (false, a)) ↔ b < a := by
  rw [Fin.lt_def, posV_false, posV_false, Fin.lt_def]

theorem posV_lt_tt (a b : Idx N M) :
    (posV (some (true, b)) : Idx (DV N M) 0) < posV (some (true, a)) ↔ a < b := by
  have ha := a.isLt
  have hb := b.isLt
  rw [Fin.lt_def, posV_true, posV_true, Fin.lt_def]
  omega

theorem posV_lt_tf (a b : Idx N M) :
    (posV (some (false, b)) : Idx (DV N M) 0) < posV (some (true, a)) := by
  have ha := a.isLt
  have hb := b.isLt
  rw [Fin.lt_def, posV_true, posV_false]
  omega

theorem posV_lt_tn (a : Idx N M) :
    (posV (none : IdxO N M) : Idx (DV N M) 0) < posV (some (true, a)) := by
  have ha := a.isLt
  rw [Fin.lt_def, posV_true, posV_none]
  omega

theorem posV_lt_nf (a : Idx N M) :
    (posV (some (false, a)) : Idx (DV N M) 0) < posV (none : IdxO N M) := by
  have ha := a.isLt
  rw [Fin.lt_def, posV_false, posV_none]
  omega

/-! ### Lower matrices and the `δ`-degree -/

/-- `X` is strictly lower triangular for the order `posV`. -/
def LowM (X : Matrix (IdxO N M) (IdxO N M) K) : Prop :=
  ∀ i j, X i j ≠ 0 → (posV j : Idx (DV N M) 0) < posV i

/-- The `δ`-degree of a basis vector of `V`. -/
def dO : IdxO N M → ℤ
  | some (false, a) => if (a : ℕ) < N then 1 else 0
  | some (true, a) => if (a : ℕ) < N then -1 else 0
  | none => 0

/-- `X` has `δ`-degree `k`. -/
def DegM (k : ℤ) (X : Matrix (IdxO N M) (IdxO N M) K) : Prop :=
  ∀ i j, X i j ≠ 0 → dO i - dO j = k

theorem LowM.add {X Y : Matrix (IdxO N M) (IdxO N M) K} (hX : LowM X) (hY : LowM Y) :
    LowM (X + Y) := by
  intro i j h
  by_cases h1 : X i j = 0
  · refine hY i j fun h2 => h ?_
    rw [Matrix.add_apply, h1, h2, add_zero]
  · exact hX i j h1

theorem LowM.smul {X : Matrix (IdxO N M) (IdxO N M) K} (c : K) (hX : LowM X) : LowM (c • X) := by
  intro i j h
  refine hX i j fun h1 => h ?_
  rw [Matrix.smul_apply, h1, smul_zero]

theorem LowM.neg {X : Matrix (IdxO N M) (IdxO N M) K} (hX : LowM X) : LowM (-X) := by
  intro i j h
  refine hX i j fun h1 => h ?_
  rw [Matrix.neg_apply, h1, neg_zero]

theorem LowM.sub {X Y : Matrix (IdxO N M) (IdxO N M) K} (hX : LowM X) (hY : LowM Y) :
    LowM (X - Y) := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

theorem lowM_zero : LowM (0 : Matrix (IdxO N M) (IdxO N M) K) := fun _ _ h => absurd rfl h

theorem LowM.sum {ι : Type*} (s : Finset ι) {X : ι → Matrix (IdxO N M) (IdxO N M) K}
    (h : ∀ a ∈ s, LowM (X a)) : LowM (∑ a ∈ s, X a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact lowM_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem exists_of_mul_ne_zero {X Y : Matrix (IdxO N M) (IdxO N M) K} {i j : IdxO N M}
    (h : (X * Y) i j ≠ 0) : ∃ k, X i k ≠ 0 ∧ Y k j ≠ 0 := by
  by_contra hne
  apply h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h1 : X i k = 0
  · rw [h1, zero_mul]
  · by_cases h2 : Y k j = 0
    · rw [h2, mul_zero]
    · exact absurd ⟨k, h1, h2⟩ hne

theorem LowM.mul {X Y : Matrix (IdxO N M) (IdxO N M) K} (hX : LowM X) (hY : LowM Y) :
    LowM (X * Y) := by
  intro i j h
  obtain ⟨k, h1, h2⟩ := exists_of_mul_ne_zero h
  exact lt_trans (hY k j h2) (hX i k h1)

theorem DegM.add {k : ℤ} {X Y : Matrix (IdxO N M) (IdxO N M) K} (hX : DegM k X) (hY : DegM k Y) :
    DegM k (X + Y) := by
  intro i j h
  by_cases h1 : X i j = 0
  · refine hY i j fun h2 => h ?_
    rw [Matrix.add_apply, h1, h2, add_zero]
  · exact hX i j h1

theorem DegM.smul {k : ℤ} {X : Matrix (IdxO N M) (IdxO N M) K} (c : K) (hX : DegM k X) :
    DegM k (c • X) := by
  intro i j h
  refine hX i j fun h1 => h ?_
  rw [Matrix.smul_apply, h1, smul_zero]

theorem DegM.sub {k : ℤ} {X Y : Matrix (IdxO N M) (IdxO N M) K} (hX : DegM k X) (hY : DegM k Y) :
    DegM k (X - Y) := by
  intro i j h
  by_cases h1 : X i j = 0
  · refine hY i j fun h2 => h ?_
    rw [Matrix.sub_apply, h1, h2, sub_zero]
  · exact hX i j h1

theorem DegM.mul {k l : ℤ} {X Y : Matrix (IdxO N M) (IdxO N M) K} (hX : DegM k X)
    (hY : DegM l Y) : DegM (k + l) (X * Y) := by
  intro i j h
  obtain ⟨c, h1, h2⟩ := exists_of_mul_ne_zero h
  have e1 := hX i c h1
  have e2 := hY c j h2
  omega

theorem lowM_single {i j : IdxO N M} (h : (posV j : Idx (DV N M) 0) < posV i) (c : K) :
    LowM (Matrix.single i j c) := by
  intro i' j' hne
  rw [Matrix.single_apply] at hne
  by_cases e : i = i' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := e
    exact h
  · rw [ite_neg' e] at hne
    exact absurd rfl hne

theorem degM_single {i j : IdxO N M} {k : ℤ} (h : dO i - dO j = k) (c : K) :
    DegM k (Matrix.single i j c) := by
  intro i' j' hne
  rw [Matrix.single_apply] at hne
  by_cases e : i = i' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := e
    exact h
  · rw [ite_neg' e] at hne
    exact absurd rfl hne

/-! ### The matrices of the lowering generators -/

theorem lowM_T (odd : Bool) {a b : Idx N M} (h : b < a) : LowM (mat K odd (.T a b)) :=
  (lowM_single ((posV_lt_ff a b).mpr h) 1).add
    ((lowM_single ((posV_lt_tt b a).mpr h) 1).smul _)

theorem lowM_Q (odd : Bool) (a b : Idx N M) : LowM (mat K odd (.Q a b)) :=
  (lowM_single (posV_lt_tf a b) 1).add ((lowM_single (posV_lt_tf b a) 1).smul _)

theorem lowM_Rm (odd : Bool) (a : Idx N M) : LowM (mat K odd (.Rm a)) := by
  cases odd
  · exact lowM_zero
  · exact (lowM_single (posV_lt_tn a) 1).sub (lowM_single (posV_lt_nf a) 1)

/-- When `odd = false` no generator has an entry in the row or the column of the vector of weight
zero. -/
theorem mat_none (g : Gen N M) (i : IdxO N M) :
    mat K false g none i = 0 ∧ mat K false g i none = 0 := by
  cases g with
  | T a b => constructor <;> simp [mat]
  | P a b => constructor <;> simp [mat]
  | Q a b => constructor <;> simp [mat]
  | Rp a => exact ⟨rfl, rfl⟩
  | Rm a => exact ⟨rfl, rfl⟩

/-! ### Entries of the matrices of the lowering generators -/

theorem mat_T_ff (odd : Bool) (a b c d : Idx N M) :
    mat K odd (.T a b) (some (false, c)) (some (false, d)) = if a = c ∧ b = d then 1 else 0 := by
  simp [mat, Matrix.single_apply]

theorem mat_T_tf (odd : Bool) (a b c d : Idx N M) :
    mat K odd (.T a b) (some (true, c)) (some (false, d)) = 0 := by
  simp [mat]

theorem mat_T_tn (odd : Bool) (a b c : Idx N M) :
    mat K odd (.T a b) (some (true, c)) none = 0 := by
  simp [mat]

theorem mat_Q_ff (odd : Bool) (a b c d : Idx N M) :
    mat K odd (.Q a b) (some (false, c)) (some (false, d)) = 0 := by
  simp [mat]

theorem mat_Q_tf (odd : Bool) (a b c d : Idx N M) :
    mat K odd (.Q a b) (some (true, c)) (some (false, d))
      = (if a = c ∧ b = d then 1 else 0) + tauQ K a b * (if b = c ∧ a = d then 1 else 0) := by
  simp [mat, Matrix.single_apply]

theorem mat_Q_tn (odd : Bool) (a b c : Idx N M) :
    mat K odd (.Q a b) (some (true, c)) none = 0 := by
  simp [mat]

theorem mat_Rm_ff (odd : Bool) (a c d : Idx N M) :
    mat K odd (.Rm a) (some (false, c)) (some (false, d)) = 0 := by
  cases odd <;> simp [mat]

theorem mat_Rm_tf (odd : Bool) (a c d : Idx N M) :
    mat K odd (.Rm a) (some (true, c)) (some (false, d)) = 0 := by
  cases odd <;> simp [mat]

theorem mat_Rm_tn (a c : Idx N M) :
    mat K true (.Rm a) (some (true, c)) none = if a = c then 1 else 0 := by
  simp [mat, Matrix.single_apply]

/-! ### A lower matrix of `osp` is determined by its leading entries -/

theorem starM_entry {Z : Matrix (IdxO N M) (IdxO N M) K} (hs : starM K Z = -Z) (i j : IdxO N M) :
    thO K i j * Z (barO j) (barO i) = -Z i j := by
  have h := congrFun (congrFun hs i) j
  rwa [starM_apply, Matrix.neg_apply] at h

/-- If the mirror entry vanishes, so does the entry. -/
theorem entry_zero_of_mirror {Z : Matrix (IdxO N M) (IdxO N M) K} (hs : starM K Z = -Z)
    {i j : IdxO N M} (h : Z (barO j) (barO i) = 0) : Z i j = 0 := by
  have e := starM_entry hs i j
  rw [h, mul_zero] at e
  exact neg_eq_zero.mp e.symm

theorem eq_zero_of_lead [CharZero K] (Z : Matrix (IdxO N M) (IdxO N M) K)
    (hs : starM K Z = -Z) (hl : LowM Z)
    (h1 : ∀ a b : Idx N M, b < a → Z (some (false, a)) (some (false, b)) = 0)
    (h2 : ∀ a b : Idx N M, a < b → Z (some (true, a)) (some (false, b)) = 0)
    (h3 : ∀ a : Idx N M, (a : ℕ) < N → Z (some (true, a)) (some (false, a)) = 0)
    (h4 : ∀ a : Idx N M, Z (some (true, a)) none = 0) : Z = 0 := by
  have low : ∀ i j : IdxO N M, ¬ (posV j : Idx (DV N M) 0) < posV i → Z i j = 0 := by
    intro i j h
    by_contra hne
    exact h (hl i j hne)
  ext i j
  rw [Matrix.zero_apply]
  rcases i with _ | ⟨_ | _, a⟩ <;> rcases j with _ | ⟨_ | _, b⟩
  · exact low _ _ (lt_irrefl _)
  · exact entry_zero_of_mirror hs (h4 b)
  · exact low _ _ (not_lt.mpr (le_of_lt (posV_lt_tn b)))
  · exact low _ _ (not_lt.mpr (le_of_lt (posV_lt_nf a)))
  · by_cases h : b < a
    · exact h1 a b h
    · exact low _ _ (fun h' => h ((posV_lt_ff a b).mp h'))
  · exact low _ _ (not_lt.mpr (le_of_lt (posV_lt_tf b a)))
  · exact h4 a
  · rcases lt_trichotomy a b with h | h | h
    · exact h2 a b h
    · subst h
      by_cases ha : (a : ℕ) < N
      · exact h3 a ha
      · have e := starM_entry hs (some (true, a)) (some (false, a))
        have t : thO K (some (true, a) : IdxO N M) (some (false, a)) = 1 := by
          rw [thO_tf, ite_neg' (fun h' => ha h'.1)]
        rw [t, one_mul] at e
        have e' : Z (some (true, a)) (some (false, a)) = -Z (some (true, a)) (some (false, a)) := e
        have e2 : (2 : K) * Z (some (true, a)) (some (false, a)) = 0 := by linear_combination e'
        exact (mul_eq_zero.mp e2).resolve_left two_ne_zero
    · exact entry_zero_of_mirror hs (h2 b a h)
  · by_cases h : a < b
    · exact entry_zero_of_mirror hs (h1 b a h)
    · exact low _ _ (fun h' => h ((posV_lt_tt a b).mp h'))

/-! ### The decomposition -/

theorem sum_sum_ite_and {α β A : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [AddCommMonoid A] (f : α → β → A) (c : α) (d : β) :
    ∑ a, ∑ b, (if a = c ∧ b = d then f a b else 0) = f c d := by
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single d]
    · rw [ite_pos' ⟨rfl, rfl⟩]
    · intro b _ hb
      rw [ite_neg' (fun h => hb h.2)]
    · intro h
      exact absurd (Finset.mem_univ d) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_neg' (fun h => ha h.1)]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- The coefficients of a lower matrix of `osp` in the lowering generators. -/
noncomputable def cL (odd : Bool) (X : Matrix (IdxO N M) (IdxO N M) K) : Gen N M →₀ K :=
  (∑ a : Idx N M, ∑ b : Idx N M,
      if b < a then Finsupp.single (Gen.T a b) (X (some (false, a)) (some (false, b))) else 0)
    + (∑ a : Idx N M, ∑ b : Idx N M,
      if a < b then Finsupp.single (Gen.Q a b) (X (some (true, a)) (some (false, b))) else 0)
    + (∑ a : Idx N M,
      if (a : ℕ) < N then
        Finsupp.single (Gen.Q a a) ((2 : K)⁻¹ * X (some (true, a)) (some (false, a))) else 0)
    + (if odd then ∑ a : Idx N M, Finsupp.single (Gen.Rm a) (X (some (true, a)) none) else 0)

theorem lincomb_cL {A : Type*} [AddCommGroup A] [Module K A] (f : Gen N M → A) (odd : Bool)
    (X : Matrix (IdxO N M) (IdxO N M) K) :
    Finsupp.linearCombination K f (cL odd X)
      = (∑ a : Idx N M, ∑ b : Idx N M,
          if b < a then X (some (false, a)) (some (false, b)) • f (.T a b) else 0)
        + (∑ a : Idx N M, ∑ b : Idx N M,
          if a < b then X (some (true, a)) (some (false, b)) • f (.Q a b) else 0)
        + (∑ a : Idx N M,
          if (a : ℕ) < N then ((2 : K)⁻¹ * X (some (true, a)) (some (false, a))) • f (.Q a a)
          else 0)
        + (if odd then ∑ a : Idx N M, X (some (true, a)) none • f (.Rm a) else 0) := by
  unfold cL
  simp only [map_add, map_sum, apply_ite (Finsupp.linearCombination K f), map_zero,
    Finsupp.linearCombination_single]

theorem ite_mat_apply (p : Prop) [Decidable p] (A : Matrix (IdxO N M) (IdxO N M) K)
    (i j : IdxO N M) : (if p then A else 0) i j = if p then A i j else 0 := by
  split_ifs <;> rfl

theorem starM_lincomb (odd : Bool) (c : Gen N M →₀ K) :
    starM K (Finsupp.linearCombination K (mat K odd) c)
      = -Finsupp.linearCombination K (mat K odd) c := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, starM_zero, neg_zero]
  | add f g hf hg => rw [map_add, starM_add, hf, hg, neg_add]
  | single g a =>
    rw [Finsupp.linearCombination_single, starM_smul, starM_mat, smul_neg]

theorem lowM_ite {p : Prop} [Decidable p] {A : Matrix (IdxO N M) (IdxO N M) K}
    (h : p → LowM A) : LowM (if p then A else 0) := by
  split_ifs with hp
  · exact h hp
  · exact lowM_zero

theorem lowM_lincomb_cL (odd : Bool) (X : Matrix (IdxO N M) (IdxO N M) K) :
    LowM (Finsupp.linearCombination K (mat K odd) (cL odd X)) := by
  rw [lincomb_cL]
  refine LowM.add (LowM.add (LowM.add ?_ ?_) ?_) ?_
  · exact LowM.sum _ fun a _ => LowM.sum _ fun b _ => lowM_ite fun h => (lowM_T odd h).smul _
  · exact LowM.sum _ fun a _ => LowM.sum _ fun b _ => lowM_ite fun _ => (lowM_Q odd a b).smul _
  · exact LowM.sum _ fun a _ => lowM_ite fun _ => (lowM_Q odd a a).smul _
  · exact lowM_ite fun _ => LowM.sum _ fun a _ => (lowM_Rm odd a).smul _

/-- **The decomposition of a lower matrix of `osp`.** -/
theorem decL [CharZero K] (odd : Bool) (X : Matrix (IdxO N M) (IdxO N M) K)
    (hs : starM K X = -X) (hl : LowM X)
    (hz : odd = false → ∀ i : IdxO N M, X none i = 0 ∧ X i none = 0) :
    Finsupp.linearCombination K (mat K odd) (cL odd X) = X := by
  have key : X - Finsupp.linearCombination K (mat K odd) (cL odd X) = 0 := by
    refine eq_zero_of_lead _ ?_ (hl.sub (lowM_lincomb_cL odd X)) ?_ ?_ ?_ ?_
    · rw [starM_sub, hs, starM_lincomb]
      abel
    · intro c d hdc
      rw [Matrix.sub_apply, lincomb_cL]
      simp only [Matrix.add_apply, Matrix.sum_apply, ite_mat_apply, Matrix.smul_apply,
        smul_eq_mul, mat_T_ff, mat_Q_ff, mat_Rm_ff, mul_zero, ite_self, Finset.sum_const_zero,
        add_zero]
      have e : ∀ a b : Idx N M,
          (if b < a then X (some (false, a)) (some (false, b)) * (if a = c ∧ b = d then 1 else 0)
            else 0)
          = if a = c ∧ b = d then (if b < a then X (some (false, a)) (some (false, b)) else 0)
            else 0 := by
        intro a b
        split_ifs <;> simp
      simp only [e]
      rw [sum_sum_ite_and, ite_pos' hdc, sub_self]
    · intro c d hcd
      rw [Matrix.sub_apply, lincomb_cL]
      simp only [Matrix.add_apply, Matrix.sum_apply, ite_mat_apply, Matrix.smul_apply,
        smul_eq_mul, mat_T_tf, mat_Q_tf, mat_Rm_tf, mul_zero, ite_self, Finset.sum_const_zero,
        add_zero, zero_add]
      have e : ∀ a b : Idx N M,
          (if a < b then X (some (true, a)) (some (false, b))
              * ((if a = c ∧ b = d then 1 else 0) + tauQ K a b * (if b = c ∧ a = d then 1 else 0))
            else 0)
          = if a = c ∧ b = d then (if a < b then X (some (true, a)) (some (false, b)) else 0)
            else 0 := by
        intro a b
        by_cases hab : a < b
        · rw [ite_pos' hab, ite_pos' hab]
          have h2 : ¬ (b = c ∧ a = d) := by
            rintro ⟨rfl, rfl⟩
            exact absurd hab (not_lt.mpr (le_of_lt hcd))
          rw [ite_neg' h2, mul_zero, add_zero]
          split_ifs <;> simp
        · rw [ite_neg' hab, ite_neg' hab, ite_self]
      have e3 : ∀ a : Idx N M,
          (if (a : ℕ) < N then
              (2 : K)⁻¹ * X (some (true, a)) (some (false, a))
                * ((if a = c ∧ a = d then 1 else 0) + tauQ K a a * (if a = c ∧ a = d then 1 else 0))
            else 0) = 0 := by
        intro a
        have h2 : ¬ (a = c ∧ a = d) := by
          rintro ⟨rfl, rfl⟩
          exact lt_irrefl _ hcd
        rw [ite_neg' h2, mul_zero, add_zero, mul_zero, ite_self]
      simp only [e, e3, Finset.sum_const_zero, add_zero]
      rw [sum_sum_ite_and, ite_pos' hcd, sub_self]
    · intro c hc
      rw [Matrix.sub_apply, lincomb_cL]
      simp only [Matrix.add_apply, Matrix.sum_apply, ite_mat_apply, Matrix.smul_apply,
        smul_eq_mul, mat_T_tf, mat_Q_tf, mat_Rm_tf, mul_zero, ite_self, Finset.sum_const_zero,
        add_zero, zero_add]
      have e : ∀ a b : Idx N M,
          (if a < b then X (some (true, a)) (some (false, b))
              * ((if a = c ∧ b = c then 1 else 0) + tauQ K a b * (if b = c ∧ a = c then 1 else 0))
            else 0) = 0 := by
        intro a b
        by_cases hab : a < b
        · have h1 : ¬ (a = c ∧ b = c) := by
            rintro ⟨rfl, rfl⟩
            exact lt_irrefl _ hab
          have h2 : ¬ (b = c ∧ a = c) := by
            rintro ⟨rfl, rfl⟩
            exact lt_irrefl _ hab
          rw [ite_pos' hab, ite_neg' h1, ite_neg' h2, mul_zero, add_zero, mul_zero]
        · rw [ite_neg' hab]
      have e3 : ∀ a : Idx N M,
          (if (a : ℕ) < N then
              (2 : K)⁻¹ * X (some (true, a)) (some (false, a))
                * ((if a = c ∧ a = c then 1 else 0) + tauQ K a a * (if a = c ∧ a = c then 1 else 0))
            else 0)
          = if a = c then X (some (true, c)) (some (false, c)) else 0 := by
        intro a
        by_cases hac : a = c
        · subst hac
          have t : tauQ K a a = 1 := by
            unfold tauQ
            rw [ite_pos' ⟨hc, hc⟩]
          rw [ite_pos' hc, ite_pos' (⟨rfl, rfl⟩ : a = a ∧ a = a), ite_pos' rfl, t]
          have h2 : (2 : K) ≠ 0 := two_ne_zero
          field_simp
          ring
        · rw [ite_neg' (fun h : a = c ∧ a = c => hac h.1), ite_neg' hac, mul_zero, add_zero,
            mul_zero, ite_self]
      simp only [e, e3, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, sub_self]
    · intro c
      rw [Matrix.sub_apply, lincomb_cL]
      simp only [Matrix.add_apply, Matrix.sum_apply, ite_mat_apply, Matrix.smul_apply,
        smul_eq_mul, mat_T_tn, mat_Q_tn, mul_zero, ite_self, Finset.sum_const_zero, zero_add]
      cases odd
      · rw [(hz rfl (some (true, c))).2]
        simp
      · simp only [ite_true, mat_Rm_tn, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, sub_self]
  exact (sub_eq_zero.mp key).symm

/-! ### Brackets of lowering generators in the enveloping algebra -/

theorem sgO_eq (x y : Gen N M) : sgO K x y = sg K (gpar x) (gpar y) := rfl

/-- The super bracket of two matrices of `osp` is in `osp`. -/
theorem starM_sbr (p q : Bool) (X Y : Matrix (IdxO N M) (IdxO N M) K)
    (hX : ∀ i j, X i j ≠ 0 → pvV i j = p) (hY : ∀ i j, Y i j ≠ 0 → pvV i j = q)
    (hsX : starM K X = -X) (hsY : starM K Y = -Y) :
    starM K (X * Y - sg K p q • (Y * X)) = -(X * Y - sg K p q • (Y * X)) := by
  have e1 := starM_mul p q X Y hX hY
  have e2 := starM_mul q p Y X hY hX
  rw [hsX, hsY] at e1 e2
  rw [starM_sub, starM_smul, e1, e2, sg_comm q p, smul_smul, sg_mul_self, one_smul]
  simp only [neg_mul, mul_neg, neg_neg]
  abel

/-- The super bracket of two lowering generators, in the enveloping algebra, is the combination
of lowering generators read off from the bracket of their matrices. -/
theorem gen_bracket_low [CharZero K] (odd : Bool) (x y : Gen N M)
    (hx : LowM (mat K odd x)) (hy : LowM (mat K odd y)) :
    gen K odd x * gen K odd y - sgO K x y • (gen K odd y * gen K odd x)
      = Finsupp.linearCombination K (gen K odd)
          (cL odd (mat K odd x * mat K odd y - sgO K x y • (mat K odd y * mat K odd x))) := by
  refine gen_bracket odd x y _ (decL odd _ ?_ ((hx.mul hy).sub ((hy.mul hx).smul _)) ?_).symm
  · rw [sgO_eq]
    exact starM_sbr _ _ _ _ (mat_parity odd x) (mat_parity odd y) (starM_mat odd x)
      (starM_mat odd y)
  · rintro rfl i
    constructor
    · rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [(mat_none (K := K) _ _).1, zero_mul, Finset.sum_const_zero, smul_zero, sub_zero]
    · rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [(mat_none (K := K) _ _).2, mul_zero, Finset.sum_const_zero, smul_zero, sub_zero]

/-- A combination `cL X` lies in the span of the images of a set of generators that contains
every generator with a non-zero coefficient. -/
theorem lincomb_cL_mem {A : Type*} [AddCommGroup A] [Module K A] (f : Gen N M → A) (odd : Bool)
    (X : Matrix (IdxO N M) (IdxO N M) K) (S : Set (Gen N M))
    (hT : ∀ a b : Idx N M, b < a → X (some (false, a)) (some (false, b)) ≠ 0 → Gen.T a b ∈ S)
    (hQ : ∀ a b : Idx N M, a < b → X (some (true, a)) (some (false, b)) ≠ 0 → Gen.Q a b ∈ S)
    (hD : ∀ a : Idx N M, (a : ℕ) < N → X (some (true, a)) (some (false, a)) ≠ 0 → Gen.Q a a ∈ S)
    (hR : odd = true → ∀ a : Idx N M, X (some (true, a)) none ≠ 0 → Gen.Rm a ∈ S) :
    Finsupp.linearCombination K f (cL odd X) ∈ Submodule.span K (f '' S) := by
  have key : ∀ (c : K) (g : Gen N M), (c ≠ 0 → g ∈ S) → c • f g ∈ Submodule.span K (f '' S) := by
    intro c g h
    by_cases hc : c = 0
    · rw [hc, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, h hc, rfl⟩)
  rw [lincomb_cL]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    split_ifs with h
    · exact key _ _ (hT a b h)
    · exact Submodule.zero_mem _
  · refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    split_ifs with h
    · exact key _ _ (hQ a b h)
    · exact Submodule.zero_mem _
  · refine Submodule.sum_mem _ fun a _ => ?_
    split_ifs with h
    · refine key _ _ fun hc => hD a h fun h0 => hc ?_
      rw [h0, mul_zero]
    · exact Submodule.zero_mem _
  · split_ifs with h
    · exact Submodule.sum_mem _ fun a _ => key _ _ (hR h a)
    · exact Submodule.zero_mem _

end OddSingularVector
