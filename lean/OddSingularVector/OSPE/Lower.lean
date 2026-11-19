/-
Strictly lower triangular matrices of `osp(2M|2N)` for the order (II) are combinations of the
lowering generators of (II).

This is `OSP/Lower.lean` with the order `posV` replaced by the order `posE` of `Defs/OSPEps.lean`
(`ε_1, …, ε_M, δ_1, …, δ_N, δ̄_N, …, δ̄_1, ε̄_M, …, ε̄_1`, the vector `none` last) and the
`δ`-degree `dO` replaced by the `ε`-degree `dE`. Only `odd = false` occurs.

* `LowME X`: `X i j ≠ 0` only for `posE j < posE i`.
* `dE`: `1` on the `(0,a)` with `a` an `ε`, `-1` on the `(1,a)` with `a` an `ε`, `0` otherwise;
  `DegME k X`: `X i j ≠ 0` only for `dE i - dE j = k`. The even part
  `g_0 = gl(M) ⊕ sp(2N)` is the degree `0`, the odd lowering generators have degree `-1`.
* `decLE`: a lower matrix with `X* = -X` and no entry in the row or the column of `none` is the
  combination `cLE X` of the matrices of the generators `T a b` (`ordE b < ordE a`), `Q a b`
  (`a < b`) and `Q a a` (`a` a `δ`); hence the super bracket of two lowering generators of (II) is
  an explicit combination of lowering generators in the enveloping algebra (`gen_bracket_lowE`).
-/
import OddSingularVector.OSPE.Model
import OddSingularVector.OSP.Lower

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The order (II) of the basis -/

theorem posE_lt_ff_iff (a b : Idx N M) :
    posE (some (false, b) : IdxO N M) < posE (some (false, a)) ↔ ordE b < ordE a := by
  rw [posE_false, posE_false]

theorem posE_lt_tt_iff (a b : Idx N M) :
    posE (some (true, b) : IdxO N M) < posE (some (true, a)) ↔ ordE a < ordE b := by
  have ha := ordE_lt a
  have hb := ordE_lt b
  rw [posE_true, posE_true]
  omega

theorem posE_not_lt_tf (a b : Idx N M) :
    ¬ posE (some (true, a) : IdxO N M) < posE (some (false, b)) :=
  not_lt.mpr (le_of_lt (posE_lt_ft b a))

/-- `ordE b < ordE a` with `a` an `ε` forces `b` to be an `ε`. -/
theorem ordE_lt_of_ge_N {a b : Idx N M} (h : ordE b < ordE a) (ha : N ≤ (a : ℕ)) :
    N ≤ (b : ℕ) := by
  have hb := b.isLt
  have ha' := a.isLt
  by_contra hb'
  rw [ordE_ge_N a ha, ordE_lt_N b (not_le.mp hb')] at h
  omega

/-- `ordE b < ordE a` with `b` a `δ` forces `a` to be a `δ`, and then `b < a`. -/
theorem ordE_lt_of_lt_N {a b : Idx N M} (h : ordE b < ordE a) (hb : (b : ℕ) < N) :
    (a : ℕ) < N ∧ (b : ℕ) < a := by
  have ha' := a.isLt
  rw [ordE_lt_N b hb] at h
  by_cases ha : (a : ℕ) < N
  · rw [ordE_lt_N a ha] at h
    exact ⟨ha, by omega⟩
  · rw [ordE_ge_N a (not_lt.mp ha)] at h
    omega

/-! ### Lower matrices and the `ε`-degree -/

/-- `X` is strictly lower triangular for the order `posE`. -/
def LowME (X : Matrix (IdxO N M) (IdxO N M) K) : Prop :=
  ∀ i j, X i j ≠ 0 → posE j < posE i

/-- The `ε`-degree of a basis vector of `V`. -/
def dE : IdxO N M → ℤ
  | some (false, a) => if N ≤ (a : ℕ) then 1 else 0
  | some (true, a) => if N ≤ (a : ℕ) then -1 else 0
  | none => 0

/-- `X` has `ε`-degree `k`. -/
def DegME (k : ℤ) (X : Matrix (IdxO N M) (IdxO N M) K) : Prop :=
  ∀ i j, X i j ≠ 0 → dE i - dE j = k

theorem dE_f (a : Idx N M) :
    dE (some (false, a) : IdxO N M) = if N ≤ (a : ℕ) then 1 else 0 := rfl

theorem dE_t (a : Idx N M) :
    dE (some (true, a) : IdxO N M) = if N ≤ (a : ℕ) then -1 else 0 := rfl

theorem dE_n : dE (none : IdxO N M) = 0 := rfl

theorem LowME.add {X Y : Matrix (IdxO N M) (IdxO N M) K} (hX : LowME X) (hY : LowME Y) :
    LowME (X + Y) := by
  intro i j h
  by_cases h1 : X i j = 0
  · refine hY i j fun h2 => h ?_
    rw [Matrix.add_apply, h1, h2, add_zero]
  · exact hX i j h1

theorem LowME.smul {X : Matrix (IdxO N M) (IdxO N M) K} (c : K) (hX : LowME X) :
    LowME (c • X) := by
  intro i j h
  refine hX i j fun h1 => h ?_
  rw [Matrix.smul_apply, h1, smul_zero]

theorem LowME.neg {X : Matrix (IdxO N M) (IdxO N M) K} (hX : LowME X) : LowME (-X) := by
  intro i j h
  refine hX i j fun h1 => h ?_
  rw [Matrix.neg_apply, h1, neg_zero]

theorem LowME.sub {X Y : Matrix (IdxO N M) (IdxO N M) K} (hX : LowME X) (hY : LowME Y) :
    LowME (X - Y) := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

theorem lowME_zero : LowME (0 : Matrix (IdxO N M) (IdxO N M) K) := fun _ _ h => absurd rfl h

theorem LowME.sum {ι : Type*} (s : Finset ι) {X : ι → Matrix (IdxO N M) (IdxO N M) K}
    (h : ∀ a ∈ s, LowME (X a)) : LowME (∑ a ∈ s, X a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact lowME_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem LowME.mul {X Y : Matrix (IdxO N M) (IdxO N M) K} (hX : LowME X) (hY : LowME Y) :
    LowME (X * Y) := by
  intro i j h
  obtain ⟨k, h1, h2⟩ := exists_of_mul_ne_zero h
  exact lt_trans (hY k j h2) (hX i k h1)

theorem DegME.add {k : ℤ} {X Y : Matrix (IdxO N M) (IdxO N M) K} (hX : DegME k X)
    (hY : DegME k Y) : DegME k (X + Y) := by
  intro i j h
  by_cases h1 : X i j = 0
  · refine hY i j fun h2 => h ?_
    rw [Matrix.add_apply, h1, h2, add_zero]
  · exact hX i j h1

theorem DegME.smul {k : ℤ} {X : Matrix (IdxO N M) (IdxO N M) K} (c : K) (hX : DegME k X) :
    DegME k (c • X) := by
  intro i j h
  refine hX i j fun h1 => h ?_
  rw [Matrix.smul_apply, h1, smul_zero]

theorem DegME.sub {k : ℤ} {X Y : Matrix (IdxO N M) (IdxO N M) K} (hX : DegME k X)
    (hY : DegME k Y) : DegME k (X - Y) := by
  intro i j h
  by_cases h1 : X i j = 0
  · refine hY i j fun h2 => h ?_
    rw [Matrix.sub_apply, h1, h2, sub_zero]
  · exact hX i j h1

theorem DegME.mul {k l : ℤ} {X Y : Matrix (IdxO N M) (IdxO N M) K} (hX : DegME k X)
    (hY : DegME l Y) : DegME (k + l) (X * Y) := by
  intro i j h
  obtain ⟨c, h1, h2⟩ := exists_of_mul_ne_zero h
  have e1 := hX i c h1
  have e2 := hY c j h2
  omega

theorem lowME_single {i j : IdxO N M} (h : posE j < posE i) (c : K) :
    LowME (Matrix.single i j c) := by
  intro i' j' hne
  rw [Matrix.single_apply] at hne
  by_cases e : i = i' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := e
    exact h
  · rw [ite_neg' e] at hne
    exact absurd rfl hne

theorem degME_single {i j : IdxO N M} {k : ℤ} (h : dE i - dE j = k) (c : K) :
    DegME k (Matrix.single i j c) := by
  intro i' j' hne
  rw [Matrix.single_apply] at hne
  by_cases e : i = i' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := e
    exact h
  · rw [ite_neg' e] at hne
    exact absurd rfl hne

/-! ### The matrices of the lowering generators of (II) -/

theorem lowME_T {a b : Idx N M} (h : ordE b < ordE a) : LowME (mat K false (.T a b)) :=
  (lowME_single ((posE_lt_ff_iff a b).mpr h) 1).add
    ((lowME_single ((posE_lt_tt_iff b a).mpr h) 1).smul _)

theorem lowME_Q (a b : Idx N M) : LowME (mat K false (.Q a b)) :=
  (lowME_single (posE_lt_ft b a) 1).add ((lowME_single (posE_lt_ft a b) 1).smul _)

/-- A combination of the matrices of the generators has no entry in the row or the column of the
vector of weight zero. -/
theorem lincomb_mat_none (c : Gen N M →₀ K) (i : IdxO N M) :
    Finsupp.linearCombination K (mat K false) c none i = 0 ∧
      Finsupp.linearCombination K (mat K false) c i none = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨rfl, rfl⟩
  | add f g hf hg =>
    rw [map_add, Matrix.add_apply, Matrix.add_apply, hf.1, hf.2, hg.1, hg.2, add_zero]
    exact ⟨rfl, rfl⟩
  | single g a =>
    rw [Finsupp.linearCombination_single, Matrix.smul_apply, Matrix.smul_apply,
      (mat_none (K := K) g i).1, (mat_none (K := K) g i).2, smul_zero]
    exact ⟨rfl, rfl⟩

/-! ### A lower matrix of `osp(2M|2N)` is determined by its leading entries -/

theorem eq_zero_of_leadE [CharZero K] (Z : Matrix (IdxO N M) (IdxO N M) K)
    (hs : starM K Z = -Z) (hl : LowME Z) (hz : ∀ i : IdxO N M, Z none i = 0 ∧ Z i none = 0)
    (h1 : ∀ a b : Idx N M, ordE b < ordE a → Z (some (false, a)) (some (false, b)) = 0)
    (h2 : ∀ a b : Idx N M, a < b → Z (some (true, a)) (some (false, b)) = 0)
    (h3 : ∀ a : Idx N M, (a : ℕ) < N → Z (some (true, a)) (some (false, a)) = 0) : Z = 0 := by
  have low : ∀ i j : IdxO N M, ¬ posE j < posE i → Z i j = 0 := by
    intro i j h
    by_contra hne
    exact h (hl i j hne)
  ext i j
  rw [Matrix.zero_apply]
  rcases i with _ | ⟨_ | _, a⟩
  · exact (hz j).1
  · rcases j with _ | ⟨_ | _, b⟩
    · exact (hz _).2
    · by_cases h : ordE b < ordE a
      · exact h1 a b h
      · exact low _ _ (fun h' => h ((posE_lt_ff_iff a b).mp h'))
    · exact low _ _ (not_lt.mpr (le_of_lt (posE_lt_ft a b)))
  · rcases j with _ | ⟨_ | _, b⟩
    · exact (hz _).2
    · rcases lt_trichotomy a b with h | h | h
      · exact h2 a b h
      · subst h
        by_cases ha : (a : ℕ) < N
        · exact h3 a ha
        · have e := starM_entry hs (some (true, a)) (some (false, a))
          have t : thO K (some (true, a) : IdxO N M) (some (false, a)) = 1 := by
            rw [thO_tf, ite_neg' (fun h' => ha h'.1)]
          rw [t, one_mul] at e
          have e' : Z (some (true, a)) (some (false, a)) = -Z (some (true, a)) (some (false, a)) :=
            e
          have e2 : (2 : K) * Z (some (true, a)) (some (false, a)) = 0 := by linear_combination e'
          exact (mul_eq_zero.mp e2).resolve_left two_ne_zero
      · exact entry_zero_of_mirror hs (h2 b a h)
    · by_cases h : ordE a < ordE b
      · exact entry_zero_of_mirror hs (h1 b a h)
      · exact low _ _ (fun h' => h ((posE_lt_tt_iff a b).mp h'))

/-! ### The decomposition -/

/-- The coefficients of a lower matrix of `osp(2M|2N)` in the lowering generators of (II). -/
noncomputable def cLE (X : Matrix (IdxO N M) (IdxO N M) K) : Gen N M →₀ K :=
  (∑ a : Idx N M, ∑ b : Idx N M,
      if ordE b < ordE a then Finsupp.single (Gen.T a b) (X (some (false, a)) (some (false, b)))
      else 0)
    + (∑ a : Idx N M, ∑ b : Idx N M,
      if a < b then Finsupp.single (Gen.Q a b) (X (some (true, a)) (some (false, b))) else 0)
    + (∑ a : Idx N M,
      if (a : ℕ) < N then
        Finsupp.single (Gen.Q a a) ((2 : K)⁻¹ * X (some (true, a)) (some (false, a))) else 0)

theorem lincomb_cLE {A : Type*} [AddCommGroup A] [Module K A] (f : Gen N M → A)
    (X : Matrix (IdxO N M) (IdxO N M) K) :
    Finsupp.linearCombination K f (cLE X)
      = (∑ a : Idx N M, ∑ b : Idx N M,
          if ordE b < ordE a then X (some (false, a)) (some (false, b)) • f (.T a b) else 0)
        + (∑ a : Idx N M, ∑ b : Idx N M,
          if a < b then X (some (true, a)) (some (false, b)) • f (.Q a b) else 0)
        + (∑ a : Idx N M,
          if (a : ℕ) < N then ((2 : K)⁻¹ * X (some (true, a)) (some (false, a))) • f (.Q a a)
          else 0) := by
  unfold cLE
  simp only [map_add, map_sum, apply_ite (Finsupp.linearCombination K f), map_zero,
    Finsupp.linearCombination_single]

theorem lowME_ite {p : Prop} [Decidable p] {A : Matrix (IdxO N M) (IdxO N M) K}
    (h : p → LowME A) : LowME (if p then A else 0) := by
  split_ifs with hp
  · exact h hp
  · exact lowME_zero

theorem lowME_lincomb_cLE (X : Matrix (IdxO N M) (IdxO N M) K) :
    LowME (Finsupp.linearCombination K (mat K false) (cLE X)) := by
  rw [lincomb_cLE]
  refine LowME.add (LowME.add ?_ ?_) ?_
  · exact LowME.sum _ fun a _ => LowME.sum _ fun b _ => lowME_ite fun h => (lowME_T h).smul _
  · exact LowME.sum _ fun a _ => LowME.sum _ fun b _ => lowME_ite fun _ => (lowME_Q a b).smul _
  · exact LowME.sum _ fun a _ => lowME_ite fun _ => (lowME_Q a a).smul _

/-- **The decomposition of a lower matrix of `osp(2M|2N)` for the order (II).** -/
theorem decLE [CharZero K] (X : Matrix (IdxO N M) (IdxO N M) K)
    (hs : starM K X = -X) (hl : LowME X)
    (hz : ∀ i : IdxO N M, X none i = 0 ∧ X i none = 0) :
    Finsupp.linearCombination K (mat K false) (cLE X) = X := by
  have key : X - Finsupp.linearCombination K (mat K false) (cLE X) = 0 := by
    refine eq_zero_of_leadE _ ?_ (hl.sub (lowME_lincomb_cLE X)) ?_ ?_ ?_ ?_
    · rw [starM_sub, hs, starM_lincomb]
      abel
    · intro i
      rw [Matrix.sub_apply, Matrix.sub_apply, (hz i).1, (hz i).2,
        (lincomb_mat_none (cLE X) i).1, (lincomb_mat_none (cLE X) i).2, sub_zero]
      exact ⟨rfl, rfl⟩
    · intro c d hdc
      rw [Matrix.sub_apply, lincomb_cLE]
      simp only [Matrix.add_apply, Matrix.sum_apply, ite_mat_apply, Matrix.smul_apply,
        smul_eq_mul, mat_T_ff, mat_Q_ff, mul_zero, ite_self, Finset.sum_const_zero,
        add_zero]
      have e : ∀ a b : Idx N M,
          (if ordE b < ordE a then
              X (some (false, a)) (some (false, b)) * (if a = c ∧ b = d then 1 else 0)
            else 0)
          = if a = c ∧ b = d then
              (if ordE b < ordE a then X (some (false, a)) (some (false, b)) else 0)
            else 0 := by
        intro a b
        split_ifs <;> simp
      simp only [e]
      rw [sum_sum_ite_and, ite_pos' hdc, sub_self]
    · intro c d hcd
      rw [Matrix.sub_apply, lincomb_cLE]
      simp only [Matrix.add_apply, Matrix.sum_apply, ite_mat_apply, Matrix.smul_apply,
        smul_eq_mul, mat_T_tf, mat_Q_tf, mul_zero, ite_self, Finset.sum_const_zero, zero_add]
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
      rw [Matrix.sub_apply, lincomb_cLE]
      simp only [Matrix.add_apply, Matrix.sum_apply, ite_mat_apply, Matrix.smul_apply,
        smul_eq_mul, mat_T_tf, mat_Q_tf, mul_zero, ite_self, Finset.sum_const_zero, zero_add]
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
  exact (sub_eq_zero.mp key).symm

/-! ### Brackets of lowering generators in the enveloping algebra -/

/-- The bracket of two matrices of generators has no entry in the row or the column of `none`. -/
theorem sbr_mat_none (x y : Gen N M) (s : K) (i : IdxO N M) :
    (mat K false x * mat K false y - s • (mat K false y * mat K false x)) none i = 0 ∧
      (mat K false x * mat K false y - s • (mat K false y * mat K false x)) i none = 0 := by
  constructor
  · rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [(mat_none (K := K) _ _).1, zero_mul, Finset.sum_const_zero, smul_zero, sub_zero]
  · rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [(mat_none (K := K) _ _).2, mul_zero, Finset.sum_const_zero, smul_zero, sub_zero]

/-- The super bracket of two lowering generators of (II), in the enveloping algebra, is the
combination of lowering generators read off from the bracket of their matrices. -/
theorem gen_bracket_lowE [CharZero K] (x y : Gen N M)
    (hx : LowME (mat K false x)) (hy : LowME (mat K false y)) :
    gen K false x * gen K false y - sgO K x y • (gen K false y * gen K false x)
      = Finsupp.linearCombination K (gen K false)
          (cLE (mat K false x * mat K false y - sgO K x y • (mat K false y * mat K false x))) := by
  refine gen_bracket false x y _
    (decLE _ ?_ ((hx.mul hy).sub ((hy.mul hx).smul _)) (sbr_mat_none x y _)).symm
  rw [sgO_eq]
  exact starM_sbr _ _ _ _ (mat_parity false x) (mat_parity false y) (starM_mat false x)
    (starM_mat false y)

/-- A combination `cLE X` lies in the span of the images of a set of generators that contains
every generator with a non-zero coefficient. -/
theorem lincomb_cLE_mem {A : Type*} [AddCommGroup A] [Module K A] (f : Gen N M → A)
    (X : Matrix (IdxO N M) (IdxO N M) K) (S : Set (Gen N M))
    (hT : ∀ a b : Idx N M, ordE b < ordE a → X (some (false, a)) (some (false, b)) ≠ 0 →
      Gen.T a b ∈ S)
    (hQ : ∀ a b : Idx N M, a < b → X (some (true, a)) (some (false, b)) ≠ 0 → Gen.Q a b ∈ S)
    (hD : ∀ a : Idx N M, (a : ℕ) < N → X (some (true, a)) (some (false, a)) ≠ 0 →
      Gen.Q a a ∈ S) :
    Finsupp.linearCombination K f (cLE X) ∈ Submodule.span K (f '' S) := by
  have key : ∀ (c : K) (g : Gen N M), (c ≠ 0 → g ∈ S) → c • f g ∈ Submodule.span K (f '' S) := by
    intro c g h
    by_cases hc : c = 0
    · rw [hc, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, h hc, rfl⟩)
  rw [lincomb_cLE]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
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

end OddSingularVector
