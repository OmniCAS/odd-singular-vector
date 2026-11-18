/-
The gradient of an invariant polynomial.

Let `P` be a polynomial in the even lowering generators of `g_0` which is killed by the derivations
`DE odd (mat h)ᵀ` of the transposes of these generators. Its gradient matrix
`gradM P = ∑_g ∂_g P · mat g` is a lower triangular matrix of `g_0` with polynomial entries, and
the invariance of `P` says that the commutator `gradE P` of the generic element
`gradY = ∑_h X_h · (mat h)ᵀ` with `gradM P` vanishes below the diagonal (`gradE_eq_zero`).

A matrix with this property vanishes below the first subdiagonal of every block in which the
generic element has non-zero entries between consecutive positions (`grad_chain`,
`gradM_eq_zero_of_pivots`). For `osp(2M+1|2N)` this applies to the two blocks `gl(N)` and
`so(2M+1)` of `g_0`: an invariant polynomial involves only the variables of the simple generators
(`pderiv_eq_zero_of_invB`).

Everything except the pivots of the block `so(2M+1)` and the final statement is proved for
`osp(2M|2N)` and `osp(2M+1|2N)` alike; in particular the statement for the block `gl(N)`
(`pderiv_eq_zero_of_inv_gl`).
-/
import OddSingularVector.OSP.Invariant

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### A derivation is determined by its values on the variables -/

/-- A derivation of a polynomial ring in finitely many variables is determined by its values on
the variables: `D p = ∑_g ∂_g p · D (X_g)`. -/
theorem grad_derivation_eq_sum {σ : Type*} [Fintype σ]
    (D : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    D p = ∑ g : σ, MvPolynomial.pderiv g p * D (MvPolynomial.X g) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
    symm
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [Derivation.map_algebraMap, zero_mul]
  | add p q hp hq =>
    rw [map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_add, add_mul]
  | mul_X p g hp =>
    have e : ∀ g' : σ, MvPolynomial.pderiv g' (p * MvPolynomial.X g) * D (MvPolynomial.X g')
        = MvPolynomial.X g * (MvPolynomial.pderiv g' p * D (MvPolynomial.X g'))
          + p * (if g' = g then D (MvPolynomial.X g') else 0) := by
      intro g'
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases h : g = g'
      · rw [ite_pos' h, ite_pos' h.symm]
        ring
      · rw [ite_neg' h, ite_neg' (fun h' => h h'.symm)]
        ring
    rw [Finset.sum_congr rfl fun g' _ => e g', Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ g, ite_pos' (Finset.mem_univ g), ← hp,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

/-- The derivation `DE odd E` in terms of the partial derivatives. -/
theorem grad_DE_eq_sum (odd : Bool) (E : Matrix (IdxO N M) (IdxO N M) K)
    (P : MvPolynomial (LE odd N M) K) :
    DE odd E P = ∑ g : LE odd N M, MvPolynomial.pderiv g P * DE odd E (MvPolynomial.X g) :=
  grad_derivation_eq_sum (DE odd E) P

/-! ### The gradient matrix and the generic element -/

/-- The gradient matrix of a polynomial `P`: the entries of `∑_g ∂_g P · mat g`. -/
noncomputable def gradM (odd : Bool) (P : MvPolynomial (LE odd N M) K) (i k : IdxO N M) :
    MvPolynomial (LE odd N M) K :=
  ∑ g : LE odd N M, mat K odd g.1 i k • MvPolynomial.pderiv g P

variable (K) in
/-- The generic element of `g_0`: the entries of `∑_h X_h · (mat h)ᵀ`. -/
noncomputable def gradY (odd : Bool) (i k : IdxO N M) : MvPolynomial (LE odd N M) K :=
  ∑ g : LE odd N M, mat K odd g.1 k i • MvPolynomial.X g

/-- The entries of the commutator of the generic element with the gradient matrix of `P`. -/
noncomputable def gradE (odd : Bool) (P : MvPolynomial (LE odd N M) K) (i j : IdxO N M) :
    MvPolynomial (LE odd N M) K :=
  ∑ k, (gradY K odd i k * gradM odd P k j - gradM odd P i k * gradY K odd k j)

/-- The commutator of the generic element with the gradient matrix, expanded on the generators. -/
theorem gradE_eq_sum (odd : Bool) (P : MvPolynomial (LE odd N M) K) (i j : IdxO N M) :
    gradE odd P i j = ∑ g : LE odd N M, ∑ g' : LE odd N M,
      ((mat K odd g'.1)ᵀ * mat K odd g.1 - mat K odd g.1 * (mat K odd g'.1)ᵀ) i j
        • (MvPolynomial.pderiv g P * MvPolynomial.X g') := by
  have e1 : ∀ k : IdxO N M,
      gradY K odd i k * gradM odd P k j - gradM odd P i k * gradY K odd k j
      = ∑ g : LE odd N M, ∑ g' : LE odd N M,
          (mat K odd g'.1 k i * mat K odd g.1 k j - mat K odd g.1 i k * mat K odd g'.1 j k)
            • (MvPolynomial.pderiv g P * MvPolynomial.X g') := by
    intro k
    unfold gradY gradM
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g' _ => ?_
    simp only [MvPolynomial.smul_eq_C_mul, map_sub, map_mul]
    ring
  unfold gradE
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [← Finset.sum_smul, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_sub_distrib]
  simp only [Matrix.transpose_apply]

/-- The derivation of the transpose of an even lowering generator `h` of `g_0`, applied to `P`,
is minus the entry of the commutator of the generic element with the gradient matrix of `P` at
the leading position of `h`. -/
theorem DE_transpose_eq_neg_gradE [CharZero K] (odd : Bool) (P : MvPolynomial (LE odd N M) K)
    (h : LE odd N M) :
    DE odd (mat K odd h.1)ᵀ P = -gradE odd P (leadI h.1).1 (leadI h.1).2 := by
  rw [grad_DE_eq_sum, gradE_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [DE_X, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun g' _ => ?_
  have ha := cgE_anti (K := K) odd g.2 h.2 g'.2
  unfold cgE at ha
  rw [ha, neg_smul, mul_neg, mul_smul_comm]

/-! ### Entries, supports and mirror rules -/

/-- The entry of the gradient matrix at the leading position of a generator is the partial
derivative. -/
theorem gradM_lead (odd : Bool) (P : MvPolynomial (LE odd N M) K) (g₀ : LE odd N M) :
    gradM odd P (leadI g₀.1).1 (leadI g₀.1).2 = MvPolynomial.pderiv g₀ P := by
  classical
  unfold gradM
  rw [Finset.sum_eq_single g₀]
  · rw [mat_lead odd g₀.2.nl g₀.2.nl, ite_pos' rfl, one_smul]
  · intro g _ hne
    rw [mat_lead odd g₀.2.nl g.2.nl, ite_neg' (fun e => hne (Subtype.ext e)), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The entry of the generic element at the transpose of the leading position of a generator is
the variable. -/
theorem gradY_lead (odd : Bool) (h₀ : LE odd N M) :
    gradY K odd (leadI h₀.1).2 (leadI h₀.1).1 = MvPolynomial.X h₀ := by
  classical
  unfold gradY
  rw [Finset.sum_eq_single h₀]
  · rw [mat_lead odd h₀.2.nl h₀.2.nl, ite_pos' rfl, one_smul]
  · intro h _ hne
    rw [mat_lead odd h₀.2.nl h.2.nl, ite_neg' (fun e => hne (Subtype.ext e)), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The generic element of `g_0` is, in each row, the generic element of the block of the row. -/
theorem gradY_eq_Ygen (odd : Bool) (i k : IdxO N M) :
    gradY K odd i k = Ygen odd (pO i) i k := by
  unfold gradY Ygen
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : mat K odd g.1 k i = 0
  · rw [h, zero_smul]
    split_ifs <;> rfl
  · rw [ite_pos' (mat_type odd g.2 h).2.symm]

/-- A non-zero entry of the matrix of an even lowering generator of `g_0` is below the diagonal,
inside a block and of `δ`-degree zero; when `odd = false` it is not in the row or the column of
the vector of weight zero. -/
theorem grad_mat_ne_zero (odd : Bool) (g : LE odd N M) {i j : IdxO N M}
    (h : mat K odd g.1 i j ≠ 0) :
    (posV j : Idx (DV N M) 0) < posV i ∧ pO i = pO j ∧ dO i = dO j
      ∧ (odd = false → i ≠ none ∧ j ≠ none) := by
  have t := mat_type odd g.2 h
  have d := (g.2.deg (K := K)) i j h
  refine ⟨(g.2.low (K := K)) i j h, t.1.trans t.2.symm, sub_eq_zero.mp d, ?_⟩
  rintro rfl
  constructor
  · rintro rfl
    exact h (mat_none g.1 j).1
  · rintro rfl
    exact h (mat_none g.1 i).2

/-- The support of the gradient matrix: below the diagonal, inside the blocks. -/
theorem gradM_ne_zero (odd : Bool) {P : MvPolynomial (LE odd N M) K} {i j : IdxO N M}
    (h : gradM odd P i j ≠ 0) :
    (posV j : Idx (DV N M) 0) < posV i ∧ pO i = pO j ∧ dO i = dO j
      ∧ (odd = false → i ≠ none ∧ j ≠ none) := by
  have hex : ∃ g : LE odd N M, mat K odd g.1 i j ≠ 0 := by
    by_contra hcon
    apply h
    unfold gradM
    refine Finset.sum_eq_zero fun g _ => ?_
    have : mat K odd g.1 i j = 0 := by
      by_contra hne
      exact hcon ⟨g, hne⟩
    rw [this, zero_smul]
  obtain ⟨g, hg⟩ := hex
  exact grad_mat_ne_zero odd g hg

/-- The support of the generic element: above the diagonal, inside the blocks. -/
theorem gradY_ne_zero (odd : Bool) {i k : IdxO N M} (h : gradY K odd i k ≠ 0) :
    (posV i : Idx (DV N M) 0) < posV k ∧ pO i = pO k ∧ dO i = dO k
      ∧ (odd = false → i ≠ none ∧ k ≠ none) := by
  have hex : ∃ g : LE odd N M, mat K odd g.1 k i ≠ 0 := by
    by_contra hcon
    apply h
    unfold gradY
    refine Finset.sum_eq_zero fun g _ => ?_
    have : mat K odd g.1 k i = 0 := by
      by_contra hne
      exact hcon ⟨g, hne⟩
    rw [this, zero_smul]
  obtain ⟨g, hg⟩ := hex
  have := grad_mat_ne_zero odd g hg
  exact ⟨this.1, this.2.1.symm, this.2.2.1.symm,
    fun ho => ⟨(this.2.2.2 ho).2, (this.2.2.2 ho).1⟩⟩

/-- The mirror entry of the gradient matrix. -/
theorem gradM_mirror (odd : Bool) (P : MvPolynomial (LE odd N M) K) (i j : IdxO N M) :
    gradM odd P (barO j) (barO i) = (-thO K i j) • gradM odd P i j := by
  unfold gradM
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mirror_entry (starM_mat odd g.1) i j, smul_smul]

/-- The mirror entry of the generic element. -/
theorem gradY_mirror (odd : Bool) (i k : IdxO N M) :
    gradY K odd (barO k) (barO i) = (-thO K k i) • gradY K odd i k := by
  unfold gradY
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mirror_entry (starM_mat odd g.1) k i, smul_smul]

/-- Inside a block the sign `θ(a,b)` is the product `g_a g_b`. -/
theorem grad_thO_eq {a b : IdxO N M} (h : pO a = pO b) : thO K a b = gO K a * gO K b := by
  unfold thO
  rw [h]
  cases pO b <;> simp

/-- The mirror entry of the gradient matrix, with the signs `g`. -/
theorem gradM_mirror' (odd : Bool) (P : MvPolynomial (LE odd N M) K) (i j : IdxO N M) :
    gradM odd P (barO j) (barO i) = (-(gO K i * gO K j)) • gradM odd P i j := by
  rw [gradM_mirror]
  by_cases h : gradM odd P i j = 0
  · rw [h, smul_zero, smul_zero]
  · rw [grad_thO_eq (gradM_ne_zero odd h).2.1]

/-- The mirror entry of the generic element, with the signs `g`. -/
theorem gradY_mirror' (odd : Bool) (i k : IdxO N M) :
    gradY K odd (barO k) (barO i) = (-(gO K i * gO K k)) • gradY K odd i k := by
  rw [gradY_mirror]
  by_cases h : gradY K odd i k = 0
  · rw [h, smul_zero, smul_zero]
  · rw [grad_thO_eq (gradY_ne_zero odd h).2.1.symm, mul_comm]

/-- The mirror entry of the commutator of the generic element with the gradient matrix. -/
theorem gradE_mirror (odd : Bool) (P : MvPolynomial (LE odd N M) K) (i j : IdxO N M) :
    gradE odd P (barO j) (barO i) = (-(gO K i * gO K j)) • gradE odd P i j := by
  unfold gradE
  rw [Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (Function.Involutive.toPerm (barO (N := N) (M := M)) barO_barO)
    _ _ fun k => ?_
  show (-(gO K i * gO K j)) • (gradY K odd i k * gradM odd P k j
      - gradM odd P i k * gradY K odd k j)
    = gradY K odd (barO j) (barO k) * gradM odd P (barO k) (barO i)
      - gradM odd P (barO j) (barO k) * gradY K odd (barO k) (barO i)
  rw [gradY_mirror' odd k j, gradM_mirror' odd P i k, gradM_mirror' odd P k j,
    gradY_mirror' odd i k]
  have hk : (MvPolynomial.C (gO K k) * MvPolynomial.C (gO K k)
      : MvPolynomial (LE odd N M) K) = 1 := by
    rw [← map_mul, gO_mul_self, map_one]
  simp only [MvPolynomial.smul_eq_C_mul, map_neg, map_mul]
  linear_combination (-(MvPolynomial.C (gO K i) * MvPolynomial.C (gO K j)
    * (gradY K odd k j * gradM odd P i k - gradM odd P k j * gradY K odd i k))) * hk

/-- The commutator of the generic element with the gradient matrix vanishes at a position as soon
as it vanishes at the mirror position. -/
theorem gradE_eq_zero_of_mirror (odd : Bool) (P : MvPolynomial (LE odd N M) K) {i j : IdxO N M}
    (h : gradE odd P (barO j) (barO i) = 0) : gradE odd P i j = 0 := by
  have e := gradE_mirror odd P i j
  rw [h] at e
  have hne : -(gO K i * gO K j) ≠ 0 := by
    intro hz
    have h1 := gO_mul_self (K := K) i
    have h2 := gO_mul_self (K := K) j
    have : (1 : K) = 0 := by
      linear_combination (-(gO K i * gO K j)) * hz - (gO K j * gO K j) * h1 - h2
    exact one_ne_zero this
  exact (smul_eq_zero.mp e.symm).resolve_left hne

/-- At a position of the block of the `ε`'s which is its own mirror, the commutator of the
generic element with the gradient matrix vanishes. -/
theorem gradE_self_mirror [CharZero K] (odd : Bool) (P : MvPolynomial (LE odd N M) K)
    (j : IdxO N M) (hj : pO j = false) : gradE odd P (barO j) j = 0 := by
  have h := gradE_mirror odd P (barO j) j
  rw [barO_barO] at h
  have hg : gO K (barO j) * gO K j = 1 := by
    have := gO_mul_bar (K := K) j
    rw [hj] at this
    rw [mul_comm]
    exact this
  rw [hg, neg_one_smul] at h
  have h2 : (2 : K) • gradE odd P (barO j) j = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### The commutator vanishes below the diagonal -/

/-- A position below the diagonal and of `δ`-degree zero is the leading position of an even
lowering generator of `g_0`, or the mirror of one, or its own mirror in the block of the
`ε`'s. -/
theorem grad_lower_cases (odd : Bool) {i j : IdxO N M} (hd : dO i = dO j)
    (hlt : (posV j : Idx (DV N M) 0) < posV i) (hn : odd = false → i ≠ none ∧ j ≠ none) :
    (∃ h : LE odd N M, leadI h.1 = (i, j)) ∨ (∃ h : LE odd N M, leadI h.1 = (barO j, barO i))
      ∨ (i = barO j ∧ pO j = false) := by
  have ho : (i = none ∨ j = none) → odd = true := by
    intro hij
    cases odd
    · rcases hij with h | h
      · exact absurd h (hn rfl).1
      · exact absurd h (hn rfl).2
    · rfl
  rw [Fin.lt_def] at hlt
  rcases i with _ | ⟨_ | _, a⟩ <;> rcases j with _ | ⟨_ | _, b⟩
  · exact absurd hlt (lt_irrefl _)
  · -- `(none, (0, b))`: the mirror of the leading position of `Rm b`
    have hb : N ≤ (b : ℕ) := by
      by_contra h
      rw [dO_n, dO_f, ite_pos' (not_le.mp h)] at hd
      exact absurd hd (by norm_num)
    have hLE : IsLE odd (.Rm b : Gen N M) := ⟨ho (Or.inl rfl), hb⟩
    exact Or.inr (Or.inl ⟨⟨.Rm b, hLE⟩, rfl⟩)
  · have hb := b.isLt
    rw [posV_none, posV_true] at hlt
    omega
  · have ha := a.isLt
    rw [posV_none, posV_false] at hlt
    omega
  · -- `((0, a), (0, b))`: the leading position of `T a b`
    rw [posV_false, posV_false] at hlt
    have hLE : IsLE odd (.T a b : Gen N M) := by
      refine ⟨Fin.lt_def.mpr hlt, fun hb => ?_⟩
      by_contra ha
      rw [dO_f, dO_f, ite_neg' ha, ite_pos' hb] at hd
      exact absurd hd (by norm_num)
    exact Or.inl ⟨⟨.T a b, hLE⟩, rfl⟩
  · have ha := a.isLt
    have hb := b.isLt
    rw [posV_true, posV_false] at hlt
    omega
  · -- `((1, a), none)`: the leading position of `Rm a`
    have ha : N ≤ (a : ℕ) := by
      by_contra h
      rw [dO_t, dO_n, ite_pos' (not_le.mp h)] at hd
      exact absurd hd (by norm_num)
    have hLE : IsLE odd (.Rm a : Gen N M) := ⟨ho (Or.inr rfl), ha⟩
    exact Or.inl ⟨⟨.Rm a, hLE⟩, rfl⟩
  · -- `((1, a), (0, b))`: the leading position of `Q a b`, or its mirror, or its own mirror
    have ha : N ≤ (a : ℕ) := by
      by_contra h
      rw [dO_t, dO_f, ite_pos' (not_le.mp h)] at hd
      by_cases hb : (b : ℕ) < N
      · rw [ite_pos' hb] at hd
        exact absurd hd (by norm_num)
      · rw [ite_neg' hb] at hd
        exact absurd hd (by norm_num)
    have hb : N ≤ (b : ℕ) := by
      by_contra h
      rw [dO_t, dO_f, ite_neg' (not_lt.mpr ha), ite_pos' (not_le.mp h)] at hd
      exact absurd hd (by norm_num)
    rcases Nat.lt_trichotomy (a : ℕ) b with h | h | h
    · have hLE : IsLE odd (.Q a b : Gen N M) := ⟨ha, Fin.lt_def.mpr h⟩
      exact Or.inl ⟨⟨.Q a b, hLE⟩, rfl⟩
    · have e : a = b := Fin.ext h
      subst e
      exact Or.inr (Or.inr ⟨rfl, decide_eq_false (not_lt.mpr hb)⟩)
    · have hLE : IsLE odd (.Q b a : Gen N M) := ⟨hb, Fin.lt_def.mpr h⟩
      exact Or.inr (Or.inl ⟨⟨.Q b a, hLE⟩, rfl⟩)
  · -- `((1, a), (1, b))`: the mirror of the leading position of `T b a`
    have ha := a.isLt
    have hb := b.isLt
    rw [posV_true, posV_true] at hlt
    have hLE : IsLE odd (.T b a : Gen N M) := by
      refine ⟨Fin.lt_def.mpr (by omega), fun ha' => ?_⟩
      by_contra hb'
      rw [dO_t, dO_t, ite_pos' ha', ite_neg' hb'] at hd
      exact absurd hd (by norm_num)
    exact Or.inr (Or.inl ⟨⟨.T b a, hLE⟩, rfl⟩)

/-- For an invariant polynomial, the commutator of the generic element with the gradient matrix
vanishes at the leading positions of the even lowering generators of `g_0`. -/
theorem gradE_lead_eq_zero [CharZero K] (odd : Bool) (P : MvPolynomial (LE odd N M) K)
    (hinv : ∀ h : LE odd N M, DE odd (mat K odd h.1)ᵀ P = 0) (h : LE odd N M) :
    gradE odd P (leadI h.1).1 (leadI h.1).2 = 0 := by
  have e := DE_transpose_eq_neg_gradE odd P h
  rw [hinv h] at e
  exact neg_eq_zero.mp e.symm

/-- **The commutator of the generic element with the gradient matrix of an invariant polynomial
vanishes below the diagonal.** -/
theorem gradE_eq_zero [CharZero K] (odd : Bool) (P : MvPolynomial (LE odd N M) K)
    (hinv : ∀ h : LE odd N M, DE odd (mat K odd h.1)ᵀ P = 0) {i j : IdxO N M}
    (hlt : (posV j : Idx (DV N M) 0) < posV i) : gradE odd P i j = 0 := by
  by_cases hd : dO i = dO j ∧ (odd = false → i ≠ none ∧ j ≠ none)
  · rcases grad_lower_cases odd hd.1 hlt hd.2 with ⟨h, hh⟩ | ⟨h, hh⟩ | ⟨rfl, hj⟩
    · -- a leading position: the invariance
      have e := gradE_lead_eq_zero odd P hinv h
      rw [hh] at e
      exact e
    · -- the mirror of a leading position
      have e := gradE_lead_eq_zero odd P hinv h
      rw [hh] at e
      exact gradE_eq_zero_of_mirror odd P e
    · -- a position which is its own mirror
      exact gradE_self_mirror odd P j hj
  · -- outside the blocks every term vanishes
    unfold gradE
    refine Finset.sum_eq_zero fun k _ => ?_
    have z1 : gradY K odd i k * gradM odd P k j = 0 := by
      by_contra hne
      have h1 := gradY_ne_zero odd (left_ne_zero_of_mul hne)
      have h2 := gradM_ne_zero odd (right_ne_zero_of_mul hne)
      exact hd ⟨h1.2.2.1.trans h2.2.2.1, fun ho => ⟨(h1.2.2.2 ho).1, (h2.2.2.2 ho).2⟩⟩
    have z2 : gradM odd P i k * gradY K odd k j = 0 := by
      by_contra hne
      have h1 := gradM_ne_zero odd (left_ne_zero_of_mul hne)
      have h2 := gradY_ne_zero odd (right_ne_zero_of_mul hne)
      exact hd ⟨h1.2.2.1.trans h2.2.2.1, fun ho => ⟨(h1.2.2.2 ho).1, (h2.2.2.2 ho).2⟩⟩
    rw [z1, z2, sub_zero]

/-! ### The chain lemma -/

/-- **The chain lemma.** Let `Y` be a matrix which is strictly upper triangular for the positions
`p` and preserves a block `S`, with a non-zero entry `Y c c'` from every position `c` of the
block to the next position `c'` (as soon as the block has a position at least two steps after
`c`). If `Y` commutes with `G` at the positions of the block below the diagonal, then inside the
block `G` vanishes below the first subdiagonal.

The proof is a descending induction on the depth `p a - p c` and, for a given depth, on the
row `p a`: the equation at `(a, c')` isolates `G a c * Y c c'`. -/
theorem grad_chain {ι A : Type*} [Fintype ι] [Semiring A] [NoZeroDivisors A]
    (p : ι → ℕ) (hp : Function.Injective p) (S : ι → Prop) (G Y : ι → ι → A)
    (hY : ∀ i j, Y i j ≠ 0 → p i < p j ∧ (S i ↔ S j))
    (hpiv : ∀ c a, S c → S a → p c + 2 ≤ p a → ∃ c', p c' = p c + 1 ∧ Y c c' ≠ 0)
    (heq : ∀ i j, S i → S j → p j < p i → ∑ k, Y i k * G k j = ∑ k, G i k * Y k j)
    {a c : ι} (ha : S a) (hc : S c) (hac : p c + 2 ≤ p a) : G a c = 0 := by
  obtain ⟨D, hD⟩ : ∃ D, ∀ i, p i ≤ D :=
    ⟨Finset.univ.sup p, fun i => Finset.le_sup (Finset.mem_univ i)⟩
  have key : ∀ (n m : ℕ) (a c : ι), S a → S c → p c + 2 ≤ p a → D - (p a - p c) = n →
      D - p a = m → G a c = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro a c ha hc hac hn hm
        obtain ⟨c', hc'p, hc'Y⟩ := hpiv c a hc ha hac
        have hSc' : S c' := (hY c c' hc'Y).2.mp hc
        have e := heq a c' ha hSc' (by omega)
        have ha' := hD a
        -- the left side: the entries of `G` are deeper, or as deep and in a later row
        have hL : ∑ k, Y a k * G k c' = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hz : Y a k = 0
          · rw [hz, zero_mul]
          · obtain ⟨hlt, hS⟩ := hY a k hz
            have hSk : S k := hS.mp ha
            have hk := hD k
            by_cases hk1 : p k = p a + 1
            · rw [ihm (D - p k) (by omega) k c' hSk hSc' (by omega) (by omega) rfl, mul_zero]
            · rw [ihn (D - (p k - p c')) (by omega) (D - p k) k c' hSk hSc' (by omega) rfl rfl,
                mul_zero]
        -- the right side: the entries of `G` other than `G a c` are deeper
        rw [hL, Finset.sum_eq_single c] at e
        · exact (mul_eq_zero.mp e.symm).resolve_right hc'Y
        · intro k _ hk
          by_cases hz : Y k c' = 0
          · rw [hz, mul_zero]
          · obtain ⟨hlt, hS⟩ := hY k c' hz
            have hSk : S k := hS.mpr hSc'
            have hne : p k ≠ p c := fun h => hk (hp h)
            rw [ihn (D - (p a - p k)) (by omega) (D - p a) a k ha hSk (by omega) rfl rfl,
              zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
  exact key _ _ a c ha hc hac rfl rfl

/-- The chain lemma for the gradient matrix of an invariant polynomial, in the block of the
positions of `δ`-degree `d`: if the generic element has non-zero entries between consecutive
positions of the block, the gradient matrix vanishes below the first subdiagonal of the block. -/
theorem gradM_eq_zero_of_pivots [CharZero K] (odd : Bool) (P : MvPolynomial (LE odd N M) K)
    (hinv : ∀ h : LE odd N M, DE odd (mat K odd h.1)ᵀ P = 0) (d : ℤ)
    (hpiv : ∀ c a : IdxO N M, dO c = d → dO a = d →
      ((posV c : Idx (DV N M) 0) : ℕ) + 2 ≤ (posV a : Idx (DV N M) 0) →
      ∃ c' : IdxO N M, ((posV c' : Idx (DV N M) 0) : ℕ) = (posV c : Idx (DV N M) 0) + 1
        ∧ gradY K odd c c' ≠ 0)
    {a c : IdxO N M} (ha : dO a = d) (hc : dO c = d)
    (hac : ((posV c : Idx (DV N M) 0) : ℕ) + 2 ≤ (posV a : Idx (DV N M) 0)) :
    gradM odd P a c = 0 := by
  refine grad_chain (fun i : IdxO N M => ((posV i : Idx (DV N M) 0) : ℕ))
    (fun i j h => posV_injective (Fin.ext h)) (fun i => dO i = d) (gradM odd P) (gradY K odd)
    ?_ hpiv ?_ ha hc hac
  · intro i j h
    have := gradY_ne_zero odd h
    exact ⟨Fin.lt_def.mp this.1, by rw [this.2.2.1]⟩
  · intro i j _ _ hlt
    have := gradE_eq_zero odd P hinv (Fin.lt_def.mpr hlt)
    unfold gradE at this
    rw [Finset.sum_sub_distrib] at this
    exact sub_eq_zero.mp this

/-! ### The pivots -/

/-- The positions of `δ`-degree `1` are the positions `(0, a)` with `a` a `δ`. -/
theorem grad_dO_eq_one {i : IdxO N M} (h : dO i = 1) :
    ∃ a : Idx N M, i = some (false, a) ∧ (a : ℕ) < N := by
  rcases i with _ | ⟨_ | _, a⟩
  · rw [dO_n] at h
    exact absurd h (by norm_num)
  · refine ⟨a, rfl, ?_⟩
    by_contra hn
    rw [dO_f, ite_neg' hn] at h
    exact absurd h (by norm_num)
  · exfalso
    rw [dO_t] at h
    by_cases ha : (a : ℕ) < N
    · rw [ite_pos' ha] at h
      exact absurd h (by norm_num)
    · rw [ite_neg' ha] at h
      exact absurd h (by norm_num)

/-- The positions of `δ`-degree `0` are those of the block of the `ε`'s. -/
theorem grad_dO_eq_zero_iff (k : IdxO N M) : dO k = 0 ↔ pO k = false := by
  rcases k with _ | ⟨_ | _, a⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · show (if (a : ℕ) < N then (1 : ℤ) else 0) = 0 ↔ decide ((a : ℕ) < N) = false
    by_cases h : (a : ℕ) < N <;> simp [h]
  · show (if (a : ℕ) < N then (-1 : ℤ) else 0) = 0 ↔ decide ((a : ℕ) < N) = false
    by_cases h : (a : ℕ) < N <;> simp [h]

/-- The block of the `ε`'s is an interval of positions. -/
theorem grad_pO_false_iff (k : IdxO N M) :
    pO k = false ↔ N ≤ ((posV k : Idx (DV N M) 0) : ℕ)
      ∧ ((posV k : Idx (DV N M) 0) : ℕ) + N ≤ 2 * (N + M) := by
  rcases k with _ | ⟨_ | _, a⟩
  · rw [posV_none]
    exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => rfl⟩
  · have ha := a.isLt
    rw [posV_false]
    show decide ((a : ℕ) < N) = false ↔ _
    rw [decide_eq_false_iff_not]
    omega
  · have ha := a.isLt
    rw [posV_true]
    show decide ((a : ℕ) < N) = false ↔ _
    rw [decide_eq_false_iff_not]
    omega

/-- Every position is the position of a basis vector. -/
theorem grad_exists_posV (n : ℕ) (hn : n ≤ 2 * (N + M)) :
    ∃ k : IdxO N M, ((posV k : Idx (DV N M) 0) : ℕ) = n := by
  rcases Nat.lt_trichotomy n (N + M) with h | h | h
  · exact ⟨some (false, ⟨n, h⟩), rfl⟩
  · exact ⟨none, h.symm⟩
  · refine ⟨some (true, ⟨2 * (N + M) - n, by omega⟩), ?_⟩
    rw [posV_true]
    simp only
    omega

/-- The pivots of the block `gl(N)`: the variables of the generators `T (c + 1) c`. -/
theorem grad_pivot_gl (odd : Bool) (c a : IdxO N M) (hc : dO c = 1) (ha : dO a = 1)
    (hac : ((posV c : Idx (DV N M) 0) : ℕ) + 2 ≤ (posV a : Idx (DV N M) 0)) :
    ∃ c' : IdxO N M, ((posV c' : Idx (DV N M) 0) : ℕ) = (posV c : Idx (DV N M) 0) + 1
      ∧ gradY K odd c c' ≠ 0 := by
  obtain ⟨c₀, rfl, hc₀⟩ := grad_dO_eq_one hc
  obtain ⟨a₀, rfl, ha₀⟩ := grad_dO_eq_one ha
  rw [posV_false, posV_false] at hac
  have hlt : (c₀ : ℕ) + 1 < N + M := by
    have := a₀.isLt
    omega
  set c₁ : Idx N M := ⟨(c₀ : ℕ) + 1, hlt⟩ with hc₁
  have hLE : IsLE odd (.T c₁ c₀ : Gen N M) := by
    refine ⟨Fin.lt_def.mpr (by rw [hc₁]; simp), fun _ => ?_⟩
    rw [hc₁]
    simp only
    omega
  refine ⟨some (false, c₁), ?_, ?_⟩
  · rw [posV_false, posV_false, hc₁]
  · have h : gradY K odd (some (false, c₀)) (some (false, c₁))
        = MvPolynomial.X (⟨.T c₁ c₀, hLE⟩ : LE odd N M) :=
      gradY_lead (K := K) odd (⟨.T c₁ c₀, hLE⟩ : LE odd N M)
    rw [h]
    exact MvPolynomial.X_ne_zero _

/-- The pivots of the block `so(2M+1)`: every position of the block which is not the last one is
followed by a position of the block, and the entry of the generic element between them is not
zero (`pred_pivotB`). -/
theorem grad_pivot_soB (c a : IdxO N M) (hc : dO c = 0) (ha : dO a = 0)
    (hac : ((posV c : Idx (DV N M) 0) : ℕ) + 2 ≤ (posV a : Idx (DV N M) 0)) :
    ∃ c' : IdxO N M, ((posV c' : Idx (DV N M) 0) : ℕ) = (posV c : Idx (DV N M) 0) + 1
      ∧ gradY K true c c' ≠ 0 := by
  have hc' := (grad_pO_false_iff c).mp ((grad_dO_eq_zero_iff c).mp hc)
  have ha' := (grad_pO_false_iff a).mp ((grad_dO_eq_zero_iff a).mp ha)
  obtain ⟨k, hk⟩ := grad_exists_posV (N := N) (M := M)
    (((posV c : Idx (DV N M) 0) : ℕ) + 1) (by omega)
  have hkp : pO k = false := (grad_pO_false_iff k).mpr (by omega)
  obtain ⟨i, hi, hne⟩ := pred_pivotB (K := K) k hkp (by omega)
  have hic : i = c := posV_injective (Fin.ext (by omega))
  subst hic
  refine ⟨k, hk, ?_⟩
  rw [gradY_eq_Ygen, (grad_dO_eq_zero_iff i).mp hc]
  exact hne

/-! ### An invariant polynomial involves only the variables of the simple generators -/

/-- In the block `gl(N)`, an invariant polynomial involves only the variables of the generators
`T (b + 1) b`. -/
theorem pderiv_eq_zero_of_inv_gl [CharZero K] (odd : Bool) (P : MvPolynomial (LE odd N M) K)
    (hinv : ∀ h : LE odd N M, DE odd (mat K odd h.1)ᵀ P = 0) (a b : Idx N M)
    (hLE : IsLE odd (.T a b : Gen N M)) (ha : (a : ℕ) < N) (hab : (b : ℕ) + 2 ≤ a) :
    MvPolynomial.pderiv (⟨.T a b, hLE⟩ : LE odd N M) P = 0 := by
  rw [← gradM_lead odd P (⟨.T a b, hLE⟩ : LE odd N M)]
  exact gradM_eq_zero_of_pivots odd P hinv 1 (grad_pivot_gl odd)
    (a := some (false, a)) (c := some (false, b)) (by rw [dO_f, ite_pos' ha])
    (by rw [dO_f, ite_pos' (by omega)]) (by rw [posV_false, posV_false]; exact hab)

/-- The simple even lowering generators of `g_0` for `osp(2M+1|2N)`. -/
def IsSimpleB : Gen N M → Prop
  | .T a b => (a : ℕ) = (b : ℕ) + 1
  | .Rm a => (a : ℕ) + 1 = N + M
  | _ => False

/-- An invariant polynomial involves only the variables of the simple generators. -/
theorem pderiv_eq_zero_of_invB [CharZero K] (P : MvPolynomial (LE true N M) K)
    (hinv : ∀ h : LE true N M, DE true (mat K true h.1)ᵀ P = 0)
    (g : LE true N M) (hg : ¬ IsSimpleB g.1) : MvPolynomial.pderiv g P = 0 := by
  obtain ⟨g, hLE⟩ := g
  cases g with
  | T a b =>
    have h1 : (b : ℕ) < a := Fin.lt_def.mp hLE.1
    have h2 : (a : ℕ) ≠ (b : ℕ) + 1 := hg
    by_cases hb : (b : ℕ) < N
    · -- the block `gl(N)`
      exact pderiv_eq_zero_of_inv_gl true P hinv a b hLE (hLE.2 hb) (by omega)
    · -- the block `so(2M+1)`, the position `((0, a), (0, b))`
      have ha : ¬ (a : ℕ) < N := by omega
      rw [← gradM_lead true P (⟨.T a b, hLE⟩ : LE true N M)]
      exact gradM_eq_zero_of_pivots true P hinv 0 grad_pivot_soB
        (a := some (false, a)) (c := some (false, b)) (by rw [dO_f, ite_neg' ha])
        (by rw [dO_f, ite_neg' hb]) (by rw [posV_false, posV_false]; omega)
  | Q a b =>
    -- the block `so(2M+1)`, the position `((1, a), (0, b))`
    have h1 : N ≤ (a : ℕ) := hLE.1
    have h2 : (a : ℕ) < b := Fin.lt_def.mp hLE.2
    have hb := b.isLt
    rw [← gradM_lead true P (⟨.Q a b, hLE⟩ : LE true N M)]
    exact gradM_eq_zero_of_pivots true P hinv 0 grad_pivot_soB
      (a := some (true, a)) (c := some (false, b)) (by rw [dO_t, ite_neg' (by omega)])
      (by rw [dO_f, ite_neg' (by omega)]) (by rw [posV_false, posV_true]; omega)
  | Rm a =>
    -- the block `so(2M+1)`, the position `((1, a), none)`
    have h1 : N ≤ (a : ℕ) := hLE.2
    have h2 : (a : ℕ) + 1 ≠ N + M := hg
    have ha := a.isLt
    rw [← gradM_lead true P (⟨.Rm a, hLE⟩ : LE true N M)]
    exact gradM_eq_zero_of_pivots true P hinv 0 grad_pivot_soB
      (a := some (true, a)) (c := none) (by rw [dO_t, ite_neg' (by omega)])
      dO_n (by rw [posV_none, posV_true]; omega)
  | P a b => exact hLE.elim
  | Rp a => exact hLE.elim

end OddSingularVector
