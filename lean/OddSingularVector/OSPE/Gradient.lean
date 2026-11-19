/-
The gradient of an invariant polynomial, for the Borel subalgebra (II) of `osp(2M|2N)`.

This is `OSP/Gradient.lean` for (II). Let `P` be a polynomial in the even lowering generators of
`g_0 = gl(M) ⊕ sp(2N)` which is killed by the derivations `DEE (mat h)ᵀ` of the transposes of these
generators. Its gradient matrix `gradME P = ∑_g ∂_g P · mat g` is a lower triangular matrix of `g_0`
with polynomial entries, and the invariance of `P` says that the commutator `gradEE P` of the
(weighted) generic element `gradYE = ∑_h (lcE h)⁻¹ X_h · (mat h)ᵀ` with `gradME P` vanishes below
the diagonal (`gradEE_eq_zero`).

By the chain lemma `grad_chain` of `OSP/Gradient.lean`, such a matrix vanishes below the first
subdiagonal of every block in which the generic element has non-zero entries between consecutive
positions. The blocks are those of `ε`-degree `1` (the `(0, ε)`'s, `gl(M)`; pivots `T (b+1) b`) and
`0` (the inner block of the `δ`'s and `δ̄`'s, `sp(2N)`; pivots of `pred_pivotE`). Hence an invariant
polynomial involves only the variables of the simple generators `T (b+1) b` and `Q (N-1) (N-1)`
(`pderiv_eq_zero_of_invE`).
-/
import OddSingularVector.OSPE.Invariant

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-- The derivation `DEE E` in terms of the partial derivatives. -/
theorem grad_DEE_eq_sum (E : Matrix (IdxO N M) (IdxO N M) K) (P : MvPolynomial (LEE N M) K) :
    DEE E P = ∑ g : LEE N M, MvPolynomial.pderiv g P * DEE E (MvPolynomial.X g) :=
  grad_derivation_eq_sum (DEE E) P

/-! ### The gradient matrix and the generic element -/

/-- The gradient matrix of a polynomial `P`: the entries of `∑_g ∂_g P · mat g`. -/
noncomputable def gradME (P : MvPolynomial (LEE N M) K) (i k : IdxO N M) :
    MvPolynomial (LEE N M) K :=
  ∑ g : LEE N M, mat K false g.1 i k • MvPolynomial.pderiv g P

variable (K) in
/-- The generic element of `g_0`: the entries of `∑_h (lcE h)⁻¹ X_h · (mat h)ᵀ`. -/
noncomputable def gradYE (i k : IdxO N M) : MvPolynomial (LEE N M) K :=
  ∑ g : LEE N M, ((lcE K g.1)⁻¹ * mat K false g.1 k i) • MvPolynomial.X g

/-- The entries of the commutator of the generic element with the gradient matrix of `P`. -/
noncomputable def gradEE (P : MvPolynomial (LEE N M) K) (i j : IdxO N M) :
    MvPolynomial (LEE N M) K :=
  ∑ k, (gradYE K i k * gradME P k j - gradME P i k * gradYE K k j)

/-- The commutator of the generic element with the gradient matrix, expanded on the generators. -/
theorem gradEE_eq_sum (P : MvPolynomial (LEE N M) K) (i j : IdxO N M) :
    gradEE P i j = ∑ g : LEE N M, ∑ g' : LEE N M,
      ((lcE K g'.1)⁻¹ *
        ((mat K false g'.1)ᵀ * mat K false g.1 - mat K false g.1 * (mat K false g'.1)ᵀ) i j)
        • (MvPolynomial.pderiv g P * MvPolynomial.X g') := by
  have e1 : ∀ k : IdxO N M,
      gradYE K i k * gradME P k j - gradME P i k * gradYE K k j
      = ∑ g : LEE N M, ∑ g' : LEE N M,
          ((lcE K g'.1)⁻¹ * (mat K false g'.1 k i * mat K false g.1 k j
            - mat K false g.1 i k * mat K false g'.1 j k))
            • (MvPolynomial.pderiv g P * MvPolynomial.X g') := by
    intro k
    unfold gradYE gradME
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g' _ => ?_
    simp only [MvPolynomial.smul_eq_C_mul, map_sub, map_mul]
    ring
  unfold gradEE
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_sub_distrib]
  simp only [Matrix.transpose_apply]

/-- The derivation of the transpose of an even lowering generator `h` of `g_0`, applied to `P`,
is minus the entry of the commutator of the generic element with the gradient matrix of `P` at
the leading position of `h`. -/
theorem DEE_transpose_eq_neg_gradEE [CharZero K] (P : MvPolynomial (LEE N M) K) (h : LEE N M) :
    DEE (mat K false h.1)ᵀ P = -gradEE P (leadI h.1).1 (leadI h.1).2 := by
  rw [grad_DEE_eq_sum, gradEE_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [DEE_X, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [coefE_transpose_comm, cgEE_anti g.2 h.2 g'.2, mul_smul_comm]
  show _ = -(((lcE K g'.1)⁻¹ * cgEE K g.1 g'.1 h.1) • _)
  rw [mul_neg, neg_smul]

/-! ### Entries, supports and mirror rules -/

/-- The entry of the gradient matrix at the leading position of a generator is the partial
derivative, times the leading coefficient. -/
theorem gradME_lead (P : MvPolynomial (LEE N M) K) (g₀ : LEE N M) :
    gradME P (leadI g₀.1).1 (leadI g₀.1).2 = lcE K g₀.1 • MvPolynomial.pderiv g₀ P := by
  classical
  unfold gradME
  rw [Finset.sum_eq_single g₀]
  · rw [mat_leadE g₀.2.nl g₀.2.nl, ite_pos' rfl]
  · intro g _ hne
    rw [mat_leadE g₀.2.nl g.2.nl, ite_neg' (fun e => hne (Subtype.ext e)), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The entry of the generic element at the transpose of the leading position of a generator is
the variable. -/
theorem gradYE_lead [CharZero K] (h₀ : LEE N M) :
    gradYE K (leadI h₀.1).2 (leadI h₀.1).1 = MvPolynomial.X h₀ := by
  classical
  unfold gradYE
  rw [Finset.sum_eq_single h₀]
  · rw [mat_leadE h₀.2.nl h₀.2.nl, ite_pos' rfl, inv_mul_cancel₀ (lcE_ne_zero h₀.1), one_smul]
  · intro h _ hne
    rw [mat_leadE h₀.2.nl h.2.nl, ite_neg' (fun e => hne (Subtype.ext e)), mul_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The generic element of `g_0` is, in each row, the generic element of the block of the row. -/
theorem gradYE_eq_YgenE (i k : IdxO N M) :
    gradYE K i k = YgenE (pO i) i k := by
  unfold gradYE YgenE
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : mat K false g.1 k i = 0
  · rw [h, mul_zero, zero_smul]
    split_ifs <;> rfl
  · rw [ite_pos' (mat_typeE g.2 h).2.symm]

/-- A non-zero entry of the matrix of an even lowering generator of `g_0` is below the diagonal,
inside a block, of `ε`-degree zero, and not in the row or the column of `none`. -/
theorem grad_mat_ne_zeroE (g : LEE N M) {i j : IdxO N M}
    (h : mat K false g.1 i j ≠ 0) :
    posE j < posE i ∧ pO i = pO j ∧ dE i = dE j ∧ i ≠ none ∧ j ≠ none := by
  have t := mat_typeE g.2 h
  have d := (g.2.deg (K := K)) i j h
  refine ⟨(g.2.low (K := K)) i j h, t.1.trans t.2.symm, sub_eq_zero.mp d, ?_, ?_⟩
  · rintro rfl
    exact h (mat_none g.1 j).1
  · rintro rfl
    exact h (mat_none g.1 i).2

/-- The support of the gradient matrix: below the diagonal, inside the blocks. -/
theorem gradME_ne_zero {P : MvPolynomial (LEE N M) K} {i j : IdxO N M}
    (h : gradME P i j ≠ 0) :
    posE j < posE i ∧ pO i = pO j ∧ dE i = dE j ∧ i ≠ none ∧ j ≠ none := by
  have hex : ∃ g : LEE N M, mat K false g.1 i j ≠ 0 := by
    by_contra hcon
    apply h
    unfold gradME
    refine Finset.sum_eq_zero fun g _ => ?_
    have : mat K false g.1 i j = 0 := by
      by_contra hne
      exact hcon ⟨g, hne⟩
    rw [this, zero_smul]
  obtain ⟨g, hg⟩ := hex
  exact grad_mat_ne_zeroE g hg

/-- The support of the generic element: above the diagonal, inside the blocks. -/
theorem gradYE_ne_zero {i k : IdxO N M} (h : gradYE K i k ≠ 0) :
    posE i < posE k ∧ pO i = pO k ∧ dE i = dE k ∧ i ≠ none ∧ k ≠ none := by
  have hex : ∃ g : LEE N M, mat K false g.1 k i ≠ 0 := by
    by_contra hcon
    apply h
    unfold gradYE
    refine Finset.sum_eq_zero fun g _ => ?_
    have : mat K false g.1 k i = 0 := by
      by_contra hne
      exact hcon ⟨g, hne⟩
    rw [this, mul_zero, zero_smul]
  obtain ⟨g, hg⟩ := hex
  have := grad_mat_ne_zeroE g hg
  exact ⟨this.1, this.2.1.symm, this.2.2.1.symm, this.2.2.2.2, this.2.2.2.1⟩

/-- The mirror entry of the gradient matrix. -/
theorem gradME_mirror (P : MvPolynomial (LEE N M) K) (i j : IdxO N M) :
    gradME P (barO j) (barO i) = (-thO K i j) • gradME P i j := by
  unfold gradME
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mirror_entry (starM_mat false g.1) i j, smul_smul]

/-- The mirror entry of the generic element. -/
theorem gradYE_mirror (i k : IdxO N M) :
    gradYE K (barO k) (barO i) = (-thO K k i) • gradYE K i k := by
  unfold gradYE
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mirror_entry (starM_mat false g.1) k i, smul_smul]
  congr 1
  ring

/-- The mirror entry of the gradient matrix, with the signs `g`. -/
theorem gradME_mirror' (P : MvPolynomial (LEE N M) K) (i j : IdxO N M) :
    gradME P (barO j) (barO i) = (-(gO K i * gO K j)) • gradME P i j := by
  rw [gradME_mirror]
  by_cases h : gradME P i j = 0
  · rw [h, smul_zero, smul_zero]
  · rw [grad_thO_eq (gradME_ne_zero h).2.1]

/-- The mirror entry of the generic element, with the signs `g`. -/
theorem gradYE_mirror' (i k : IdxO N M) :
    gradYE K (barO k) (barO i) = (-(gO K i * gO K k)) • gradYE K i k := by
  rw [gradYE_mirror]
  by_cases h : gradYE K i k = 0
  · rw [h, smul_zero, smul_zero]
  · rw [grad_thO_eq (gradYE_ne_zero h).2.1.symm, mul_comm]

/-- The mirror entry of the commutator of the generic element with the gradient matrix. -/
theorem gradEE_mirror (P : MvPolynomial (LEE N M) K) (i j : IdxO N M) :
    gradEE P (barO j) (barO i) = (-(gO K i * gO K j)) • gradEE P i j := by
  unfold gradEE
  rw [Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (Function.Involutive.toPerm (barO (N := N) (M := M)) barO_barO)
    _ _ fun k => ?_
  show (-(gO K i * gO K j)) • (gradYE K i k * gradME P k j
      - gradME P i k * gradYE K k j)
    = gradYE K (barO j) (barO k) * gradME P (barO k) (barO i)
      - gradME P (barO j) (barO k) * gradYE K (barO k) (barO i)
  rw [gradYE_mirror' k j, gradME_mirror' P i k, gradME_mirror' P k j, gradYE_mirror' i k]
  have hk : (MvPolynomial.C (gO K k) * MvPolynomial.C (gO K k)
      : MvPolynomial (LEE N M) K) = 1 := by
    rw [← map_mul, gO_mul_self, map_one]
  simp only [MvPolynomial.smul_eq_C_mul, map_neg, map_mul]
  linear_combination (-(MvPolynomial.C (gO K i) * MvPolynomial.C (gO K j)
    * (gradYE K k j * gradME P i k - gradME P k j * gradYE K i k))) * hk

/-- The commutator of the generic element with the gradient matrix vanishes at a position as soon
as it vanishes at the mirror position. -/
theorem gradEE_eq_zero_of_mirror (P : MvPolynomial (LEE N M) K) {i j : IdxO N M}
    (h : gradEE P (barO j) (barO i) = 0) : gradEE P i j = 0 := by
  have e := gradEE_mirror P i j
  rw [h] at e
  have hne : -(gO K i * gO K j) ≠ 0 := by
    intro hz
    have h1 := gO_mul_self (K := K) i
    have h2 := gO_mul_self (K := K) j
    have : (1 : K) = 0 := by
      linear_combination (-(gO K i * gO K j)) * hz - (gO K j * gO K j) * h1 - h2
    exact one_ne_zero this
  exact (smul_eq_zero.mp e.symm).resolve_left hne

/-! ### The commutator vanishes below the diagonal -/

/-- A position below the diagonal, of `ε`-degree zero and away from `none`, is the leading
position of an even lowering generator of `g_0`, or the mirror of one. (Unlike `so(2M+1)` in (I),
no position of `g_0` is its own mirror without being a leading position: the leading position of
the long root vector `Q a a` is its own mirror.) -/
theorem grad_lower_casesE {i j : IdxO N M} (hd : dE i = dE j) (hlt : posE j < posE i)
    (hi : i ≠ none) (hj : j ≠ none) :
    (∃ h : LEE N M, leadI h.1 = (i, j)) ∨ (∃ h : LEE N M, leadI h.1 = (barO j, barO i)) := by
  rcases i with _ | ⟨_ | _, a⟩
  · exact absurd rfl hi
  all_goals rcases j with _ | ⟨_ | _, b⟩
  · exact absurd rfl hj
  · -- `((0, a), (0, b))`: the leading position of `T a b`
    rw [dE_f, dE_f] at hd
    have hLE : IsLEE (.T a b : Gen N M) :=
      ⟨(posE_lt_ff_iff a b).mp hlt, block_iff_of_dE (sub_eq_zero.mpr hd)⟩
    exact Or.inl ⟨⟨.T a b, hLE⟩, rfl⟩
  · exact absurd hlt (not_lt.mpr (le_of_lt (posE_lt_ft a b)))
  · exact absurd rfl hj
  · -- `((1, a), (0, b))`: the leading position of `Q a b` or the mirror of that of `Q b a`
    rw [dE_t, dE_f] at hd
    have ha : (a : ℕ) < N := by
      by_contra h
      rw [ite_pos' (not_lt.mp h)] at hd
      split_ifs at hd
    have hb : (b : ℕ) < N := by
      by_contra h
      rw [ite_pos' (not_lt.mp h)] at hd
      split_ifs at hd
      omega
    rcases le_or_gt a b with h | h
    · exact Or.inl ⟨⟨.Q a b, ⟨hb, h⟩⟩, rfl⟩
    · exact Or.inr ⟨⟨.Q b a, ⟨ha, le_of_lt h⟩⟩, rfl⟩
  · -- `((1, a), (1, b))`: the mirror of the leading position of `T b a`
    rw [dE_t, dE_t] at hd
    have hab : ((b : ℕ) < N ↔ (a : ℕ) < N) := by
      constructor
      · intro hb
        by_contra ha
        rw [ite_pos' (not_lt.mp ha), ite_neg' (not_le.mpr hb)] at hd
        omega
      · intro ha
        by_contra hb
        rw [ite_neg' (not_le.mpr ha), ite_pos' (not_lt.mp hb)] at hd
        omega
    have hLE : IsLEE (.T b a : Gen N M) := ⟨(posE_lt_tt_iff a b).mp hlt, hab⟩
    exact Or.inr ⟨⟨.T b a, hLE⟩, rfl⟩

/-- For an invariant polynomial, the commutator of the generic element with the gradient matrix
vanishes at the leading positions of the even lowering generators of `g_0`. -/
theorem gradEE_lead_eq_zero [CharZero K] (P : MvPolynomial (LEE N M) K)
    (hinv : ∀ h : LEE N M, DEE (mat K false h.1)ᵀ P = 0) (h : LEE N M) :
    gradEE P (leadI h.1).1 (leadI h.1).2 = 0 := by
  have e := DEE_transpose_eq_neg_gradEE P h
  rw [hinv h] at e
  exact neg_eq_zero.mp e.symm

/-- **The commutator of the generic element with the gradient matrix of an invariant polynomial
vanishes below the diagonal.** -/
theorem gradEE_eq_zero [CharZero K] (P : MvPolynomial (LEE N M) K)
    (hinv : ∀ h : LEE N M, DEE (mat K false h.1)ᵀ P = 0) {i j : IdxO N M}
    (hlt : posE j < posE i) : gradEE P i j = 0 := by
  by_cases hd : dE i = dE j ∧ i ≠ none ∧ j ≠ none
  · rcases grad_lower_casesE hd.1 hlt hd.2.1 hd.2.2 with ⟨h, hh⟩ | ⟨h, hh⟩
    · -- a leading position: the invariance
      have e := gradEE_lead_eq_zero P hinv h
      rw [hh] at e
      exact e
    · -- the mirror of a leading position
      have e := gradEE_lead_eq_zero P hinv h
      rw [hh] at e
      exact gradEE_eq_zero_of_mirror P e
  · -- outside the blocks every term vanishes
    unfold gradEE
    refine Finset.sum_eq_zero fun k _ => ?_
    have z1 : gradYE K i k * gradME P k j = 0 := by
      by_contra hne
      have h1 := gradYE_ne_zero (left_ne_zero_of_mul hne)
      have h2 := gradME_ne_zero (right_ne_zero_of_mul hne)
      exact hd ⟨h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1, h2.2.2.2.2⟩
    have z2 : gradME P i k * gradYE K k j = 0 := by
      by_contra hne
      have h1 := gradME_ne_zero (left_ne_zero_of_mul hne)
      have h2 := gradYE_ne_zero (right_ne_zero_of_mul hne)
      exact hd ⟨h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1, h2.2.2.2.2⟩
    rw [z1, z2, sub_zero]

/-- The chain lemma for the gradient matrix of an invariant polynomial, in the block of the
positions of `ε`-degree `d` (away from `none`): if the generic element has non-zero entries between
consecutive positions of the block, the gradient matrix vanishes below the first subdiagonal of the
block. -/
theorem gradME_eq_zero_of_pivotsE [CharZero K] (P : MvPolynomial (LEE N M) K)
    (hinv : ∀ h : LEE N M, DEE (mat K false h.1)ᵀ P = 0) (d : ℤ)
    (hpiv : ∀ c a : IdxO N M, dE c = d ∧ c ≠ none → dE a = d ∧ a ≠ none →
      posE c + 2 ≤ posE a → ∃ c' : IdxO N M, posE c' = posE c + 1 ∧ gradYE K c c' ≠ 0)
    {a c : IdxO N M} (ha : dE a = d ∧ a ≠ none) (hc : dE c = d ∧ c ≠ none)
    (hac : posE c + 2 ≤ posE a) :
    gradME P a c = 0 := by
  refine grad_chain (fun i : IdxO N M => posE i) posE_injective
    (fun i => dE i = d ∧ i ≠ none) (gradME P) (gradYE K) ?_ hpiv ?_ ha hc hac
  · intro i j h
    have := gradYE_ne_zero h
    refine ⟨this.1, ?_⟩
    rw [this.2.2.1]
    exact ⟨fun h' => ⟨h'.1, this.2.2.2.2⟩, fun h' => ⟨h'.1, this.2.2.2.1⟩⟩
  · intro i j _ _ hlt
    have := gradEE_eq_zero P hinv hlt
    unfold gradEE at this
    rw [Finset.sum_sub_distrib] at this
    exact sub_eq_zero.mp this

/-! ### The pivots -/

/-- The positions of `ε`-degree `1` are the positions `(0, a)` with `a` an `ε`. -/
theorem grad_dE_eq_one {i : IdxO N M} (h : dE i = 1) :
    ∃ a : Idx N M, i = some (false, a) ∧ N ≤ (a : ℕ) := by
  rcases i with _ | ⟨_ | _, a⟩
  · rw [dE_n] at h
    exact absurd h (by norm_num)
  · refine ⟨a, rfl, ?_⟩
    by_contra hn
    rw [dE_f, ite_neg' hn] at h
    exact absurd h (by norm_num)
  · exfalso
    rw [dE_t] at h
    split_ifs at h
    omega

/-- Away from `none`, the positions of `ε`-degree `0` are those of the inner block. -/
theorem grad_dE_eq_zero_iff {k : IdxO N M} (hk : k ≠ none) : dE k = 0 ↔ pO k = true := by
  rcases k with _ | ⟨_ | _, a⟩
  · exact absurd rfl hk
  · show (if N ≤ (a : ℕ) then (1 : ℤ) else 0) = 0 ↔ decide ((a : ℕ) < N) = true
    by_cases h : (a : ℕ) < N
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  · show (if N ≤ (a : ℕ) then (-1 : ℤ) else 0) = 0 ↔ decide ((a : ℕ) < N) = true
    by_cases h : (a : ℕ) < N
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]

/-- The inner block is the interval `[M, M + 2N)` of positions. -/
theorem grad_pO_true_iff {k : IdxO N M} (hk : k ≠ none) :
    pO k = true ↔ M ≤ posE k ∧ posE k < M + 2 * N := by
  rcases k with _ | ⟨_ | _, a⟩
  · exact absurd rfl hk
  · have ha := a.isLt
    show decide ((a : ℕ) < N) = true ↔ _
    rw [decide_eq_true_iff, posE_false]
    by_cases h : (a : ℕ) < N
    · rw [ordE_lt_N a h]
      omega
    · rw [ordE_ge_N a (not_lt.mp h)]
      omega
  · have ha := a.isLt
    show decide ((a : ℕ) < N) = true ↔ _
    rw [decide_eq_true_iff, posE_true]
    by_cases h : (a : ℕ) < N
    · rw [ordE_lt_N a h]
      omega
    · rw [ordE_ge_N a (not_lt.mp h)]
      omega

/-- Every position `< 2 (N + M)` is the position of a basis vector other than `none`. -/
theorem grad_exists_posE (n : ℕ) (hn : n < 2 * (N + M)) :
    ∃ k : IdxO N M, k ≠ none ∧ posE k = n := by
  refine ⟨atE n, ?_, posE_atE (le_of_lt hn)⟩
  intro h
  have := posE_atE (N := N) (M := M) (le_of_lt hn)
  rw [h, posE_none] at this
  omega

/-- The pivots of the block `gl(M)`: the variables of the generators `T (c + 1) c`. -/
theorem grad_pivot_glE [CharZero K] (c a : IdxO N M) (hc : dE c = 1 ∧ c ≠ none)
    (ha : dE a = 1 ∧ a ≠ none) (hac : posE c + 2 ≤ posE a) :
    ∃ c' : IdxO N M, posE c' = posE c + 1 ∧ gradYE K c c' ≠ 0 := by
  obtain ⟨c₀, rfl, hc₀⟩ := grad_dE_eq_one hc.1
  obtain ⟨a₀, rfl, ha₀⟩ := grad_dE_eq_one ha.1
  rw [posE_false, posE_false, ordE_ge_N c₀ hc₀, ordE_ge_N a₀ ha₀] at hac
  have hlt : (c₀ : ℕ) + 1 < N + M := by
    have := a₀.isLt
    omega
  set c₁ : Idx N M := ⟨(c₀ : ℕ) + 1, hlt⟩ with hc₁
  have hc₁N : N ≤ (c₁ : ℕ) := by rw [hc₁]; simp only; omega
  have hLE : IsLEE (.T c₁ c₀ : Gen N M) := by
    refine ⟨?_, ⟨fun h => absurd h (not_lt.mpr hc₁N), fun h => absurd h (not_lt.mpr hc₀)⟩⟩
    rw [ordE_ge_N c₁ hc₁N, ordE_ge_N c₀ hc₀, hc₁]
    simp only
    omega
  refine ⟨some (false, c₁), ?_, ?_⟩
  · rw [posE_false, posE_false, ordE_ge_N c₁ hc₁N, ordE_ge_N c₀ hc₀, hc₁]
    simp only
    omega
  · have h : gradYE K (some (false, c₀)) (some (false, c₁))
        = MvPolynomial.X (⟨.T c₁ c₀, hLE⟩ : LEE N M) :=
      gradYE_lead (K := K) (⟨.T c₁ c₀, hLE⟩ : LEE N M)
    rw [h]
    exact MvPolynomial.X_ne_zero _

/-- The pivots of the block `sp(2N)`: every position of the inner block which is not the last
one is followed by a position of the block, and the entry of the generic element between them is
not zero (`pred_pivotE`). -/
theorem grad_pivot_spE [CharZero K] (c a : IdxO N M) (hc : dE c = 0 ∧ c ≠ none)
    (ha : dE a = 0 ∧ a ≠ none) (hac : posE c + 2 ≤ posE a) :
    ∃ c' : IdxO N M, posE c' = posE c + 1 ∧ gradYE K c c' ≠ 0 := by
  have hcp := (grad_dE_eq_zero_iff hc.2).mp hc.1
  have hc' := (grad_pO_true_iff hc.2).mp hcp
  have ha' := (grad_pO_true_iff ha.2).mp ((grad_dE_eq_zero_iff ha.2).mp ha.1)
  obtain ⟨k, hkn, hk⟩ := grad_exists_posE (N := N) (M := M) (posE c + 1) (by omega)
  have hkp : pO k = true := (grad_pO_true_iff hkn).mpr (by omega)
  obtain ⟨i, hi, hne⟩ := pred_pivotE (K := K) k hkp (by omega)
  have hic : i = c := posE_injective (by omega)
  subst hic
  refine ⟨k, hk, ?_⟩
  rw [gradYE_eq_YgenE, hcp]
  exact hne

/-! ### An invariant polynomial involves only the variables of the simple generators -/

/-- The simple even lowering generators of `g_0 = gl(M) ⊕ sp(2N)` for (II): `T (b + 1) b` inside a
block, and the long root vector `Q (N - 1) (N - 1)`. -/
def IsSimpleE : Gen N M → Prop
  | .T a b => (a : ℕ) = (b : ℕ) + 1
  | .Q a b => (a : ℕ) + 1 = N ∧ (b : ℕ) + 1 = N
  | _ => False

/-- **An invariant polynomial involves only the variables of the simple generators.** -/
theorem pderiv_eq_zero_of_invE [CharZero K] (P : MvPolynomial (LEE N M) K)
    (hinv : ∀ h : LEE N M, DEE (mat K false h.1)ᵀ P = 0)
    (g : LEE N M) (hg : ¬ IsSimpleE g.1) : MvPolynomial.pderiv g P = 0 := by
  have key : gradME P (leadI g.1).1 (leadI g.1).2 = 0 → MvPolynomial.pderiv g P = 0 := by
    intro h
    rw [gradME_lead] at h
    exact (smul_eq_zero.mp h).resolve_left (lcE_ne_zero g.1)
  apply key
  obtain ⟨g, hLE⟩ := g
  cases g with
  | T a b =>
    have h1 : ordE b < ordE a := hLE.1
    have h2 : (a : ℕ) ≠ (b : ℕ) + 1 := hg
    by_cases hb : (b : ℕ) < N
    · -- the block `sp(2N)`, the position `((0, a), (0, b))`
      have ha : (a : ℕ) < N := hLE.2.mpr hb
      rw [ordE_lt_N a ha, ordE_lt_N b hb] at h1
      exact gradME_eq_zero_of_pivotsE P hinv 0 grad_pivot_spE
        (a := some (false, a)) (c := some (false, b))
        ⟨by rw [dE_f, ite_neg' (not_le.mpr ha)], Option.some_ne_none _⟩
        ⟨by rw [dE_f, ite_neg' (not_le.mpr hb)], Option.some_ne_none _⟩
        (by rw [posE_false, posE_false, ordE_lt_N a ha, ordE_lt_N b hb]; omega)
    · -- the block `gl(M)`, the position `((0, a), (0, b))`
      have ha : ¬ (a : ℕ) < N := fun ha => hb (hLE.2.mp ha)
      rw [ordE_ge_N a (not_lt.mp ha), ordE_ge_N b (not_lt.mp hb)] at h1
      exact gradME_eq_zero_of_pivotsE P hinv 1 grad_pivot_glE
        (a := some (false, a)) (c := some (false, b))
        ⟨by rw [dE_f, ite_pos' (not_lt.mp ha)], Option.some_ne_none _⟩
        ⟨by rw [dE_f, ite_pos' (not_lt.mp hb)], Option.some_ne_none _⟩
        (by
          rw [posE_false, posE_false, ordE_ge_N a (not_lt.mp ha), ordE_ge_N b (not_lt.mp hb)]
          omega)
  | Q a b =>
    -- the block `sp(2N)`, the position `((1, a), (0, b))`
    have hb : (b : ℕ) < N := hLE.1
    have hab : (a : ℕ) ≤ b := Fin.le_def.mp hLE.2
    have ha : (a : ℕ) < N := lt_of_le_of_lt hab hb
    have h2 : ¬ ((a : ℕ) + 1 = N ∧ (b : ℕ) + 1 = N) := hg
    exact gradME_eq_zero_of_pivotsE P hinv 0 grad_pivot_spE
      (a := some (true, a)) (c := some (false, b))
      ⟨by rw [dE_t, ite_neg' (not_le.mpr ha)], Option.some_ne_none _⟩
      ⟨by rw [dE_f, ite_neg' (not_le.mpr hb)], Option.some_ne_none _⟩
      (by
        rw [posE_true, posE_false, ordE_lt_N a ha, ordE_lt_N b hb]
        omega)
  | P a b => exact hLE.elim
  | Rp a => exact hLE.elim
  | Rm a => exact hLE.elim

end OddSingularVector
