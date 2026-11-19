/-
The symbol equations in matrix form, the identity of the generic element and the eliminations,
for the Borel subalgebra (II) of `osp(2M|2N)`.

This is `OSP/Invariant.lean` for (II). For a family `P` of polynomials indexed by the odd lowering
generators, `PhiME P` is the matrix `∑_c P_c · mat c` with polynomial entries; its rows at the
leading positions are the inner positions (the `δ`'s and `δ̄`'s, `M, …, M + 2N - 1`), its columns
the outer positions `(0, ε)` (`0, …, M - 1`).

The generic element of a block of `g_0 = gl(M) ⊕ sp(2N)` is `YgenE = ∑_h (lcE h)⁻¹ X_h · (mat h)ᵀ`:
the weight `(lcE h)⁻¹` (`1/2` for the long root vectors `Q a a`) makes the identity
`∑_h (lcE h)⁻¹ X_h · D_{(mat h)ᵀ} = 0` (`neatE`) hold, because the coefficient of the variable
`X_{g'}` in `D_{(mat h)ᵀ} X_g` is `cgEE g h g' / lcE g'` and `cgEE` is antisymmetric in `h, g'`
(`cgEE_anti`, from the cyclicity of the trace). Then the generic element of each block commutes with
`PhiME P` if `P` satisfies the symbol equations of all the transposes (`Y_eqE`).

* `col_elimE`: in a row of the inner block, `PhiME P` vanishes in the columns `(0, b)`,
  `N ≤ b`, `b + 1 < N + M` (pivots `T (b+1) b` of `gl(M)`, the `ε`'s are consecutive).
* `pred_pivotE`, `row_elimE`: every inner position after the first one `(0,0) = δ_1` has a
  predecessor with a non-zero entry of the generic element (`T q (q-1)`, the long root
  `Q (N-1) (N-1)`, and the mirrors of the `T (q+1) q`); so in every column of the outer block,
  `PhiME P` vanishes in all the inner rows except the first one.
-/
import OddSingularVector.OSPE.SingFam

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The pairing with a generator and the structure constants -/

/-- The pairing of the matrix of a normalised lowering generator of (II) with a matrix of `osp` is
twice the leading entry (also for `Q a a`, whose leading position is its own mirror). -/
theorem pair_leadE {g : Gen N M} (hg : IsNLE g)
    {Z : Matrix (IdxO N M) (IdxO N M) K} (hs : starM K Z = -Z) :
    ∑ a, ∑ b, mat K false g a b * Z a b = 2 * Z (leadI g).1 (leadI g).2 := by
  rw [mat_eq_FM_of_NLE hg, FM_single]
  have e : ∀ a b : IdxO N M,
      (Matrix.single (leadI g).1 (leadI g).2 (1 : K)
        + (-thO K (barO (leadI g).2) (barO (leadI g).1))
          • Matrix.single (barO (leadI g).2) (barO (leadI g).1) 1 :
            Matrix (IdxO N M) (IdxO N M) K) a b * Z a b
      = (Matrix.single (leadI g).1 (leadI g).2 (1 : K)) a b * Z a b
        + (-thO K (barO (leadI g).2) (barO (leadI g).1))
          * ((Matrix.single (barO (leadI g).2) (barO (leadI g).1) (1 : K)) a b * Z a b) := by
    intro a b
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_single_mul, sum_single_mul, mirror_entry hs, thO_bar_eq]
  linear_combination (Z (leadI g).1 (leadI g).2) * thO_mul_self (K := K) (leadI g).1 (leadI g).2

variable (K) in
/-- The entry at the leading position of `g'` of `[(mat h)ᵀ, mat g]`. -/
def cgEE (g h g' : Gen N M) : K :=
  ((mat K false h)ᵀ * mat K false g - mat K false g * (mat K false h)ᵀ) (leadI g').1 (leadI g').2

theorem cgEE_anti [CharZero K] {g h g' : Gen N M} (hg : IsLEE g)
    (hh : IsLEE h) (hg' : IsLEE g') : cgEE K g h g' = -cgEE K g g' h := by
  have hgp : ∀ i j, mat K false g i j ≠ 0 → pvV i j = false :=
    fun i j hne => (mat_parity false g i j hne).trans hg.par
  have hgz : ∀ i : IdxO N M, mat K false g none i = 0 ∧ mat K false g i none = 0 :=
    fun i => mat_none g i
  have s1 := (comm_propsE (isUp0E_transpose (K := K) ⟨h, hh⟩) false 0 hgp
    (starM_mat false g) (hg.deg (K := K)) hgz).1
  have s2 := (comm_propsE (isUp0E_transpose (K := K) ⟨g', hg'⟩) false 0 hgp
    (starM_mat false g) (hg.deg (K := K)) hgz).1
  have p1 := pair_leadE hg'.nl s1
  have p2 := pair_leadE hh.nl s2
  rw [pair_eq_trace] at p1 p2
  have e1 : (2 : K) * cgEE K g h g' = Matrix.trace ((mat K false g')ᵀ
      * ((mat K false h)ᵀ * mat K false g - mat K false g * (mat K false h)ᵀ)) := p1.symm
  have e2 : (2 : K) * cgEE K g g' h = Matrix.trace ((mat K false h)ᵀ
      * ((mat K false g')ᵀ * mat K false g - mat K false g * (mat K false g')ᵀ)) := p2.symm
  have hsum : (2 : K) * cgEE K g h g' + 2 * cgEE K g g' h = 0 := by
    rw [e1, e2, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle (mat K false g')ᵀ (mat K false g) (mat K false h)ᵀ,
      Matrix.trace_mul_cycle (mat K false h)ᵀ (mat K false g) (mat K false g')ᵀ]
    ring
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have : (2 : K) * (cgEE K g h g' + cgEE K g g' h) = 0 := by linear_combination hsum
  have := (mul_eq_zero.mp this).resolve_left h2
  linear_combination this

/-! ### The two blocks -/

theorem IsLEE.lead_pO {g : Gen N M} (hg : IsLEE g) : pO (leadI g).2 = pO (leadI g).1 := by
  cases g with
  | T a b => exact decide_eq_decide.mpr hg.2.symm
  | Q a b =>
    have hb : (b : ℕ) < N := hg.1
    have ha : (a : ℕ) < N := lt_of_le_of_lt (Fin.le_def.mp hg.2) hb
    show decide ((b : ℕ) < N) = decide ((a : ℕ) < N)
    rw [decide_eq_true hb, decide_eq_true ha]
  | P a b => exact hg.elim
  | Rp a => exact hg.elim
  | Rm a => exact hg.elim

theorem mat_typeE {g : Gen N M} (hg : IsLEE g) {a b : IdxO N M}
    (h : mat K false g a b ≠ 0) : pO a = tyG g ∧ pO b = tyG g := by
  rcases mat_supportE hg.nl h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, hg.lead_pO⟩
  · rw [pO_barO, pO_barO]
    exact ⟨hg.lead_pO, rfl⟩

theorem cgEE_cross (g : Gen N M) {h g' : Gen N M} (hh : IsLEE h)
    (hg' : IsLEE g') (ht : tyG h ≠ tyG g') : cgEE K g h g' = 0 := by
  have t2 : pO (leadI g').2 = tyG g' := hg'.lead_pO
  unfold cgEE
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have z1 : ∑ k, (mat K false h)ᵀ (leadI g').1 k * mat K false g k (leadI g').2 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have : mat K false h k (leadI g').1 = 0 := by
      by_contra hk
      exact ht ((mat_typeE hh hk).2.symm.trans rfl)
    rw [Matrix.transpose_apply, this, zero_mul]
  have z2 : ∑ k, mat K false g (leadI g').1 k * (mat K false h)ᵀ k (leadI g').2 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have : mat K false h (leadI g').2 k = 0 := by
      by_contra hk
      exact ht ((mat_typeE hh hk).1.symm.trans t2)
    rw [Matrix.transpose_apply, this, mul_zero]
  rw [z1, z2, sub_zero]

theorem coefE_transpose_comm (g h g' : Gen N M) :
    coefE ((mat K false h)ᵀ * mat K false g - mat K false g * (mat K false h)ᵀ) g'
      = (lcE K g')⁻¹ * cgEE K g h g' := rfl

/-! ### The identity of the generic element -/

/-- **The identity of the generic element.** For each of the two blocks,
`∑_h (lcE h)⁻¹ X_h · D_{(mat h)ᵀ} = 0`, the sum over the even lowering generators `h` of the
block. -/
theorem neatE [CharZero K] (t : Bool) (P : MvPolynomial (LEE N M) K) :
    ∑ h : LEE N M, (if tyG h.1 = t then
      (lcE K h.1)⁻¹ • (MvPolynomial.X h * DEE (mat K false h.1)ᵀ P) else 0) = 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, mul_zero, smul_zero]
    split_ifs <;> rfl
  | add p q hp hq =>
    have e : ∀ h : LEE N M, (if tyG h.1 = t then
          (lcE K h.1)⁻¹ • (MvPolynomial.X h * DEE (mat K false h.1)ᵀ (p + q)) else 0)
        = (if tyG h.1 = t then
            (lcE K h.1)⁻¹ • (MvPolynomial.X h * DEE (mat K false h.1)ᵀ p) else 0)
          + (if tyG h.1 = t then
            (lcE K h.1)⁻¹ • (MvPolynomial.X h * DEE (mat K false h.1)ᵀ q) else 0) := by
      intro h
      split_ifs
      · rw [map_add, mul_add, smul_add]
      · rw [add_zero]
    rw [Finset.sum_congr rfl fun h _ => e h, Finset.sum_add_distrib, hp, hq, add_zero]
  | mul_X p g hp =>
    have e : ∀ h : LEE N M, (if tyG h.1 = t then
          (lcE K h.1)⁻¹ • (MvPolynomial.X h * DEE (mat K false h.1)ᵀ (p * MvPolynomial.X g))
          else 0)
        = MvPolynomial.X g * (if tyG h.1 = t then
            (lcE K h.1)⁻¹ • (MvPolynomial.X h * DEE (mat K false h.1)ᵀ p) else 0)
          + p * (if tyG h.1 = t then
            (lcE K h.1)⁻¹ • (MvPolynomial.X h * DEE (mat K false h.1)ᵀ (MvPolynomial.X g))
            else 0) := by
      intro h
      split_ifs
      · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        simp only [MvPolynomial.smul_eq_C_mul]
        ring
      · rw [mul_zero, mul_zero, add_zero]
    rw [Finset.sum_congr rfl fun h _ => e h, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hp, mul_zero, zero_add]
    -- the value on a variable
    have key : ∑ h : LEE N M, (if tyG h.1 = t then
        (lcE K h.1)⁻¹ • (MvPolynomial.X h * DEE (mat K false h.1)ᵀ (MvPolynomial.X g))
        else 0) = 0 := by
      set f : LEE N M → LEE N M → MvPolynomial (LEE N M) K :=
        fun h g' => (if tyG h.1 = t ∧ tyG g'.1 = t then
            (lcE K h.1)⁻¹ * (lcE K g'.1)⁻¹ * cgEE K g.1 h.1 g'.1 else 0)
          • (MvPolynomial.X h * MvPolynomial.X g') with hf
      have hf' : ∀ h g' : LEE N M, f h g'
          = (if tyG h.1 = t ∧ tyG g'.1 = t then
              (lcE K h.1)⁻¹ * (lcE K g'.1)⁻¹ * cgEE K g.1 h.1 g'.1 else 0)
            • (MvPolynomial.X h * MvPolynomial.X g') := fun _ _ => rfl
      have e1 : ∀ h : LEE N M, (if tyG h.1 = t then
            (lcE K h.1)⁻¹ • (MvPolynomial.X h * DEE (mat K false h.1)ᵀ (MvPolynomial.X g))
            else 0)
          = ∑ g' : LEE N M, f h g' := by
        intro h
        by_cases hty : tyG h.1 = t
        · rw [ite_pos' hty, DEE_X, Finset.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun g' _ => ?_
          rw [hf' h g', coefE_transpose_comm]
          by_cases hty' : tyG g'.1 = t
          · rw [ite_pos' ⟨hty, hty'⟩, mul_smul_comm, smul_smul, mul_assoc]
          · have hz : cgEE K g.1 h.1 g'.1 = 0 :=
              cgEE_cross g.1 h.2 g'.2 (fun e' => hty' (e'.symm.trans hty))
            rw [ite_neg' (fun hh => hty' hh.2), zero_smul, hz, mul_zero, zero_smul, mul_zero,
              smul_zero]
        · rw [ite_neg' hty]
          symm
          refine Finset.sum_eq_zero fun g' _ => ?_
          rw [hf' h g', ite_neg' (fun hh => hty hh.1), zero_smul]
      have anti : ∀ h g' : LEE N M, f g' h = -f h g' := by
        intro h g'
        rw [hf' g' h, hf' h g']
        by_cases hc : tyG h.1 = t ∧ tyG g'.1 = t
        · rw [ite_pos' hc, ite_pos' ⟨hc.2, hc.1⟩, cgEE_anti g.2 g'.2 h.2,
            mul_comm (MvPolynomial.X g'), ← neg_smul]
          congr 1
          ring
        · rw [ite_neg' hc, ite_neg' (fun hh => hc ⟨hh.2, hh.1⟩), zero_smul, zero_smul, neg_zero]
      rw [Finset.sum_congr rfl fun h _ => e1 h]
      have hS : ∑ h : LEE N M, ∑ g' : LEE N M, f h g'
          = -∑ h : LEE N M, ∑ g' : LEE N M, f h g' := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun g' _ => anti h g'
      have h2 : (2 : K) • ∑ h : LEE N M, ∑ g' : LEE N M, f h g' = 0 := by
        rw [two_smul]
        nth_rewrite 1 [hS]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [key, mul_zero]

/-! ### The matrix of the symbols and the generic elements -/

/-- The matrix `∑_c P_c · mat c`, with polynomial entries. -/
noncomputable def PhiME (P : LOE N M → MvPolynomial (LEE N M) K) (i j : IdxO N M) :
    MvPolynomial (LEE N M) K :=
  ∑ c, mat K false c.1 i j • P c

/-- The generic element of a block: the entries of `∑_h (lcE h)⁻¹ X_h · (mat h)ᵀ`. -/
noncomputable def YgenE (t : Bool) (i k : IdxO N M) : MvPolynomial (LEE N M) K :=
  ∑ h : LEE N M, if tyG h.1 = t then ((lcE K h.1)⁻¹ * mat K false h.1 k i) • MvPolynomial.X h
    else 0

theorem DEE_PhiME (E : Matrix (IdxO N M) (IdxO N M) K)
    (P : LOE N M → MvPolynomial (LEE N M) K) (i j : IdxO N M) :
    DEE E (PhiME P i j) = ∑ c, mat K false c.1 i j • DEE E (P c) := by
  unfold PhiME
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Derivation.map_smul]

/-- The symbol equations in matrix form. -/
theorem symME [CharZero K] {E : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0E E)
    (P : LOE N M → MvPolynomial (LEE N M) K) (η₀ : K)
    (hsym : ∀ c, DEE E (P c) + ∑ c', aEE E c c' • P c' = η₀ • P c) (i j : IdxO N M) :
    DEE E (PhiME P i j) + ∑ k, (E i k • PhiME P k j - E k j • PhiME P i k)
      = η₀ • PhiME P i j := by
  have keyL : ∑ k, (E i k • PhiME P k j - E k j • PhiME P i k)
      = ∑ c : LOE N M, (E * mat K false c.1 - mat K false c.1 * E) i j • P c := by
    unfold PhiME
    have e1 : ∀ k : IdxO N M,
        E i k • ∑ c : LOE N M, mat K false c.1 k j • P c
          - E k j • ∑ c : LOE N M, mat K false c.1 i k • P c
        = ∑ c : LOE N M, (E i k * mat K false c.1 k j - mat K false c.1 i k * E k j) • P c := by
      intro k
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_smul, smul_smul, ← sub_smul, mul_comm (E k j)]
    rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_smul, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_sub_distrib]
  have keyR : ∑ c : LOE N M, (E * mat K false c.1 - mat K false c.1 * E) i j • P c
      = ∑ c : LOE N M, mat K false c.1 i j • ∑ c', aEE E c c' • P c' := by
    have e2 : ∀ c' : LOE N M, (E * mat K false c'.1 - mat K false c'.1 * E) i j
        = ∑ c : LOE N M, aEE E c c' * mat K false c.1 i j := by
      intro c'
      have := congrFun (congrFun (comm_LOE_expand hE c') i) j
      rw [this, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun c' _ => by rw [e2 c', Finset.sum_smul]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [smul_smul, mul_comm]
  rw [keyL, keyR, DEE_PhiME, ← Finset.sum_add_distrib]
  unfold PhiME
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← smul_add, hsym c, smul_comm]

/-- **The generic element of a block commutes with the matrix of the symbols.** -/
theorem Y_eqE [CharZero K] (t : Bool) (P : LOE N M → MvPolynomial (LEE N M) K)
    (hsym : ∀ (h : LEE N M) (c : LOE N M),
      DEE (mat K false h.1)ᵀ (P c) + ∑ c', aEE (mat K false h.1)ᵀ c c' • P c' = 0)
    (i j : IdxO N M) :
    ∑ k, (YgenE t i k * PhiME P k j - PhiME P i k * YgenE t k j) = 0 := by
  classical
  have hh : ∀ h : LEE N M,
      ∑ k, ((mat K false h.1)ᵀ i k • PhiME P k j - (mat K false h.1)ᵀ k j • PhiME P i k)
        = -DEE (mat K false h.1)ᵀ (PhiME P i j) := by
    intro h
    have := symME (isUp0E_transpose (K := K) h) P 0
      (fun c => by rw [zero_smul]; exact hsym h c) i j
    rw [zero_smul] at this
    linear_combination this
  have e1 : ∑ k, (YgenE t i k * PhiME P k j - PhiME P i k * YgenE t k j)
      = ∑ h : LEE N M, (if tyG h.1 = t then (lcE K h.1)⁻¹ • (MvPolynomial.X h
          * ∑ k, ((mat K false h.1)ᵀ i k • PhiME P k j
            - (mat K false h.1)ᵀ k j • PhiME P i k)) else 0) := by
    have e2 : ∀ k : IdxO N M,
        YgenE t i k * PhiME P k j - PhiME P i k * YgenE t k j
        = ∑ h : LEE N M, (if tyG h.1 = t then (lcE K h.1)⁻¹ • (MvPolynomial.X h
            * ((mat K false h.1)ᵀ i k • PhiME P k j
              - (mat K false h.1)ᵀ k j • PhiME P i k)) else 0) := by
      intro k
      unfold YgenE
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      split_ifs
      · rw [Matrix.transpose_apply, Matrix.transpose_apply]
        simp only [MvPolynomial.smul_eq_C_mul, map_mul]
        ring
      · rw [zero_mul, mul_zero, sub_zero]
    rw [Finset.sum_congr rfl fun k _ => e2 k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs
    · rw [Finset.mul_sum, Finset.smul_sum]
    · rw [Finset.sum_const_zero]
  rw [e1]
  have e3 : ∀ h : LEE N M, (if tyG h.1 = t then (lcE K h.1)⁻¹ • (MvPolynomial.X h
        * ∑ k, ((mat K false h.1)ᵀ i k • PhiME P k j
          - (mat K false h.1)ᵀ k j • PhiME P i k)) else 0)
      = -(if tyG h.1 = t then
          (lcE K h.1)⁻¹ • (MvPolynomial.X h * DEE (mat K false h.1)ᵀ (PhiME P i j)) else 0) := by
    intro h
    split_ifs
    · rw [hh h, mul_neg, smul_neg]
    · rw [neg_zero]
  rw [Finset.sum_congr rfl fun h _ => e3 h, Finset.sum_neg_distrib, neatE, neg_zero]

/-! ### Entries -/

theorem YgenE_lead [CharZero K] {t : Bool} (h₀ : LEE N M) (ht : tyG h₀.1 = t) :
    YgenE t (leadI h₀.1).2 (leadI h₀.1).1 = (MvPolynomial.X h₀ : MvPolynomial (LEE N M) K) := by
  classical
  unfold YgenE
  rw [Finset.sum_eq_single h₀]
  · rw [ite_pos' ht, mat_leadE h₀.2.nl h₀.2.nl, ite_pos' rfl,
      inv_mul_cancel₀ (lcE_ne_zero h₀.1), one_smul]
  · intro h _ hne
    split_ifs
    · rw [mat_leadE h₀.2.nl h.2.nl, ite_neg' (fun e => hne (Subtype.ext e)), mul_zero,
        zero_smul]
    · rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem YgenE_lt (t : Bool) {i k : IdxO N M}
    (h : (YgenE t i k : MvPolynomial (LEE N M) K) ≠ 0) : posE i < posE k := by
  by_contra hlt
  apply h
  unfold YgenE
  refine Finset.sum_eq_zero fun g _ => ?_
  have : mat K false g.1 k i = 0 := by
    by_contra hne
    exact hlt ((g.2.low (K := K)) k i hne)
  rw [this, mul_zero, zero_smul]
  split_ifs <;> rfl

theorem YgenE_type (t : Bool) {i k : IdxO N M}
    (h : (YgenE t i k : MvPolynomial (LEE N M) K) ≠ 0) : pO i = t ∧ pO k = t := by
  by_contra hty
  apply h
  unfold YgenE
  refine Finset.sum_eq_zero fun g _ => ?_
  split_ifs with hg
  · have : mat K false g.1 k i = 0 := by
      by_contra hne
      have := mat_typeE g.2 hne
      exact hty ⟨this.2.trans hg, this.1.trans hg⟩
    rw [this, mul_zero, zero_smul]
  · rfl

theorem YgenE_mirror (t : Bool) (i k : IdxO N M) :
    (YgenE t (barO k) (barO i) : MvPolynomial (LEE N M) K)
      = (-thO K k i) • YgenE t i k := by
  unfold YgenE
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs
  · rw [mirror_entry (starM_mat false g.1) k i, smul_smul]
    congr 1
    ring
  · rw [smul_zero]

theorem PhiME_lead (P : LOE N M → MvPolynomial (LEE N M) K) (c₀ : LOE N M) :
    PhiME P (leadI c₀.1).1 (leadI c₀.1).2 = P c₀ := by
  classical
  unfold PhiME
  rw [Finset.sum_eq_single c₀]
  · rw [mat_leadE c₀.2.nl c₀.2.nl, ite_pos' rfl, lcE_LO c₀.2, one_smul]
  · intro c _ hne
    rw [mat_leadE c₀.2.nl c.2.nl, ite_neg' (fun e => hne (Subtype.ext e)), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A position before a position `(0, a)` of an `ε` is a position `(0, b)` of an `ε`, `b < a`. -/
theorem lt_posE_false {k : IdxO N M} {a : Idx N M} (ha : N ≤ (a : ℕ))
    (h : posE k < posE (some (false, a))) :
    ∃ b : Idx N M, k = some (false, b) ∧ N ≤ (b : ℕ) ∧ (b : ℕ) < a := by
  have hal := a.isLt
  rw [posE_false, ordE_ge_N a ha] at h
  rcases k with _ | ⟨_ | _, b⟩
  · rw [posE_none] at h
    omega
  · rw [posE_false] at h
    by_cases hb : (b : ℕ) < N
    · rw [ordE_lt_N b hb] at h
      omega
    · rw [ordE_ge_N b (not_lt.mp hb)] at h
      exact ⟨b, rfl, not_lt.mp hb, by omega⟩
  · have := ordE_lt b
    rw [posE_true] at h
    omega

/-! ### The elimination of the columns -/

/-- In a row of the inner block (the `δ`'s and `δ̄`'s), the matrix of the symbols vanishes in the
columns `(0, b)` of the `ε`'s with `b + 1 < N + M`, i.e. in all the outer columns but the last one
`(0, N + M - 1) = ε_M`. -/
theorem col_elimE [CharZero K] (P : LOE N M → MvPolynomial (LEE N M) K)
    (hsym : ∀ (h : LEE N M) (c : LOE N M),
      DEE (mat K false h.1)ᵀ (P c) + ∑ c', aEE (mat K false h.1)ᵀ c c' • P c' = 0)
    (i : IdxO N M) (hi : pO i = true) :
    ∀ (n : ℕ) (b : Idx N M), (b : ℕ) = n → N ≤ (b : ℕ) → (b : ℕ) + 1 < N + M →
      PhiME P i (some (false, b)) = 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hbn hbN hb
    set a : Idx N M := ⟨(b : ℕ) + 1, hb⟩ with ha
    have haN : N ≤ (a : ℕ) := by rw [ha]; simp only; omega
    have hLE : IsLEE (.T a b : Gen N M) := by
      refine ⟨?_, ?_⟩
      · rw [ordE_ge_N a haN, ordE_ge_N b hbN, ha]
        simp only
        omega
      · exact ⟨fun h => absurd h (not_lt.mpr haN), fun h => absurd h (not_lt.mpr hbN)⟩
    have hty : tyG (.T a b : Gen N M) = false := by
      show decide ((a : ℕ) < N) = false
      exact decide_eq_false (not_lt.mpr haN)
    have hY := YgenE_lead (K := K) (⟨.T a b, hLE⟩ : LEE N M) hty
    have heq := Y_eqE false P hsym i (some (false, a))
    have e1 : ∀ k : IdxO N M,
        YgenE false i k * PhiME P k (some (false, a))
          - PhiME P i k * YgenE false k (some (false, a))
        = -(PhiME P i k * YgenE false k (some (false, a))) := by
      intro k
      have : (YgenE false i k : MvPolynomial (LEE N M) K) = 0 := by
        by_contra hne
        have := (YgenE_type false hne).1
        rw [hi] at this
        exact Bool.noConfusion this
      rw [this, zero_mul, zero_sub]
    rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_neg_distrib, neg_eq_zero,
      Finset.sum_eq_single (some (false, b) : IdxO N M)] at heq
    · rw [show (YgenE false (some (false, b)) (some (false, a)) : MvPolynomial (LEE N M) K)
        = MvPolynomial.X (⟨.T a b, hLE⟩ : LEE N M) from hY] at heq
      exact (mul_eq_zero.mp heq).resolve_right (MvPolynomial.X_ne_zero _)
    · intro k _ hk
      by_cases hz : (YgenE false k (some (false, a)) : MvPolynomial (LEE N M) K) = 0
      · rw [hz, mul_zero]
      · obtain ⟨b', rfl, hb'N, hb'⟩ := lt_posE_false haN (YgenE_lt false hz)
        have hne : b' ≠ b := fun e => hk (by rw [e])
        have hlt : (b' : ℕ) < b := by
          have h2 : (b' : ℕ) ≠ b := fun e => hne (Fin.ext e)
          rw [ha] at hb'
          simp only at hb'
          omega
        rw [ih (b' : ℕ) (by omega) b' rfl hb'N (by omega), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-! ### The elimination of the rows -/

/-- In the inner block, every position except the first one `(0, 0) = δ_1` has a predecessor,
and the entry of the generic element between them is not zero: `(0, q)` after `(0, q - 1)`
(`T q (q-1)`), `(1, N - 1)` after `(0, N - 1)` (the long root `Q (N-1) (N-1)`), `(1, q)` after
`(1, q + 1)` (the mirror of `T (q+1) q`). -/
theorem pred_pivotE [CharZero K] (k : IdxO N M) (hk : pO k = true) (hpos : M < posE k) :
    ∃ i : IdxO N M, posE i + 1 = posE k ∧
      (YgenE true i k : MvPolynomial (LEE N M) K) ≠ 0 := by
  rcases k with _ | ⟨_ | _, b⟩
  · exact absurd hk Bool.false_ne_true
  · -- `k = (0, b)`
    have hb : (b : ℕ) < N := of_decide_eq_true hk
    rw [posE_false, ordE_lt_N b hb] at hpos
    have hbl := b.isLt
    set b' : Idx N M := ⟨(b : ℕ) - 1, by omega⟩ with hb'
    have hb'N : (b' : ℕ) < N := by rw [hb']; simp only; omega
    have hLE : IsLEE (.T b b' : Gen N M) := by
      refine ⟨?_, ⟨fun _ => hb'N, fun _ => hb⟩⟩
      rw [ordE_lt_N b hb, ordE_lt_N b' hb'N, hb']
      simp only
      omega
    have hty : tyG (.T b b' : Gen N M) = true := by
      show decide ((b : ℕ) < N) = true
      exact decide_eq_true hb
    refine ⟨some (false, b'), ?_, ?_⟩
    · rw [posE_false, posE_false, ordE_lt_N b hb, ordE_lt_N b' hb'N, hb']
      simp only
      omega
    · have h2 := YgenE_lead (K := K) (⟨.T b b', hLE⟩ : LEE N M) hty
      have h3 : (YgenE true (some (false, b')) (some (false, b))
          : MvPolynomial (LEE N M) K)
          = MvPolynomial.X (⟨.T b b', hLE⟩ : LEE N M) := h2
      rw [h3]
      exact MvPolynomial.X_ne_zero _
  · -- `k = (1, b)`
    have hb : (b : ℕ) < N := of_decide_eq_true hk
    have hbl := b.isLt
    by_cases hlast : (b : ℕ) + 1 < N
    · set b₁ : Idx N M := ⟨(b : ℕ) + 1, by omega⟩ with hb₁
      have hb₁N : (b₁ : ℕ) < N := by rw [hb₁]; simp only; omega
      have hLE : IsLEE (.T b₁ b : Gen N M) := by
        refine ⟨?_, ⟨fun _ => hb, fun _ => hb₁N⟩⟩
        rw [ordE_lt_N b hb, ordE_lt_N b₁ hb₁N, hb₁]
        simp only
        omega
      have hty : tyG (.T b₁ b : Gen N M) = true := by
        show decide ((b₁ : ℕ) < N) = true
        exact decide_eq_true hb₁N
      refine ⟨some (true, b₁), ?_, ?_⟩
      · rw [posE_true, posE_true, ordE_lt_N b hb, ordE_lt_N b₁ hb₁N, hb₁]
        simp only
        omega
      · have h1 := YgenE_mirror (K := K) true (some (false, b) : IdxO N M) (some (false, b₁))
        have h2 := YgenE_lead (K := K) (⟨.T b₁ b, hLE⟩ : LEE N M) hty
        have h3 : (YgenE true (some (true, b₁)) (some (true, b))
            : MvPolynomial (LEE N M) K)
            = (-thO K (some (false, b₁)) (some (false, b) : IdxO N M))
              • MvPolynomial.X (⟨.T b₁ b, hLE⟩ : LEE N M) := by
          rw [← h2]
          exact h1
        rw [h3]
        exact smul_ne_zero (neg_ne_zero.mpr (thO_ne_zero _ _)) (MvPolynomial.X_ne_zero _)
    · -- `b = N - 1`: the long root `Q b b`
      have hLE : IsLEE (.Q b b : Gen N M) := ⟨hb, le_refl b⟩
      have hty : tyG (.Q b b : Gen N M) = true := by
        show decide ((b : ℕ) < N) = true
        exact decide_eq_true hb
      refine ⟨some (false, b), ?_, ?_⟩
      · rw [posE_false, posE_true, ordE_lt_N b hb]
        omega
      · have h2 := YgenE_lead (K := K) (⟨.Q b b, hLE⟩ : LEE N M) hty
        have h3 : (YgenE true (some (false, b)) (some (true, b))
            : MvPolynomial (LEE N M) K)
            = MvPolynomial.X (⟨.Q b b, hLE⟩ : LEE N M) := h2
        rw [h3]
        exact MvPolynomial.X_ne_zero _

/-- In a column of the outer block (the `ε`'s), the matrix of the symbols vanishes in all the
rows of the inner block except the first one `(0, 0) = δ_1`. -/
theorem row_elimE [CharZero K] (P : LOE N M → MvPolynomial (LEE N M) K)
    (hsym : ∀ (h : LEE N M) (c : LOE N M),
      DEE (mat K false h.1)ᵀ (P c) + ∑ c', aEE (mat K false h.1)ᵀ c c' • P c' = 0)
    (j : IdxO N M) (hj : pO j = false) :
    ∀ (n : ℕ) (k : IdxO N M), pO k = true → M < posE k →
      2 * (N + M) - posE k = n → PhiME P k j = 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk hpos hn
    obtain ⟨i, hi, hpiv⟩ := pred_pivotE (K := K) k hk hpos
    have heq := Y_eqE true P hsym i j
    have e1 : ∀ k' : IdxO N M,
        YgenE true i k' * PhiME P k' j - PhiME P i k' * YgenE true k' j
        = YgenE true i k' * PhiME P k' j := by
      intro k'
      have : (YgenE true k' j : MvPolynomial (LEE N M) K) = 0 := by
        by_contra hne
        have := (YgenE_type true hne).2
        rw [hj] at this
        exact Bool.noConfusion this
      rw [this, mul_zero, sub_zero]
    rw [Finset.sum_congr rfl fun k' _ => e1 k', Finset.sum_eq_single k] at heq
    · exact (mul_eq_zero.mp heq).resolve_left hpiv
    · intro k' _ hk'
      by_cases hz : (YgenE true i k' : MvPolynomial (LEE N M) K) = 0
      · rw [hz, zero_mul]
      · have hlt := YgenE_lt true hz
        have hty := (YgenE_type true hz).2
        have hne : posE k' ≠ posE k := fun e => hk' (posE_injective e)
        have hk'n : k' ≠ none := by
          rintro rfl
          exact Bool.false_ne_true hty
        have hkn : k ≠ none := by
          rintro rfl
          exact Bool.false_ne_true hk
        have h2 := posE_lt_two hk'n
        have h3 := posE_lt_two hkn
        rw [ih (2 * (N + M) - posE k') (by omega) k' hty (by omega) rfl, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

end OddSingularVector
