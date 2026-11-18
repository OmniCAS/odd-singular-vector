/-
The symbol equations in matrix form, and the identity of the generic element.

For a family `P` of polynomials indexed by the odd lowering generators, `PhiM P` is the matrix
`∑_c P_c · mat c` with polynomial entries. The transposes `(mat h)ᵀ` of the matrices of the even
lowering generators of `g_0` are upper triangular matrices of `g_0`; if the family `P` satisfies the
symbol equations of `Symbol.lean` for all of them, then the generic element
`Ygen = ∑_h X_h · (mat h)ᵀ` of each of the two blocks of `g_0` commutes with `PhiM P` (`Y_eq`).
The reason is the identity `∑_h X_h · D_{(mat h)ᵀ} = 0` (`neat`), which follows from the cyclicity
of the trace (`cgE_anti`).
-/
import OddSingularVector.OSP.Symbol
import OddSingularVector.OSP.Casimir

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Signs -/

theorem thO_mul_self (i j : IdxO N M) : thO K i j * thO K i j = 1 := by
  have hi := gO_mul_self (K := K) i
  have hj := gO_mul_self (K := K) j
  unfold thO
  split_ifs
  · linear_combination (gO K j * gO K j) * hi + hj
  · linear_combination (gO K j * gO K j) * hi + hj

theorem thO_bar_eq (i j : IdxO N M) : thO K (barO j) (barO i) = thO K i j := by
  linear_combination (thO K i j) * thO_mul_bar (K := K) i j
    - (thO K (barO j) (barO i)) * thO_mul_self (K := K) i j

theorem thO_symm_even {i j : IdxO N M} (h : pO i = pO j) : thO K i j = thO K j i := by
  unfold thO
  rw [h, mul_comm (gO K i)]

/-- The mirror entry of a matrix of `osp`. -/
theorem mirror_entry {Z : Matrix (IdxO N M) (IdxO N M) K} (hs : starM K Z = -Z)
    (i j : IdxO N M) : Z (barO j) (barO i) = -thO K i j * Z i j := by
  have h := starM_entry hs i j
  linear_combination (thO K i j) * h - (Z (barO j) (barO i)) * thO_mul_self (K := K) i j

/-! ### Transposes of the even lowering generators -/

theorem starM_transpose_even {X : Matrix (IdxO N M) (IdxO N M) K}
    (hX : ∀ i j, X i j ≠ 0 → pvV i j = false) : starM K Xᵀ = (starM K X)ᵀ := by
  ext i j
  rw [starM_apply, Matrix.transpose_apply, Matrix.transpose_apply, starM_apply]
  by_cases h : X (barO i) (barO j) = 0
  · rw [h, mul_zero, mul_zero]
  · have hp := hX _ _ h
    rw [pvV_eq, pO_barO, pO_barO] at hp
    have e : pO i = pO j := by
      cases hi : pO i <;> cases hj : pO j <;> simp_all
    rw [thO_symm_even e]

theorem isUp0_transpose (odd : Bool) (h : LE odd N M) : IsUp0 odd (mat K odd h.1)ᵀ where
  even := fun i j hne => by
    rw [Matrix.transpose_apply] at hne
    rw [← pvV_symm]
    exact (mat_parity odd h.1 j i hne).trans h.2.par
  star := by
    rw [starM_transpose_even (fun i j hne => (mat_parity odd h.1 i j hne).trans h.2.par),
      starM_mat, Matrix.transpose_neg]
  deg := fun i j hne => by
    rw [Matrix.transpose_apply] at hne
    have := (h.2.deg (K := K)) j i hne
    omega
  up := fun i j hne => by
    rw [Matrix.transpose_apply] at hne
    exact le_of_lt ((h.2.low (K := K)) j i hne)
  nz := by
    rintro rfl i
    exact ⟨(mat_none h.1 i).2, (mat_none h.1 i).1⟩

theorem chiE_transpose (odd : Bool) (lam : Idx N M → K) (h : LE odd N M) :
    chiE lam (mat K odd h.1)ᵀ = 0 := by
  unfold chiE
  refine Finset.sum_eq_zero fun i _ => ?_
  have : mat K odd h.1 i i = 0 := by
    by_contra hne
    exact lt_irrefl _ ((h.2.low (K := K)) i i hne)
  rw [Matrix.transpose_apply, this, zero_mul]

/-! ### The pairing with a generator -/

theorem sum_single_mul (i j : IdxO N M) (Z : Matrix (IdxO N M) (IdxO N M) K) :
    ∑ a, ∑ b, (Matrix.single i j (1 : K)) a b * Z a b = Z i j := by
  classical
  have e : ∀ a b : IdxO N M,
      (Matrix.single i j (1 : K)) a b * Z a b = if a = i ∧ b = j then Z a b else 0 := by
    intro a b
    rw [Matrix.single_apply]
    by_cases h : i = a ∧ j = b
    · rw [ite_pos' h, ite_pos' ⟨h.1.symm, h.2.symm⟩, one_mul]
    · rw [ite_neg' h, ite_neg' (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), zero_mul]
  simp only [e]
  exact sum_sum_ite_and (fun a b => Z a b) i j

theorem mat_eq_FM_of_NL (odd : Bool) {g : Gen N M} (hg : IsNL odd g) :
    mat K odd g = FM K (Matrix.single (leadI g).1 (leadI g).2 1) := by
  cases odd with
  | true => exact mat_true_eq_FM g
  | false =>
    cases g with
    | T a b => exact (FM_ff false a b).symm
    | Q a b => exact (FM_tf false a b).symm
    | Rm a => exact absurd hg (by simp [IsNL])
    | P a b => exact hg.elim
    | Rp a => exact hg.elim

/-- The pairing of the matrix of a normalised lowering generator with a matrix of `osp` is twice
the leading entry. -/
theorem pair_lead (odd : Bool) {g : Gen N M} (hg : IsNL odd g)
    {Z : Matrix (IdxO N M) (IdxO N M) K} (hs : starM K Z = -Z) :
    ∑ a, ∑ b, mat K odd g a b * Z a b = 2 * Z (leadI g).1 (leadI g).2 := by
  rw [mat_eq_FM_of_NL odd hg, FM_single]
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

theorem pair_eq_trace (A Z : Matrix (IdxO N M) (IdxO N M) K) :
    ∑ a, ∑ b, A a b * Z a b = Matrix.trace (Aᵀ * Z) := by
  unfold Matrix.trace
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.transpose_apply]

/-! ### The structure constants and their antisymmetry -/

variable (K) in
/-- The coefficient of `g'` in the lower part of `[(mat h)ᵀ, mat g]`. -/
def cgE (odd : Bool) (g h g' : Gen N M) : K :=
  ((mat K odd h)ᵀ * mat K odd g - mat K odd g * (mat K odd h)ᵀ) (leadI g').1 (leadI g').2

theorem cgE_anti [CharZero K] (odd : Bool) {g h g' : Gen N M} (hg : IsLE odd g)
    (hh : IsLE odd h) (hg' : IsLE odd g') : cgE K odd g h g' = -cgE K odd g g' h := by
  have hgp : ∀ i j, mat K odd g i j ≠ 0 → pvV i j = false :=
    fun i j hne => (mat_parity odd g i j hne).trans hg.par
  have hgz : odd = false → ∀ i : IdxO N M, mat K odd g none i = 0 ∧ mat K odd g i none = 0 := by
    rintro rfl i
    exact mat_none g i
  have s1 := (comm_props odd (isUp0_transpose (K := K) odd ⟨h, hh⟩) false 0 hgp
    (starM_mat odd g) (hg.deg (K := K)) hgz).1
  have s2 := (comm_props odd (isUp0_transpose (K := K) odd ⟨g', hg'⟩) false 0 hgp
    (starM_mat odd g) (hg.deg (K := K)) hgz).1
  have p1 := pair_lead odd hg'.nl s1
  have p2 := pair_lead odd hh.nl s2
  rw [pair_eq_trace] at p1 p2
  have e1 : (2 : K) * cgE K odd g h g' = Matrix.trace ((mat K odd g')ᵀ
      * ((mat K odd h)ᵀ * mat K odd g - mat K odd g * (mat K odd h)ᵀ)) := p1.symm
  have e2 : (2 : K) * cgE K odd g g' h = Matrix.trace ((mat K odd h)ᵀ
      * ((mat K odd g')ᵀ * mat K odd g - mat K odd g * (mat K odd g')ᵀ)) := p2.symm
  have hsum : (2 : K) * cgE K odd g h g' + 2 * cgE K odd g g' h = 0 := by
    rw [e1, e2, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle (mat K odd g')ᵀ (mat K odd g) (mat K odd h)ᵀ,
      Matrix.trace_mul_cycle (mat K odd h)ᵀ (mat K odd g) (mat K odd g')ᵀ]
    ring
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have : (2 : K) * (cgE K odd g h g' + cgE K odd g g' h) = 0 := by linear_combination hsum
  have := (mul_eq_zero.mp this).resolve_left h2
  linear_combination this

/-! ### The two blocks -/

/-- The type of a generator: `true` for the block of the `δ`'s. -/
def tyG (g : Gen N M) : Bool := pO (leadI g).1

theorem mat_type (odd : Bool) {g : Gen N M} (hg : IsLE odd g) {a b : IdxO N M}
    (h : mat K odd g a b ≠ 0) : pO a = tyG g ∧ pO b = tyG g := by
  have hne : mat K odd g (leadI g).1 (leadI g).2 ≠ 0 := by
    rw [mat_lead odd hg.nl hg.nl, ite_pos' rfl]
    exact one_ne_zero
  have hp := (mat_parity odd g _ _ hne).trans hg.par
  rw [pvV_eq] at hp
  have e : pO (leadI g).2 = pO (leadI g).1 := by
    cases hi : pO (leadI g).1 <;> cases hj : pO (leadI g).2 <;> simp_all
  rw [mat_eq_FM_of_NL odd hg.nl, FM_single, Matrix.add_apply, Matrix.smul_apply,
    Matrix.single_apply, Matrix.single_apply] at h
  by_cases h1 : (leadI g).1 = a ∧ (leadI g).2 = b
  · obtain ⟨rfl, rfl⟩ := h1
    exact ⟨rfl, e⟩
  · by_cases h2 : barO (leadI g).2 = a ∧ barO (leadI g).1 = b
    · obtain ⟨rfl, rfl⟩ := h2
      rw [pO_barO, pO_barO]
      exact ⟨e, rfl⟩
    · rw [ite_neg' h1, ite_neg' h2, smul_zero, add_zero] at h
      exact absurd rfl h

theorem cgE_cross (odd : Bool) (g : Gen N M) {h g' : Gen N M} (hh : IsLE odd h)
    (hg' : IsLE odd g') (ht : tyG h ≠ tyG g') : cgE K odd g h g' = 0 := by
  have hne : mat K odd g' (leadI g').1 (leadI g').2 ≠ 0 := by
    rw [mat_lead odd hg'.nl hg'.nl, ite_pos' rfl]
    exact one_ne_zero
  have t2 : pO (leadI g').2 = tyG g' := (mat_type odd hg' hne).2
  unfold cgE
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have z1 : ∑ k, (mat K odd h)ᵀ (leadI g').1 k * mat K odd g k (leadI g').2 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have : mat K odd h k (leadI g').1 = 0 := by
      by_contra hk
      exact ht ((mat_type odd hh hk).2.symm.trans rfl)
    rw [Matrix.transpose_apply, this, zero_mul]
  have z2 : ∑ k, mat K odd g (leadI g').1 k * (mat K odd h)ᵀ k (leadI g').2 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have : mat K odd h (leadI g').2 k = 0 := by
      by_contra hk
      exact ht ((mat_type odd hh hk).1.symm.trans t2)
    rw [Matrix.transpose_apply, this, mul_zero]
  rw [z1, z2, sub_zero]

/-! ### The identity of the generic element -/

/-- **The identity of the generic element.** For each of the two blocks,
`∑_h X_h · D_{(mat h)ᵀ} = 0`, the sum over the even lowering generators `h` of the block. -/
theorem neat [CharZero K] (odd : Bool) (t : Bool) (P : MvPolynomial (LE odd N M) K) :
    ∑ h : LE odd N M, (if tyG h.1 = t then
      MvPolynomial.X h * DE odd (mat K odd h.1)ᵀ P else 0) = 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, mul_zero]
    split_ifs <;> rfl
  | add p q hp hq =>
    have e : ∀ h : LE odd N M, (if tyG h.1 = t then
          MvPolynomial.X h * DE odd (mat K odd h.1)ᵀ (p + q) else 0)
        = (if tyG h.1 = t then MvPolynomial.X h * DE odd (mat K odd h.1)ᵀ p else 0)
          + (if tyG h.1 = t then MvPolynomial.X h * DE odd (mat K odd h.1)ᵀ q else 0) := by
      intro h
      split_ifs
      · rw [map_add, mul_add]
      · rw [add_zero]
    rw [Finset.sum_congr rfl fun h _ => e h, Finset.sum_add_distrib, hp, hq, add_zero]
  | mul_X p g hp =>
    have e : ∀ h : LE odd N M, (if tyG h.1 = t then
          MvPolynomial.X h * DE odd (mat K odd h.1)ᵀ (p * MvPolynomial.X g) else 0)
        = MvPolynomial.X g * (if tyG h.1 = t then
            MvPolynomial.X h * DE odd (mat K odd h.1)ᵀ p else 0)
          + p * (if tyG h.1 = t then
            MvPolynomial.X h * DE odd (mat K odd h.1)ᵀ (MvPolynomial.X g) else 0) := by
      intro h
      split_ifs
      · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        ring
      · rw [mul_zero, mul_zero, add_zero]
    rw [Finset.sum_congr rfl fun h _ => e h, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hp, mul_zero, zero_add]
    -- the value on a variable
    have key : ∑ h : LE odd N M, (if tyG h.1 = t then
        MvPolynomial.X h * DE odd (mat K odd h.1)ᵀ (MvPolynomial.X g) else 0) = 0 := by
      set f : LE odd N M → LE odd N M → MvPolynomial (LE odd N M) K :=
        fun h g' => (if tyG h.1 = t ∧ tyG g'.1 = t then cgE K odd g.1 h.1 g'.1 else 0)
          • (MvPolynomial.X h * MvPolynomial.X g') with hf
      have hf' : ∀ h g' : LE odd N M, f h g'
          = (if tyG h.1 = t ∧ tyG g'.1 = t then cgE K odd g.1 h.1 g'.1 else 0)
            • (MvPolynomial.X h * MvPolynomial.X g') := fun _ _ => rfl
      have e1 : ∀ h : LE odd N M, (if tyG h.1 = t then
            MvPolynomial.X h * DE odd (mat K odd h.1)ᵀ (MvPolynomial.X g) else 0)
          = ∑ g' : LE odd N M, f h g' := by
        intro h
        by_cases hty : tyG h.1 = t
        · rw [ite_pos' hty, DE_X, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g' _ => ?_
          rw [hf' h g']
          by_cases hty' : tyG g'.1 = t
          · rw [ite_pos' ⟨hty, hty'⟩, mul_smul_comm]
            rfl
          · have hz : cgE K odd g.1 h.1 g'.1 = 0 :=
              cgE_cross odd g.1 h.2 g'.2 (fun e' => hty' (e'.symm.trans hty))
            rw [ite_neg' (fun hh => hty' hh.2), zero_smul, mul_smul_comm]
            have hz' : ((mat K odd h.1)ᵀ * mat K odd g.1 - mat K odd g.1 * (mat K odd h.1)ᵀ)
                (leadI g'.1).1 (leadI g'.1).2 = 0 := hz
            rw [hz', zero_smul]
        · rw [ite_neg' hty]
          symm
          refine Finset.sum_eq_zero fun g' _ => ?_
          rw [hf' h g', ite_neg' (fun hh => hty hh.1), zero_smul]
      have anti : ∀ h g' : LE odd N M, f g' h = -f h g' := by
        intro h g'
        rw [hf' g' h, hf' h g']
        by_cases hc : tyG h.1 = t ∧ tyG g'.1 = t
        · rw [ite_pos' hc, ite_pos' ⟨hc.2, hc.1⟩, cgE_anti odd g.2 g'.2 h.2, neg_smul,
            mul_comm (MvPolynomial.X g')]
        · rw [ite_neg' hc, ite_neg' (fun hh => hc ⟨hh.2, hh.1⟩), zero_smul, zero_smul, neg_zero]
      rw [Finset.sum_congr rfl fun h _ => e1 h]
      have hS : ∑ h : LE odd N M, ∑ g' : LE odd N M, f h g'
          = -∑ h : LE odd N M, ∑ g' : LE odd N M, f h g' := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun g' _ => anti h g'
      have h2 : (2 : K) • ∑ h : LE odd N M, ∑ g' : LE odd N M, f h g' = 0 := by
        rw [two_smul]
        nth_rewrite 1 [hS]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [key, mul_zero]

/-! ### The matrix of the symbols and the generic elements -/

/-- The matrix `∑_c P_c · mat c`, with polynomial entries. -/
noncomputable def PhiM (odd : Bool) (P : LO odd N M → MvPolynomial (LE odd N M) K)
    (i j : IdxO N M) : MvPolynomial (LE odd N M) K :=
  ∑ c, mat K odd c.1 i j • P c

/-- The generic element of a block: the entries of `∑_h X_h · (mat h)ᵀ`. -/
noncomputable def Ygen (odd : Bool) (t : Bool) (i k : IdxO N M) : MvPolynomial (LE odd N M) K :=
  ∑ h : LE odd N M, if tyG h.1 = t then mat K odd h.1 k i • MvPolynomial.X h else 0

theorem DE_PhiM (odd : Bool) (E : Matrix (IdxO N M) (IdxO N M) K)
    (P : LO odd N M → MvPolynomial (LE odd N M) K) (i j : IdxO N M) :
    DE odd E (PhiM odd P i j) = ∑ c, mat K odd c.1 i j • DE odd E (P c) := by
  unfold PhiM
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Derivation.map_smul]

/-- The symbol equations in matrix form. -/
theorem symM [CharZero K] (odd : Bool) {E : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0 odd E)
    (P : LO odd N M → MvPolynomial (LE odd N M) K) (η₀ : K)
    (hsym : ∀ c, DE odd E (P c) + ∑ c', aE odd E c c' • P c' = η₀ • P c) (i j : IdxO N M) :
    DE odd E (PhiM odd P i j) + ∑ k, (E i k • PhiM odd P k j - E k j • PhiM odd P i k)
      = η₀ • PhiM odd P i j := by
  have keyL : ∑ k, (E i k • PhiM odd P k j - E k j • PhiM odd P i k)
      = ∑ c : LO odd N M, (E * mat K odd c.1 - mat K odd c.1 * E) i j • P c := by
    unfold PhiM
    have e1 : ∀ k : IdxO N M,
        E i k • ∑ c : LO odd N M, mat K odd c.1 k j • P c
          - E k j • ∑ c : LO odd N M, mat K odd c.1 i k • P c
        = ∑ c : LO odd N M, (E i k * mat K odd c.1 k j - mat K odd c.1 i k * E k j) • P c := by
      intro k
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_smul, smul_smul, ← sub_smul, mul_comm (E k j)]
    rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_smul, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_sub_distrib]
  have keyR : ∑ c : LO odd N M, (E * mat K odd c.1 - mat K odd c.1 * E) i j • P c
      = ∑ c : LO odd N M, mat K odd c.1 i j • ∑ c', aE odd E c c' • P c' := by
    have e2 : ∀ c' : LO odd N M, (E * mat K odd c'.1 - mat K odd c'.1 * E) i j
        = ∑ c : LO odd N M, aE odd E c c' * mat K odd c.1 i j := by
      intro c'
      have := congrFun (congrFun (comm_LO_expand odd hE c') i) j
      rw [this, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun c' _ => by rw [e2 c', Finset.sum_smul]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [smul_smul, mul_comm]
  rw [keyL, keyR, DE_PhiM, ← Finset.sum_add_distrib]
  unfold PhiM
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← smul_add, hsym c, smul_comm]

/-- **The generic element of a block commutes with the matrix of the symbols.** -/
theorem Y_eq [CharZero K] (odd : Bool) (t : Bool)
    (P : LO odd N M → MvPolynomial (LE odd N M) K)
    (hsym : ∀ (h : LE odd N M) (c : LO odd N M),
      DE odd (mat K odd h.1)ᵀ (P c) + ∑ c', aE odd (mat K odd h.1)ᵀ c c' • P c' = 0)
    (i j : IdxO N M) :
    ∑ k, (Ygen odd t i k * PhiM odd P k j - PhiM odd P i k * Ygen odd t k j) = 0 := by
  classical
  have hh : ∀ h : LE odd N M,
      ∑ k, ((mat K odd h.1)ᵀ i k • PhiM odd P k j - (mat K odd h.1)ᵀ k j • PhiM odd P i k)
        = -DE odd (mat K odd h.1)ᵀ (PhiM odd P i j) := by
    intro h
    have := symM odd (isUp0_transpose (K := K) odd h) P 0
      (fun c => by rw [zero_smul]; exact hsym h c) i j
    rw [zero_smul] at this
    linear_combination this
  have e1 : ∑ k, (Ygen odd t i k * PhiM odd P k j - PhiM odd P i k * Ygen odd t k j)
      = ∑ h : LE odd N M, (if tyG h.1 = t then MvPolynomial.X h
          * ∑ k, ((mat K odd h.1)ᵀ i k • PhiM odd P k j
            - (mat K odd h.1)ᵀ k j • PhiM odd P i k) else 0) := by
    have e2 : ∀ k : IdxO N M,
        Ygen odd t i k * PhiM odd P k j - PhiM odd P i k * Ygen odd t k j
        = ∑ h : LE odd N M, (if tyG h.1 = t then MvPolynomial.X h
            * ((mat K odd h.1)ᵀ i k • PhiM odd P k j
              - (mat K odd h.1)ᵀ k j • PhiM odd P i k) else 0) := by
      intro k
      unfold Ygen
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      split_ifs
      · rw [Matrix.transpose_apply, Matrix.transpose_apply]
        simp only [MvPolynomial.smul_eq_C_mul]
        ring
      · rw [zero_mul, mul_zero, sub_zero]
    rw [Finset.sum_congr rfl fun k _ => e2 k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
    · rw [Finset.sum_const_zero]
  rw [e1]
  have e3 : ∀ h : LE odd N M, (if tyG h.1 = t then MvPolynomial.X h
        * ∑ k, ((mat K odd h.1)ᵀ i k • PhiM odd P k j
          - (mat K odd h.1)ᵀ k j • PhiM odd P i k) else 0)
      = -(if tyG h.1 = t then
          MvPolynomial.X h * DE odd (mat K odd h.1)ᵀ (PhiM odd P i j) else 0) := by
    intro h
    split_ifs
    · rw [hh h, mul_neg]
    · rw [neg_zero]
  rw [Finset.sum_congr rfl fun h _ => e3 h, Finset.sum_neg_distrib, neat, neg_zero]

/-! ### Entries -/

theorem Ygen_lead (odd : Bool) {t : Bool} (h₀ : LE odd N M) (ht : tyG h₀.1 = t) :
    Ygen odd t (leadI h₀.1).2 (leadI h₀.1).1 = (MvPolynomial.X h₀ : MvPolynomial (LE odd N M) K) := by
  classical
  unfold Ygen
  rw [Finset.sum_eq_single h₀]
  · rw [ite_pos' ht, mat_lead odd h₀.2.nl h₀.2.nl, ite_pos' rfl, one_smul]
  · intro h _ hne
    split_ifs
    · rw [mat_lead odd h₀.2.nl h.2.nl, ite_neg' (fun e => hne (Subtype.ext e)), zero_smul]
    · rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem Ygen_lt (odd : Bool) (t : Bool) {i k : IdxO N M}
    (h : (Ygen odd t i k : MvPolynomial (LE odd N M) K) ≠ 0) :
    (posV i : Idx (DV N M) 0) < posV k := by
  by_contra hlt
  apply h
  unfold Ygen
  refine Finset.sum_eq_zero fun g _ => ?_
  have : mat K odd g.1 k i = 0 := by
    by_contra hne
    exact hlt ((g.2.low (K := K)) k i hne)
  rw [this, zero_smul]
  split_ifs <;> rfl

theorem Ygen_type (odd : Bool) (t : Bool) {i k : IdxO N M}
    (h : (Ygen odd t i k : MvPolynomial (LE odd N M) K) ≠ 0) : pO i = t ∧ pO k = t := by
  by_contra hty
  apply h
  unfold Ygen
  refine Finset.sum_eq_zero fun g _ => ?_
  split_ifs with hg
  · have : mat K odd g.1 k i = 0 := by
      by_contra hne
      have := mat_type odd g.2 hne
      exact hty ⟨this.2.trans hg, this.1.trans hg⟩
    rw [this, zero_smul]
  · rfl

theorem Ygen_mirror (odd : Bool) (t : Bool) (i k : IdxO N M) :
    (Ygen odd t (barO k) (barO i) : MvPolynomial (LE odd N M) K)
      = (-thO K k i) • Ygen odd t i k := by
  unfold Ygen
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs
  · rw [mirror_entry (starM_mat odd g.1) k i, smul_smul]
  · rw [smul_zero]

theorem PhiM_lead (odd : Bool) (P : LO odd N M → MvPolynomial (LE odd N M) K)
    (c₀ : LO odd N M) : PhiM odd P (leadI c₀.1).1 (leadI c₀.1).2 = P c₀ := by
  classical
  unfold PhiM
  rw [Finset.sum_eq_single c₀]
  · rw [mat_lead odd c₀.2.nl c₀.2.nl, ite_pos' rfl, one_smul]
  · intro c _ hne
    rw [mat_lead odd c₀.2.nl c.2.nl, ite_neg' (fun e => hne (Subtype.ext e)), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem PhiM_mirror (odd : Bool) (P : LO odd N M → MvPolynomial (LE odd N M) K)
    (i j : IdxO N M) : PhiM odd P (barO j) (barO i) = (-thO K i j) • PhiM odd P i j := by
  unfold PhiM
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mirror_entry (starM_mat odd c.1) i j, smul_smul]

theorem thO_ne_zero (i j : IdxO N M) : thO K i j ≠ 0 := by
  intro h
  have := thO_mul_self (K := K) i j
  rw [h, mul_zero] at this
  exact zero_ne_one this

/-- A position before a position `(0, a)` is a position `(0, b)` with `b < a`. -/
theorem lt_posV_false {k : IdxO N M} {a : Idx N M}
    (h : (posV k : Idx (DV N M) 0) < posV (some (false, a))) :
    ∃ b : Idx N M, k = some (false, b) ∧ b < a := by
  have ha := a.isLt
  rw [Fin.lt_def, posV_false] at h
  rcases k with _ | ⟨_ | _, b⟩
  · rw [posV_none] at h
    omega
  · rw [posV_false] at h
    exact ⟨b, rfl, Fin.lt_def.mpr h⟩
  · have hb := b.isLt
    rw [posV_true] at h
    omega

/-! ### The elimination of the columns -/

/-- In a row of the block of the `ε`'s, the matrix of the symbols vanishes in the columns
`(0, b)` with `b + 1 < N`. -/
theorem col_elim [CharZero K] (odd : Bool) (P : LO odd N M → MvPolynomial (LE odd N M) K)
    (hsym : ∀ (h : LE odd N M) (c : LO odd N M),
      DE odd (mat K odd h.1)ᵀ (P c) + ∑ c', aE odd (mat K odd h.1)ᵀ c c' • P c' = 0)
    (i : IdxO N M) (hi : pO i = false) :
    ∀ (n : ℕ) (b : Idx N M), (b : ℕ) = n → (b : ℕ) + 1 < N →
      PhiM odd P i (some (false, b)) = 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hbn hb
    have hbl := b.isLt
    set a : Idx N M := ⟨(b : ℕ) + 1, by omega⟩ with ha
    have hba : b < a := Fin.lt_def.mpr (by rw [ha]; simp)
    have hLE : IsLE odd (.T a b : Gen N M) := ⟨hba, fun _ => hb⟩
    have hty : tyG (.T a b : Gen N M) = true := by
      show decide ((a : ℕ) < N) = true
      exact decide_eq_true hb
    have hY := Ygen_lead (K := K) odd (⟨.T a b, hLE⟩ : LE odd N M) hty
    have heq := Y_eq odd true P hsym i (some (false, a))
    have e1 : ∀ k : IdxO N M,
        Ygen odd true i k * PhiM odd P k (some (false, a))
          - PhiM odd P i k * Ygen odd true k (some (false, a))
        = -(PhiM odd P i k * Ygen odd true k (some (false, a))) := by
      intro k
      have : (Ygen odd true i k : MvPolynomial (LE odd N M) K) = 0 := by
        by_contra hne
        have := (Ygen_type odd true hne).1
        rw [hi] at this
        exact Bool.noConfusion this
      rw [this, zero_mul, zero_sub]
    rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_neg_distrib, neg_eq_zero,
      Finset.sum_eq_single (some (false, b) : IdxO N M)] at heq
    · rw [show (Ygen odd true (some (false, b)) (some (false, a)) : MvPolynomial (LE odd N M) K)
        = MvPolynomial.X (⟨.T a b, hLE⟩ : LE odd N M) from hY] at heq
      exact (mul_eq_zero.mp heq).resolve_right (MvPolynomial.X_ne_zero _)
    · intro k _ hk
      by_cases hz : (Ygen odd true k (some (false, a)) : MvPolynomial (LE odd N M) K) = 0
      · rw [hz, mul_zero]
      · obtain ⟨b', rfl, hb'⟩ := lt_posV_false (Ygen_lt odd true hz)
        have hne : b' ≠ b := fun e => hk (by rw [e])
        have hlt : (b' : ℕ) < b := by
          have h1 := Fin.lt_def.mp hb'
          have h2 : (b' : ℕ) ≠ b := fun e => hne (Fin.ext e)
          rw [ha] at h1
          simp only at h1
          omega
        rw [ih (b' : ℕ) (by omega) b' rfl (by omega), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-! ### The elimination of the rows, for `osp(2M+1|2N)` -/

/-- In the block of the `ε`'s of `osp(2M+1|2N)`, every position except the first one has a
predecessor, and the entry of the generic element between them is not zero. -/
theorem pred_pivotB (k : IdxO N M) (hk : pO k = false)
    (hpos : N < ((posV k : Idx (DV N M) 0) : ℕ)) :
    ∃ i : IdxO N M, ((posV i : Idx (DV N M) 0) : ℕ) + 1 = (posV k : Idx (DV N M) 0) ∧
      (Ygen true false i k : MvPolynomial (LE true N M) K) ≠ 0 := by
  rcases k with _ | ⟨_ | _, b⟩
  · -- `k = none`
    rw [posV_none] at hpos
    set a : Idx N M := ⟨N + M - 1, by omega⟩ with ha
    have haN : N ≤ (a : ℕ) := by rw [ha]; simp only; omega
    have hLE : IsLE true (.Rm a : Gen N M) := ⟨rfl, haN⟩
    have hty : tyG (.Rm a : Gen N M) = false := by
      show decide ((a : ℕ) < N) = false
      exact decide_eq_false (not_lt.mpr haN)
    refine ⟨some (false, a), ?_, ?_⟩
    · rw [posV_false, posV_none, ha]
      simp only
      omega
    · have h1 := Ygen_mirror (K := K) true false (none : IdxO N M) (some (true, a))
      have h2 := Ygen_lead (K := K) true (⟨.Rm a, hLE⟩ : LE true N M) hty
      have h3 : (Ygen true false (some (false, a)) (none : IdxO N M)
          : MvPolynomial (LE true N M) K)
          = (-thO K (some (true, a)) (none : IdxO N M))
            • MvPolynomial.X (⟨.Rm a, hLE⟩ : LE true N M) := by
        rw [← h2]
        exact h1
      rw [h3]
      exact smul_ne_zero (neg_ne_zero.mpr (thO_ne_zero _ _)) (MvPolynomial.X_ne_zero _)
  · -- `k = (0, b)`
    have hb : N ≤ (b : ℕ) := by
      by_contra h
      have : pO (some (false, b) : IdxO N M) = true := decide_eq_true (not_le.mp h)
      rw [hk] at this
      exact Bool.noConfusion this
    rw [posV_false] at hpos
    have hbl := b.isLt
    set b' : Idx N M := ⟨(b : ℕ) - 1, by omega⟩ with hb'
    have hlt : b' < b := Fin.lt_def.mpr (by rw [hb']; simp only; omega)
    have hLE : IsLE true (.T b b' : Gen N M) :=
      ⟨hlt, fun h => by rw [hb'] at h; simp only at h; omega⟩
    have hty : tyG (.T b b' : Gen N M) = false := by
      show decide ((b : ℕ) < N) = false
      exact decide_eq_false (not_lt.mpr hb)
    refine ⟨some (false, b'), ?_, ?_⟩
    · rw [posV_false, posV_false, hb']
      simp only
      omega
    · have h2 := Ygen_lead (K := K) true (⟨.T b b', hLE⟩ : LE true N M) hty
      have h3 : (Ygen true false (some (false, b')) (some (false, b))
          : MvPolynomial (LE true N M) K)
          = MvPolynomial.X (⟨.T b b', hLE⟩ : LE true N M) := h2
      rw [h3]
      exact MvPolynomial.X_ne_zero _
  · -- `k = (1, b)`
    have hb : N ≤ (b : ℕ) := by
      by_contra h
      have : pO (some (true, b) : IdxO N M) = true := decide_eq_true (not_le.mp h)
      rw [hk] at this
      exact Bool.noConfusion this
    have hbl := b.isLt
    by_cases hlast : (b : ℕ) + 1 < N + M
    · set b₁ : Idx N M := ⟨(b : ℕ) + 1, hlast⟩ with hb₁
      have hlt : b < b₁ := Fin.lt_def.mpr (by rw [hb₁]; simp)
      have hLE : IsLE true (.T b₁ b : Gen N M) :=
        ⟨hlt, fun h => absurd h (not_lt.mpr hb)⟩
      have hty : tyG (.T b₁ b : Gen N M) = false := by
        show decide ((b₁ : ℕ) < N) = false
        refine decide_eq_false ?_
        rw [hb₁]
        simp only
        omega
      refine ⟨some (true, b₁), ?_, ?_⟩
      · rw [posV_true, posV_true, hb₁]
        simp only
        omega
      · have h1 := Ygen_mirror (K := K) true false (some (false, b) : IdxO N M) (some (false, b₁))
        have h2 := Ygen_lead (K := K) true (⟨.T b₁ b, hLE⟩ : LE true N M) hty
        have h3 : (Ygen true false (some (true, b₁)) (some (true, b))
            : MvPolynomial (LE true N M) K)
            = (-thO K (some (false, b₁)) (some (false, b) : IdxO N M))
              • MvPolynomial.X (⟨.T b₁ b, hLE⟩ : LE true N M) := by
          rw [← h2]
          exact h1
        rw [h3]
        exact smul_ne_zero (neg_ne_zero.mpr (thO_ne_zero _ _)) (MvPolynomial.X_ne_zero _)
    · have hLE : IsLE true (.Rm b : Gen N M) := ⟨rfl, hb⟩
      have hty : tyG (.Rm b : Gen N M) = false := by
        show decide ((b : ℕ) < N) = false
        exact decide_eq_false (not_lt.mpr hb)
      refine ⟨none, ?_, ?_⟩
      · rw [posV_none, posV_true]
        omega
      · have h2 := Ygen_lead (K := K) true (⟨.Rm b, hLE⟩ : LE true N M) hty
        have h3 : (Ygen true false (none : IdxO N M) (some (true, b))
            : MvPolynomial (LE true N M) K)
            = MvPolynomial.X (⟨.Rm b, hLE⟩ : LE true N M) := h2
        rw [h3]
        exact MvPolynomial.X_ne_zero _

/-- For `osp(2M+1|2N)`: in a column of the block of the `δ`'s, the matrix of the symbols vanishes
in all the rows of the block of the `ε`'s except the first one. -/
theorem row_elimB [CharZero K] (P : LO true N M → MvPolynomial (LE true N M) K)
    (hsym : ∀ (h : LE true N M) (c : LO true N M),
      DE true (mat K true h.1)ᵀ (P c) + ∑ c', aE true (mat K true h.1)ᵀ c c' • P c' = 0)
    (j : IdxO N M) (hj : pO j = true) :
    ∀ (n : ℕ) (k : IdxO N M), pO k = false → N < ((posV k : Idx (DV N M) 0) : ℕ) →
      2 * (N + M) - ((posV k : Idx (DV N M) 0) : ℕ) = n → PhiM true P k j = 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk hpos hn
    obtain ⟨i, hi, hpiv⟩ := pred_pivotB (K := K) k hk hpos
    have heq := Y_eq true false P hsym i j
    have e1 : ∀ k' : IdxO N M,
        Ygen true false i k' * PhiM true P k' j - PhiM true P i k' * Ygen true false k' j
        = Ygen true false i k' * PhiM true P k' j := by
      intro k'
      have : (Ygen true false k' j : MvPolynomial (LE true N M) K) = 0 := by
        by_contra hne
        have := (Ygen_type true false hne).2
        rw [hj] at this
        exact Bool.noConfusion this
      rw [this, mul_zero, sub_zero]
    rw [Finset.sum_congr rfl fun k' _ => e1 k', Finset.sum_eq_single k] at heq
    · exact (mul_eq_zero.mp heq).resolve_left hpiv
    · intro k' _ hk'
      by_cases hz : (Ygen true false i k' : MvPolynomial (LE true N M) K) = 0
      · rw [hz, zero_mul]
      · have hlt := Fin.lt_def.mp (Ygen_lt true false hz)
        have hty := (Ygen_type true false hz).2
        have hne : ((posV k' : Idx (DV N M) 0) : ℕ) ≠ (posV k : Idx (DV N M) 0) :=
          fun e => hk' (posV_injective (Fin.ext e))
        have h2 := posV_le_two k'
        have h3 := posV_le_two k
        rw [ih (2 * (N + M) - ((posV k' : Idx (DV N M) 0) : ℕ)) (by omega) k' hty (by omega) rfl,
          mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-! ### Only the highest odd generator carries a symbol, for `osp(2M+1|2N)` -/

section TypeB

variable [CharZero K] (P : LO true N M → MvPolynomial (LE true N M) K)
  (hsym : ∀ (h : LE true N M) (c : LO true N M),
    DE true (mat K true h.1)ᵀ (P c) + ∑ c', aE true (mat K true h.1)ᵀ c c' • P c' = 0)

include hsym

theorem P_zero_T (x a : Idx N M) (hc : IsLO true (.T x a : Gen N M))
    (h : (a : ℕ) + 1 < N ∨ N < (x : ℕ)) : P ⟨.T x a, hc⟩ = 0 := by
  have e := PhiM_lead true P (⟨.T x a, hc⟩ : LO true N M)
  have e' : PhiM true P (some (false, x)) (some (false, a)) = P ⟨.T x a, hc⟩ := e
  rw [← e']
  rcases h with h | h
  · exact col_elim true P hsym (some (false, x)) (decide_eq_false (not_lt.mpr hc.2)) _ a rfl h
  · exact row_elimB P hsym (some (false, a)) (decide_eq_true hc.1) _ (some (false, x))
      (decide_eq_false (not_lt.mpr hc.2)) (by rw [posV_false]; exact h) rfl

theorem P_zero_Q (a x : Idx N M) (hc : IsLO true (.Q a x : Gen N M)) : P ⟨.Q a x, hc⟩ = 0 := by
  have e := PhiM_lead true P (⟨.Q a x, hc⟩ : LO true N M)
  have e' : PhiM true P (some (true, a)) (some (false, x)) = P ⟨.Q a x, hc⟩ := e
  rw [← e']
  have hm := PhiM_mirror true P (some (true, a) : IdxO N M) (some (false, x))
  have hx := x.isLt
  have hz : PhiM true P (some (true, x)) (some (false, a)) = 0 :=
    row_elimB P hsym (some (false, a)) (decide_eq_true hc.1) _ (some (true, x))
      (decide_eq_false (not_lt.mpr hc.2)) (by rw [posV_true]; omega) rfl
  have hm' : PhiM true P (some (true, x)) (some (false, a))
      = (-thO K (some (true, a) : IdxO N M) (some (false, x)))
        • PhiM true P (some (true, a)) (some (false, x)) := hm
  rw [hz] at hm'
  exact (smul_eq_zero.mp hm'.symm).resolve_left (neg_ne_zero.mpr (thO_ne_zero _ _))

theorem P_zero_Rm (hM : 0 < M) (a : Idx N M) (hc : IsLO true (.Rm a : Gen N M)) :
    P ⟨.Rm a, hc⟩ = 0 := by
  have e := PhiM_lead true P (⟨.Rm a, hc⟩ : LO true N M)
  have e' : PhiM true P (some (true, a)) none = P ⟨.Rm a, hc⟩ := e
  rw [← e']
  have hm := PhiM_mirror true P (some (true, a) : IdxO N M) none
  have hz : PhiM true P none (some (false, a)) = 0 :=
    row_elimB P hsym (some (false, a)) (decide_eq_true hc.2) _ none rfl
      (by rw [posV_none]; omega) rfl
  have hm' : PhiM true P none (some (false, a))
      = (-thO K (some (true, a) : IdxO N M) none) • PhiM true P (some (true, a)) none := hm
  rw [hz] at hm'
  exact (smul_eq_zero.mp hm'.symm).resolve_left (neg_ne_zero.mpr (thO_ne_zero _ _))

end TypeB

end OddSingularVector
