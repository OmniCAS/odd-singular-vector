/-
The diagonal generators on the symbols, and the opposite generators, for the Borel subalgebra (II)
of `osp(2M|2N)`.

This is `OSP/Weights.lean` (and the part of `OSP/Invariant.lean` on the transposes) with the
order `posV` replaced by `posE` and the even lowering generators by those of (II), whose leading
coefficients `lcE` may be `2` (`Q a a`, `a` a `δ`).

* `isUp0E_Tdiag`, `chiEE_Tdiag`, `DEE_Tdiag_X`, `aEE_Tdiag`: the matrix of `T a a` is an upper
  triangular matrix of `g_0`; its derivation multiplies a variable by the weight of its generator.
* `coeff_DEE_Tdiag`, `wtEE_of_eigen`: the derivation of `T a a` multiplies a monomial by its weight
  `wtEE`.
* `aEE_self`, `aEE_transpose_self`.
* `transpose_matE`: the transpose of the matrix of an even lowering generator of `g_0` is the
  matrix of the opposite generator `dagG h` (`T a b ↦ T b a`, `Q a b ↦ P b a`), which is positive
  for (II); `isUp0E_transpose`, `chiEE_transpose`.
-/
import OddSingularVector.OSPE.Symbol
import OddSingularVector.OSP.Weights

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The diagonal generators -/

theorem isUp0E_Tdiag (a : Idx N M) : IsUp0E (mat K false (.T a a)) where
  even := fun i j h => by
    rw [mat_parity false (.T a a) i j h]
    show (decide ((a : ℕ) < N) != decide ((a : ℕ) < N)) = false
    simp
  star := starM_mat false _
  deg := by
    have := degME_mat (K := K) (.T a a : Gen N M)
    rwa [gdegE_Tdiag] at this
  up := fun i j h => by
    rw [mat_Tdiag, Matrix.diagonal_apply] at h
    by_cases e : i = j
    · rw [e]
    · rw [ite_neg' e] at h
      exact absurd rfl h
  nz := fun i => mat_none _ i

theorem LamE_none (lam : Idx N M → K) : LamE lam (posVE (none : IdxO N M)) = 0 := by
  unfold LamE
  rw [posVE_val, atE_posE]

theorem chiEE_Tdiag (lam : Idx N M → K) (a : Idx N M) :
    chiEE lam (mat K false (.T a a)) = lam a := by
  classical
  unfold chiEE
  rw [mat_Tdiag, Finset.sum_eq_single (some (false, a) : IdxO N M)]
  · rw [Matrix.diagonal_apply_eq, LamE_false]
    show (if a = a then (1 : K) else 0) * lam a = lam a
    rw [ite_pos' rfl, one_mul]
  · intro i _ hi
    rw [Matrix.diagonal_apply_eq]
    rcases i with _ | ⟨_ | _, b⟩
    · rw [LamE_none, mul_zero]
    · have hb : b ≠ a := fun e => hi (by rw [e])
      show (if b = a then (1 : K) else 0) * _ = 0
      rw [ite_neg' hb, zero_mul]
    · rw [LamE_true, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem DEE_Tdiag_X [CharZero K] (a : Idx N M) (g : LEE N M) :
    DEE (mat K false (.T a a)) (MvPolynomial.X g) = wtG K g.1 a • MvPolynomial.X g := by
  classical
  rw [DEE_X]
  have e : ∀ g' : LEE N M,
      coefE (mat K false (.T a a) * mat K false g.1 - mat K false g.1 * mat K false (.T a a)) g'.1
        = if g' = g then wtG K g.1 a else 0 := by
    intro g'
    unfold coefE
    rw [mat_Tdiag_comm, Matrix.smul_apply, mat_leadE g'.2.nl g.2.nl, smul_eq_mul]
    by_cases h : g' = g
    · rw [ite_pos' h, ite_pos' (congrArg Subtype.val h).symm, h, mul_comm, mul_assoc,
        mul_inv_cancel₀ (lcE_ne_zero g.1), mul_one]
    · rw [ite_neg' h, ite_neg' (fun h' => h (Subtype.ext h'.symm)), mul_zero, mul_zero]
  simp only [e]
  rw [Finset.sum_eq_single g]
  · rw [ite_pos' rfl]
  · intro g' _ hne
    rw [ite_neg' hne, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem aEE_Tdiag (a : Idx N M) (c c' : LOE N M) :
    aEE (mat K false (.T a a)) c c' = if c' = c then wtG K c'.1 a else 0 := by
  unfold aEE
  rw [mat_Tdiag_comm, Matrix.smul_apply, mat_leadE c.2.nl c'.2.nl, smul_eq_mul]
  by_cases h : c' = c
  · rw [ite_pos' h, ite_pos' (congrArg Subtype.val h), lcE_LO c.2, mul_one]
  · rw [ite_neg' h, ite_neg' (fun h' => h (Subtype.ext h')), mul_zero]

/-! ### The weight of a monomial -/

variable (K) in
/-- The weight of a monomial: the eigenvalue of the derivation of `T a a`. -/
noncomputable def wtEE (e : LEE N M →₀ ℕ) (a : Idx N M) : K :=
  ∑ g : LEE N M, (e g : K) * wtG K g.1 a

theorem DEE_Tdiag_list [CharZero K] (a : Idx N M) : ∀ L : List (LEE N M),
    DEE (mat K false (.T a a)) (L.map MvPolynomial.X).prod
      = (L.map (fun g => wtG K g.1 a)).sum • (L.map MvPolynomial.X).prod
  | [] => by
    rw [List.map_nil, List.prod_nil, Derivation.map_one_eq_zero, List.map_nil, List.sum_nil,
      zero_smul]
  | g :: L => by
    rw [List.map_cons, List.prod_cons, Derivation.leibniz, DEE_Tdiag_list a L, DEE_Tdiag_X,
      List.map_cons, List.sum_cons, smul_eq_mul, smul_eq_mul]
    simp only [MvPolynomial.smul_eq_C_mul, map_add]
    ring

theorem DEE_Tdiag_monomial [CharZero K] (a : Idx N M) (e : LEE N M →₀ ℕ) (r : K) :
    DEE (mat K false (.T a a)) (MvPolynomial.monomial e r)
      = wtEE K e a • MvPolynomial.monomial e r := by
  have h := DEE_Tdiag_list (K := K) a (Finsupp.toMultiset e).toList
  rw [toList_prod_X, list_sum_toMultiset] at h
  rw [mono_smul, Derivation.map_smul, h, smul_comm]
  rfl

theorem coeff_DEE_Tdiag [CharZero K] (a : Idx N M) (P : MvPolynomial (LEE N M) K)
    (e : LEE N M →₀ ℕ) :
    (DEE (mat K false (.T a a)) P).coeff e = wtEE K e a * P.coeff e := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [DEE_Tdiag_monomial, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    by_cases h : s = e
    · rw [h]
    · rw [ite_neg' h, mul_zero, mul_zero]
  | add p q hp hq =>
    have e1 : (DEE (mat K false (.T a a)) p + DEE (mat K false (.T a a)) q).coeff e
        = (DEE (mat K false (.T a a)) p).coeff e + (DEE (mat K false (.T a a)) q).coeff e :=
      rfl
    have e2 : (p + q).coeff e = p.coeff e + q.coeff e := rfl
    rw [map_add, e1, e2, hp, hq, mul_add]

/-- If the derivation of `T a a` multiplies `P` by `ν`, every monomial of `P` has weight `ν`. -/
theorem wtEE_of_eigen [CharZero K] (a : Idx N M) {P : MvPolynomial (LEE N M) K} {ν : K}
    (h : DEE (mat K false (.T a a)) P = ν • P) {e : LEE N M →₀ ℕ} (he : e ∈ P.support) :
    wtEE K e a = ν := by
  have h1 := coeff_DEE_Tdiag a P e
  rw [h, MvPolynomial.coeff_smul, smul_eq_mul] at h1
  exact (mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp he) h1).symm

/-! ### The coefficient of an odd generator on itself -/

theorem mat_eq_FM_of_NLE {g : Gen N M} (hg : IsNLE g) :
    mat K false g = FM K (Matrix.single (leadI g).1 (leadI g).2 1) := by
  cases g with
  | T a b => exact (FM_ff false a b).symm
  | Q a b => exact (FM_tf false a b).symm
  | P a b => exact hg.elim
  | Rp a => exact hg.elim
  | Rm a => exact hg.elim

theorem mat_supportE {g : Gen N M} (hg : IsNLE g) {a b : IdxO N M}
    (h : mat K false g a b ≠ 0) :
    (a = (leadI g).1 ∧ b = (leadI g).2) ∨ (a = barO (leadI g).2 ∧ b = barO (leadI g).1) := by
  rw [mat_eq_FM_of_NLE hg, FM_single, Matrix.add_apply, Matrix.smul_apply,
    Matrix.single_apply, Matrix.single_apply] at h
  by_cases h1 : (leadI g).1 = a ∧ (leadI g).2 = b
  · exact Or.inl ⟨h1.1.symm, h1.2.symm⟩
  · by_cases h2 : barO (leadI g).2 = a ∧ barO (leadI g).1 = b
    · exact Or.inr ⟨h2.1.symm, h2.2.symm⟩
    · rw [ite_neg' h1, ite_neg' h2, smul_zero, add_zero] at h
      exact absurd rfl h

theorem aEE_self (E : Matrix (IdxO N M) (IdxO N M) K) (c : LOE N M) :
    aEE E c c = E (leadI c.1).1 (leadI c.1).1 - E (leadI c.1).2 (leadI c.1).2 := by
  classical
  have hne : mat K false c.1 (leadI c.1).1 (leadI c.1).2 = 1 := by
    rw [mat_leadE c.2.nl c.2.nl, ite_pos' rfl, lcE_LO c.2]
  have hp : pO (leadI c.1).1 ≠ pO (leadI c.1).2 := by
    have h1 := (mat_parity false c.1 (leadI c.1).1 (leadI c.1).2
      (by rw [hne]; exact one_ne_zero)).trans c.2.par
    rw [pvV_eq] at h1
    intro e
    rw [e] at h1
    simp at h1
  unfold aEE
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single (leadI c.1).1, Finset.sum_eq_single (leadI c.1).2, hne, mul_one, one_mul]
  · intro k _ hk
    by_cases h0 : mat K false c.1 (leadI c.1).1 k = 0
    · rw [h0, zero_mul]
    · rcases mat_supportE c.2.nl h0 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd h2 hk
      · exfalso
        apply hp
        rw [h1, pO_barO]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    by_cases h0 : mat K false c.1 k (leadI c.1).2 = 0
    · rw [h0, mul_zero]
    · rcases mat_supportE c.2.nl h0 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 hk
      · exfalso
        apply hp
        rw [h2, pO_barO]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem aEE_transpose_self (h : LEE N M) (c : LOE N M) :
    aEE (mat K false h.1)ᵀ c c = 0 := by
  have hd : ∀ i : IdxO N M, mat K false h.1 i i = 0 := by
    intro i
    by_contra hne
    exact lt_irrefl _ ((h.2.low (K := K)) i i hne)
  rw [aEE_self, Matrix.transpose_apply, Matrix.transpose_apply, hd, hd, sub_zero]

/-! ### The opposite generators -/

/-- **The transpose of the matrix of an even lowering generator of `g_0` is the matrix of the
opposite generator**, which is a positive generator of (II). -/
theorem transpose_matE {h : Gen N M} (hh : IsLEE h) :
    (mat K false h)ᵀ = mat K false (dagG h) ∧ IsPosE (dagG h) := by
  cases h with
  | T a b =>
    refine ⟨?_, hh.1⟩
    have e1 : sigT K a b = -1 := by
      unfold sigT
      rw [ite_neg' (by
        rintro ⟨ha, hb⟩
        exact absurd (hh.2.mp ha) (not_lt.mpr hb))]
    have e2 : sigT K b a = -1 := by
      unfold sigT
      rw [ite_neg' (by
        rintro ⟨hb, ha⟩
        exact absurd (hh.2.mpr hb) (not_lt.mpr ha))]
    show (Matrix.single (some (false, a)) (some (false, b)) 1
        + sigT K a b • Matrix.single (some (true, b)) (some (true, a)) 1)ᵀ
      = Matrix.single (some (false, b)) (some (false, a)) 1
        + sigT K b a • Matrix.single (some (true, a)) (some (true, b)) 1
    rw [Matrix.transpose_add, Matrix.transpose_smul, transpose_single', transpose_single', e1, e2]
  | Q a b =>
    refine ⟨?_, trivial⟩
    have hb : (b : ℕ) < N := hh.1
    have ha : (a : ℕ) < N := lt_of_le_of_lt (Fin.le_def.mp hh.2) hb
    have e1 : tauQ K a b = 1 := by
      unfold tauQ
      rw [ite_pos' ⟨ha, hb⟩]
    have e2 : tauP K b a = 1 := by
      unfold tauP
      rw [ite_neg' (by
        rintro ⟨hb', _⟩
        exact absurd hb (not_lt.mpr hb'))]
    show (Matrix.single (some (true, a)) (some (false, b)) 1
        + tauQ K a b • Matrix.single (some (true, b)) (some (false, a)) 1)ᵀ
      = Matrix.single (some (false, b)) (some (true, a)) 1
        + tauP K b a • Matrix.single (some (false, a)) (some (true, b)) 1
    rw [Matrix.transpose_add, Matrix.transpose_smul, transpose_single', transpose_single', e1, e2]
  | P a b => exact hh.elim
  | Rp a => exact hh.elim
  | Rm a => exact hh.elim

theorem isUp0E_transpose (h : LEE N M) : IsUp0E (mat K false h.1)ᵀ where
  even := fun i j hne => by
    rw [Matrix.transpose_apply] at hne
    rw [← pvV_symm]
    exact (mat_parity false h.1 j i hne).trans h.2.par
  star := by
    rw [starM_transpose_even (fun i j hne => (mat_parity false h.1 i j hne).trans h.2.par),
      starM_mat, Matrix.transpose_neg]
  deg := fun i j hne => by
    rw [Matrix.transpose_apply] at hne
    have := (h.2.deg (K := K)) j i hne
    omega
  up := fun i j hne => by
    rw [Matrix.transpose_apply] at hne
    exact le_of_lt ((h.2.low (K := K)) j i hne)
  nz := fun i => ⟨(mat_none h.1 i).2, (mat_none h.1 i).1⟩

theorem chiEE_transpose (lam : Idx N M → K) (h : LEE N M) :
    chiEE lam (mat K false h.1)ᵀ = 0 := by
  unfold chiEE
  refine Finset.sum_eq_zero fun i _ => ?_
  have : mat K false h.1 i i = 0 := by
    by_contra hne
    exact lt_irrefl _ ((h.2.low (K := K)) i i hne)
  rw [Matrix.transpose_apply, this, zero_mul]

end OddSingularVector
