/-
The diagonal generators on the symbols, and the opposite generators.

* `isUp0_Tdiag`, `chiE_Tdiag`, `DE_Tdiag_X`, `aE_Tdiag`: the matrix of `T a a` is an upper
  triangular matrix of `g_0`; its derivation multiplies a variable by the weight of its generator.
* `coeff_DE_Tdiag`: the derivation of `T a a` multiplies a monomial by its weight `wtE`.
* `support_of_pderiv_zero`: a polynomial with a vanishing partial derivative does not involve the
  variable.
* `aE_self`, `aE_transpose_self`.
* `dagG`, `transpose_mat`: the transpose of the matrix of an even lowering generator of `g_0` is,
  up to a sign, the matrix of a positive generator.
-/
import OddSingularVector.OSP.Invariant

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The diagonal generators -/

theorem isUp0_Tdiag (odd : Bool) (a : Idx N M) : IsUp0 odd (mat K odd (.T a a)) where
  even := fun i j h => by
    rw [mat_parity odd (.T a a) i j h]
    show (decide ((a : ℕ) < N) != decide ((a : ℕ) < N)) = false
    simp
  star := starM_mat odd _
  deg := by
    have := degM_mat (K := K) odd (.T a a)
    rwa [gdeg_Tdiag] at this
  up := fun i j h => by
    rw [mat_Tdiag, Matrix.diagonal_apply] at h
    by_cases e : i = j
    · rw [e]
    · rw [ite_neg' e] at h
      exact absurd rfl h
  nz := by
    rintro rfl i
    exact mat_none _ i

theorem LamV_none (lam : Idx N M → K) : LamV lam (posV (none : IdxO N M)) = 0 := by
  unfold LamV
  split_ifs with h
  · exfalso
    rw [posV_none] at h
    exact lt_irrefl _ h
  · rfl

theorem chiE_Tdiag (odd : Bool) (lam : Idx N M → K) (a : Idx N M) :
    chiE lam (mat K odd (.T a a)) = lam a := by
  classical
  unfold chiE
  rw [mat_Tdiag, Finset.sum_eq_single (some (false, a) : IdxO N M)]
  · rw [Matrix.diagonal_apply_eq, LamV_false]
    show (if a = a then (1 : K) else 0) * lam a = lam a
    rw [ite_pos' rfl, one_mul]
  · intro i _ hi
    rw [Matrix.diagonal_apply_eq]
    rcases i with _ | ⟨_ | _, b⟩
    · rw [LamV_none, mul_zero]
    · have hb : b ≠ a := fun e => hi (by rw [e])
      show (if b = a then (1 : K) else 0) * _ = 0
      rw [ite_neg' hb, zero_mul]
    · rw [LamV_true, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem DE_Tdiag_X (odd : Bool) (a : Idx N M) (g : LE odd N M) :
    DE odd (mat K odd (.T a a)) (MvPolynomial.X g) = wtG K g.1 a • MvPolynomial.X g := by
  classical
  rw [DE_X]
  have e : ∀ g' : LE odd N M,
      (mat K odd (.T a a) * mat K odd g.1 - mat K odd g.1 * mat K odd (.T a a))
        (leadI g'.1).1 (leadI g'.1).2 = if g' = g then wtG K g.1 a else 0 := by
    intro g'
    rw [mat_Tdiag_comm, Matrix.smul_apply, mat_lead odd g'.2.nl g.2.nl, smul_eq_mul]
    by_cases h : g' = g
    · rw [ite_pos' h, ite_pos' (congrArg Subtype.val h).symm, mul_one]
    · rw [ite_neg' h, ite_neg' (fun h' => h (Subtype.ext h'.symm)), mul_zero]
  simp only [e]
  rw [Finset.sum_eq_single g]
  · rw [ite_pos' rfl]
  · intro g' _ hne
    rw [ite_neg' hne, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem aE_Tdiag (odd : Bool) (a : Idx N M) (c c' : LO odd N M) :
    aE odd (mat K odd (.T a a)) c c' = if c' = c then wtG K c'.1 a else 0 := by
  unfold aE
  rw [mat_Tdiag_comm, Matrix.smul_apply, mat_lead odd c.2.nl c'.2.nl, smul_eq_mul]
  by_cases h : c' = c
  · rw [ite_pos' h, ite_pos' (congrArg Subtype.val h), mul_one]
  · rw [ite_neg' h, ite_neg' (fun h' => h (Subtype.ext h')), mul_zero]

/-! ### The weight of a monomial -/

variable (K) in
/-- The weight of a monomial: the eigenvalue of the derivation of `T a a`. -/
noncomputable def wtE (odd : Bool) (e : LE odd N M →₀ ℕ) (a : Idx N M) : K :=
  ∑ g : LE odd N M, (e g : K) * wtG K g.1 a

theorem DE_Tdiag_list (odd : Bool) (a : Idx N M) : ∀ L : List (LE odd N M),
    DE odd (mat K odd (.T a a)) (L.map MvPolynomial.X).prod
      = (L.map (fun g => wtG K g.1 a)).sum • (L.map MvPolynomial.X).prod
  | [] => by
    rw [List.map_nil, List.prod_nil, Derivation.map_one_eq_zero, List.map_nil, List.sum_nil,
      zero_smul]
  | g :: L => by
    rw [List.map_cons, List.prod_cons, Derivation.leibniz, DE_Tdiag_list odd a L, DE_Tdiag_X,
      List.map_cons, List.sum_cons, smul_eq_mul, smul_eq_mul]
    simp only [MvPolynomial.smul_eq_C_mul, map_add]
    ring

theorem list_sum_toMultiset {σ : Type*} [Fintype σ] (e : σ →₀ ℕ) (f : σ → K) :
    ((Finsupp.toMultiset e).toList.map f).sum = ∑ g, (e g : K) * f g := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map,
    Finsupp.sum_toMultiset,
    Finsupp.sum_mapDomain_index (h := fun (a : K) (n : ℕ) => n • a) (fun _ => zero_nsmul _)
      (fun _ _ _ => add_nsmul _ _ _),
    Finsupp.sum_fintype e (fun g n => n • f g) (fun _ => zero_nsmul _)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [nsmul_eq_mul]

theorem DE_Tdiag_monomial (odd : Bool) (a : Idx N M) (e : LE odd N M →₀ ℕ) (r : K) :
    DE odd (mat K odd (.T a a)) (MvPolynomial.monomial e r)
      = wtE K odd e a • MvPolynomial.monomial e r := by
  have h := DE_Tdiag_list (K := K) odd a (Finsupp.toMultiset e).toList
  rw [toList_prod_X, list_sum_toMultiset] at h
  rw [mono_smul, Derivation.map_smul, h, smul_comm]
  rfl

theorem coeff_DE_Tdiag (odd : Bool) (a : Idx N M) (P : MvPolynomial (LE odd N M) K)
    (e : LE odd N M →₀ ℕ) :
    (DE odd (mat K odd (.T a a)) P).coeff e = wtE K odd e a * P.coeff e := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [DE_Tdiag_monomial, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    by_cases h : s = e
    · rw [h]
    · rw [ite_neg' h, mul_zero, mul_zero]
  | add p q hp hq =>
    have e1 : (DE odd (mat K odd (.T a a)) p + DE odd (mat K odd (.T a a)) q).coeff e
        = (DE odd (mat K odd (.T a a)) p).coeff e + (DE odd (mat K odd (.T a a)) q).coeff e :=
      rfl
    have e2 : (p + q).coeff e = p.coeff e + q.coeff e := rfl
    rw [map_add, e1, e2, hp, hq, mul_add]

/-- If the derivation of `T a a` multiplies `P` by `ν`, every monomial of `P` has weight `ν`. -/
theorem wtE_of_eigen (odd : Bool) (a : Idx N M) {P : MvPolynomial (LE odd N M) K} {ν : K}
    (h : DE odd (mat K odd (.T a a)) P = ν • P) {e : LE odd N M →₀ ℕ} (he : e ∈ P.support) :
    wtE K odd e a = ν := by
  have h1 := coeff_DE_Tdiag odd a P e
  rw [h, MvPolynomial.coeff_smul, smul_eq_mul] at h1
  exact (mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp he) h1).symm

/-! ### Polynomials that do not involve a variable -/

theorem support_of_pderiv_zero [CharZero K] {σ : Type*} (P : MvPolynomial σ K) (g : σ)
    (h : MvPolynomial.pderiv g P = 0) {e : σ →₀ ℕ} (he : e ∈ P.support) : e g = 0 := by
  classical
  by_contra hne
  have hle : Finsupp.single g 1 ≤ e := by
    intro x
    by_cases hx : x = g
    · subst hx
      rw [Finsupp.single_eq_same]
      exact Nat.one_le_iff_ne_zero.mpr hne
    · rw [Finsupp.single_eq_of_ne hx]
      exact Nat.zero_le _
  have h1 := MvPolynomial.coeff_pderiv (i := g) P (e - Finsupp.single g 1)
  rw [h, tsub_add_cancel_of_le hle] at h1
  have h0 : (0 : MvPolynomial σ K).coeff (e - Finsupp.single g 1) = 0 := rfl
  rw [h0] at h1
  rcases mul_eq_zero.mp h1.symm with h3 | h3
  · exact (MvPolynomial.mem_support_iff.mp he) h3
  · exact (Nat.cast_add_one_ne_zero _) h3

/-! ### The coefficient of an odd generator on itself -/

theorem mat_support (odd : Bool) {g : Gen N M} (hg : IsNL odd g) {a b : IdxO N M}
    (h : mat K odd g a b ≠ 0) :
    (a = (leadI g).1 ∧ b = (leadI g).2) ∨ (a = barO (leadI g).2 ∧ b = barO (leadI g).1) := by
  rw [mat_eq_FM_of_NL odd hg, FM_single, Matrix.add_apply, Matrix.smul_apply,
    Matrix.single_apply, Matrix.single_apply] at h
  by_cases h1 : (leadI g).1 = a ∧ (leadI g).2 = b
  · exact Or.inl ⟨h1.1.symm, h1.2.symm⟩
  · by_cases h2 : barO (leadI g).2 = a ∧ barO (leadI g).1 = b
    · exact Or.inr ⟨h2.1.symm, h2.2.symm⟩
    · rw [ite_neg' h1, ite_neg' h2, smul_zero, add_zero] at h
      exact absurd rfl h

theorem aE_self (odd : Bool) (E : Matrix (IdxO N M) (IdxO N M) K) (c : LO odd N M) :
    aE odd E c c = E (leadI c.1).1 (leadI c.1).1 - E (leadI c.1).2 (leadI c.1).2 := by
  classical
  have hne : mat K odd c.1 (leadI c.1).1 (leadI c.1).2 = 1 := by
    rw [mat_lead odd c.2.nl c.2.nl, ite_pos' rfl]
  have hp : pO (leadI c.1).1 ≠ pO (leadI c.1).2 := by
    have h1 := (mat_parity odd c.1 (leadI c.1).1 (leadI c.1).2
      (by rw [hne]; exact one_ne_zero)).trans c.2.par
    rw [pvV_eq] at h1
    intro e
    rw [e] at h1
    simp at h1
  unfold aE
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single (leadI c.1).1, Finset.sum_eq_single (leadI c.1).2, hne, mul_one, one_mul]
  · intro k _ hk
    by_cases h0 : mat K odd c.1 (leadI c.1).1 k = 0
    · rw [h0, zero_mul]
    · rcases mat_support odd c.2.nl h0 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd h2 hk
      · exfalso
        apply hp
        rw [h1, pO_barO]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    by_cases h0 : mat K odd c.1 k (leadI c.1).2 = 0
    · rw [h0, mul_zero]
    · rcases mat_support odd c.2.nl h0 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 hk
      · exfalso
        apply hp
        rw [h2, pO_barO]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem aE_transpose_self (odd : Bool) (h : LE odd N M) (c : LO odd N M) :
    aE odd (mat K odd h.1)ᵀ c c = 0 := by
  have hd : ∀ i : IdxO N M, mat K odd h.1 i i = 0 := by
    intro i
    by_contra hne
    exact lt_irrefl _ ((h.2.low (K := K)) i i hne)
  rw [aE_self, Matrix.transpose_apply, Matrix.transpose_apply, hd, hd, sub_zero]

/-! ### The opposite generators -/

/-- The generator of the opposite root. -/
def dagG : Gen N M → Gen N M
  | .T a b => .T b a
  | .Q a b => .P b a
  | .Rm a => .Rp a
  | .P a b => .Q b a
  | .Rp a => .Rm a

theorem transpose_single' (i j : IdxO N M) (c : K) :
    (Matrix.single i j c)ᵀ = Matrix.single j i c := by
  ext a b
  rw [Matrix.transpose_apply, Matrix.single_apply, Matrix.single_apply]
  by_cases h : i = b ∧ j = a
  · rw [ite_pos' h, ite_pos' ⟨h.2, h.1⟩]
  · rw [ite_neg' h, ite_neg' (fun h' => h ⟨h'.2, h'.1⟩)]

/-- The transpose of the matrix of an even lowering generator of `g_0` is, up to a sign, the
matrix of the opposite generator, which is positive. -/
theorem transpose_mat (odd : Bool) {h : Gen N M} (hh : IsLE odd h) :
    ∃ ε : K, (mat K odd h)ᵀ = ε • mat K odd (dagG h) ∧ IsPos (dagG h) := by
  cases h with
  | T a b =>
    refine ⟨1, ?_, hh.1⟩
    have h1 : (b : ℕ) < a := Fin.lt_def.mp hh.1
    have e1 : sigT K a b = -1 := by
      unfold sigT
      rw [ite_neg' (by
        rintro ⟨ha, hb⟩
        omega)]
    have e2 : sigT K b a = -1 := by
      unfold sigT
      rw [ite_neg' (by
        rintro ⟨hb, ha⟩
        exact absurd (hh.2 hb) (not_lt.mpr ha))]
    show (Matrix.single (some (false, a)) (some (false, b)) 1
        + sigT K a b • Matrix.single (some (true, b)) (some (true, a)) 1)ᵀ
      = (1 : K) • (Matrix.single (some (false, b)) (some (false, a)) 1
        + sigT K b a • Matrix.single (some (true, a)) (some (true, b)) 1)
    rw [Matrix.transpose_add, Matrix.transpose_smul, transpose_single', transpose_single', e1, e2,
      one_smul]
  | Q a b =>
    refine ⟨1, ?_, trivial⟩
    have h1 : (a : ℕ) < b := Fin.lt_def.mp hh.2
    have hN : N ≤ (a : ℕ) := hh.1
    have e1 : tauQ K a b = -1 := by
      unfold tauQ
      rw [ite_neg' (by
        rintro ⟨ha, _⟩
        exact absurd ha (not_lt.mpr hh.1))]
    have e2 : tauP K b a = -1 := by
      unfold tauP
      rw [ite_pos' ⟨by omega, hh.1⟩]
    show (Matrix.single (some (true, a)) (some (false, b)) 1
        + tauQ K a b • Matrix.single (some (true, b)) (some (false, a)) 1)ᵀ
      = (1 : K) • (Matrix.single (some (false, b)) (some (true, a)) 1
        + tauP K b a • Matrix.single (some (false, a)) (some (true, b)) 1)
    rw [Matrix.transpose_add, Matrix.transpose_smul, transpose_single', transpose_single', e1, e2,
      one_smul]
  | Rm a =>
    refine ⟨-1, ?_, trivial⟩
    have ho : odd = true := hh.1
    subst ho
    have e1 : rhoP K a = -1 := by
      unfold rhoP
      rw [ite_neg' (not_lt.mpr hh.2)]
    show (Matrix.single (some (true, a)) none 1 - Matrix.single none (some (false, a)) 1)ᵀ
      = (-1 : K) • (Matrix.single (some (false, a)) none 1
        + rhoP K a • Matrix.single none (some (true, a)) 1)
    rw [Matrix.transpose_sub, transpose_single', transpose_single', e1]
    module
  | P a b => exact hh.elim
  | Rp a => exact hh.elim

end OddSingularVector
