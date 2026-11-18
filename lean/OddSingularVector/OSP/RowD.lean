/-
The elimination of the rows for `osp(2M|2N)`.

For `so(2M)` the generic element `𝒴` of `n⁺` has no entry between the two middle positions, and
the equations `𝒴 a = 0` alone do not force the two middle entries of a column `a` of the matrix
of the symbols to vanish. The missing equation comes from one more element that commutes with
the generic element: `e_1 ∧ ζ`, with `ζ` in the kernel of `𝒴`. In terms of derivations: a
combination `∑_x z_x D_{E(ε_1 + ε_x)} + w D_{E(ε_1 - ε_L)}` (`DzD`) vanishes identically as soon
as `z`, `w` satisfy a triangular system (`DzD_X`, `DzD_of_X`), and this system has a solution
with a non-zero last entry (`tri_solve`). Applied to the first row of the matrix of the symbols
it gives the second equation between the two middle entries (`EqC`, `mid_elimD`). The other rows
are eliminated with the pivots, as for `osp(2M+1|2N)` (`row_elimD`).
-/
import OddSingularVector.OSP.Gradient

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Small facts -/

theorem gradM_X (odd : Bool) (g : LE odd N M) (i k : IdxO N M) :
    gradM odd (MvPolynomial.X g : MvPolynomial (LE odd N M) K) i k
      = MvPolynomial.C (mat K odd g.1 i k) := by
  classical
  unfold gradM
  rw [Finset.sum_eq_single g]
  · rw [MvPolynomial.pderiv_X_self, MvPolynomial.smul_eq_C_mul, mul_one]
  · intro g' _ hne
    rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hne), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem gO_of_pO_false {i : IdxO N M} (h : pO i = false) : gO K i = 1 := by
  rcases i with _ | ⟨_ | _, a⟩
  · rfl
  · rfl
  · have ha : ¬ (a : ℕ) < N := by
      intro hlt
      have : pO (some (true, a) : IdxO N M) = true := decide_eq_true hlt
      rw [h] at this
      exact Bool.noConfusion this
    show (if (a : ℕ) < N then (-1 : K) else 1) = 1
    rw [ite_neg' ha]

theorem thO_of_pO_false {i j : IdxO N M} (hi : pO i = false) (hj : pO j = false) :
    thO K i j = 1 := by
  unfold thO
  rw [gO_of_pO_false hi, gO_of_pO_false hj, hi]
  simp

/-- The matrix of an even lowering generator of `g_0` vanishes at the positions `(\bar j, j)`
of the block of the `ε`'s. -/
theorem mat_anti_zero [CharZero K] (odd : Bool) (g : LE odd N M) (j : IdxO N M)
    (hj : pO j = false) : mat K odd g.1 (barO j) j = 0 := by
  have h := mirror_entry (starM_mat (K := K) odd g.1) (barO j) j
  rw [barO_barO] at h
  rw [thO_of_pO_false (by rw [pO_barO]; exact hj) hj] at h
  have h2 : (2 : K) * mat K odd g.1 (barO j) j = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The symbol equations for one generator, in matrix form. -/
theorem DE_PhiM_eq [CharZero K] (odd : Bool) (P : LO odd N M → MvPolynomial (LE odd N M) K)
    (hsym : ∀ (h : LE odd N M) (c : LO odd N M),
      DE odd (mat K odd h.1)ᵀ (P c) + ∑ c', aE odd (mat K odd h.1)ᵀ c c' • P c' = 0)
    (h : LE odd N M) (i j : IdxO N M) :
    DE odd (mat K odd h.1)ᵀ (PhiM odd P i j)
      = -∑ k, (mat K odd h.1 k i • PhiM odd P k j - mat K odd h.1 j k • PhiM odd P i k) := by
  have := symM odd (isUp0_transpose (K := K) odd h) P 0
    (fun c => by rw [zero_smul]; exact hsym h c) i j
  rw [zero_smul] at this
  have e : ∑ k, ((mat K odd h.1)ᵀ i k • PhiM odd P k j - (mat K odd h.1)ᵀ k j • PhiM odd P i k)
      = ∑ k, (mat K odd h.1 k i • PhiM odd P k j - mat K odd h.1 j k • PhiM odd P i k) :=
    Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply, Matrix.transpose_apply]
  rw [e] at this
  linear_combination this

/-! ### The three special indices -/

/-- The first `ε`. -/
def nD (hM : 2 ≤ M) : Idx N M := ⟨N, by omega⟩

/-- The last `ε`. -/
def lD (hM : 2 ≤ M) : Idx N M := ⟨N + M - 1, by omega⟩

/-- The last `ε` but one. -/
def l1D (hM : 2 ≤ M) : Idx N M := ⟨N + M - 2, by omega⟩

theorem nD_val (hM : 2 ≤ M) : ((nD hM : Idx N M) : ℕ) = N := rfl

theorem lD_val (hM : 2 ≤ M) : ((lD hM : Idx N M) : ℕ) = N + M - 1 := rfl

theorem l1D_val (hM : 2 ≤ M) : ((l1D hM : Idx N M) : ℕ) = N + M - 2 := rfl

theorem isLE_QD (hM : 2 ≤ M) {x : Idx N M} (hx : N < (x : ℕ)) :
    IsLE false (.Q (nD hM) x : Gen N M) :=
  ⟨le_refl N, Fin.lt_def.mpr hx⟩

theorem isLE_TD (hM : 2 ≤ M) : IsLE false (.T (lD hM) (nD hM) : Gen N M) :=
  ⟨Fin.lt_def.mpr (by rw [nD_val, lD_val]; omega), fun h => absurd h (lt_irrefl N)⟩

theorem pO_u {b : Idx N M} (hb : N ≤ (b : ℕ)) : pO (some (false, b) : IdxO N M) = false :=
  decide_eq_false (not_lt.mpr hb)

theorem pO_d {b : Idx N M} (hb : N ≤ (b : ℕ)) : pO (some (true, b) : IdxO N M) = false :=
  decide_eq_false (not_lt.mpr hb)

/-- Nothing is after the last position of the block. -/
theorem gradY_last_zero (hM : 2 ≤ M) (k : IdxO N M) :
    gradY K false (some (true, nD hM)) k = 0 := by
  by_contra h
  obtain ⟨hlt, -, hd, -⟩ := gradY_ne_zero false h
  have hlt' := Fin.lt_def.mp hlt
  rw [posV_true, nD_val] at hlt'
  rcases k with _ | ⟨_ | _, b⟩
  · rw [posV_none] at hlt'
    omega
  · have hb := b.isLt
    rw [posV_false] at hlt'
    omega
  · have hb := b.isLt
    rw [posV_true] at hlt'
    have hbN : (b : ℕ) < N := by omega
    rw [dO_t, dO_t, nD_val, ite_neg' (lt_irrefl N), ite_pos' hbN] at hd
    omega

/-- Nothing is before the first position of the block. -/
theorem gradY_first_zero (hM : 2 ≤ M) (k : IdxO N M) :
    gradY K false k (some (false, nD hM)) = 0 := by
  by_contra h
  obtain ⟨hlt, -, hd, -⟩ := gradY_ne_zero false h
  have hlt' := Fin.lt_def.mp hlt
  rw [posV_false, nD_val] at hlt'
  rcases k with _ | ⟨_ | _, b⟩
  · rw [posV_none] at hlt'
    omega
  · rw [posV_false] at hlt'
    rw [dO_f, dO_f, nD_val, ite_neg' (lt_irrefl N), ite_pos' hlt'] at hd
    omega
  · have hb := b.isLt
    rw [posV_true] at hlt'
    omega

/-! ### The combination of derivations -/

/-- The combination `∑_x z_x D_{E(ε_1 + ε_x)} + w D_{E(ε_1 - ε_L)}`. -/
noncomputable def DzD (hM : 2 ≤ M) (z : Idx N M → MvPolynomial (LE false N M) K)
    (w : MvPolynomial (LE false N M) K) (Q : MvPolynomial (LE false N M) K) :
    MvPolynomial (LE false N M) K :=
  ∑ x : Idx N M, z x * DE false (mat K false (.Q (nD hM) x))ᵀ Q
    + w * DE false (mat K false (.T (lD hM) (nD hM)))ᵀ Q

/-- If the combination vanishes on the variables, it vanishes. -/
theorem DzD_of_X (hM : 2 ≤ M) (z : Idx N M → MvPolynomial (LE false N M) K)
    (w : MvPolynomial (LE false N M) K)
    (hX : ∀ g : LE false N M, DzD hM z w (MvPolynomial.X g) = 0)
    (Q : MvPolynomial (LE false N M) K) : DzD hM z w Q = 0 := by
  have e2 : ∀ x : Idx N M, z x * DE false (mat K false (.Q (nD hM) x))ᵀ Q
      = ∑ g : LE false N M, MvPolynomial.pderiv g Q
          * (z x * DE false (mat K false (.Q (nD hM) x))ᵀ (MvPolynomial.X g)) := by
    intro x
    rw [grad_DE_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  have e3 : w * DE false (mat K false (.T (lD hM) (nD hM)))ᵀ Q
      = ∑ g : LE false N M, MvPolynomial.pderiv g Q
          * (w * DE false (mat K false (.T (lD hM) (nD hM)))ᵀ (MvPolynomial.X g)) := by
    rw [grad_DE_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  unfold DzD
  rw [Finset.sum_congr rfl fun x _ => e2 x, e3, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [← Finset.mul_sum, ← mul_add]
  have := hX g
  unfold DzD at this
  rw [this, mul_zero]

theorem DE_QD_X [CharZero K] (hM : 2 ≤ M) {x : Idx N M} (hx : N < (x : ℕ))
    (g : LE false N M) :
    DE false (mat K false (.Q (nD hM) x))ᵀ (MvPolynomial.X g)
      = ∑ k, MvPolynomial.C (mat K false g.1 (some (true, nD hM)) k)
          * gradY K false k (some (false, x)) := by
  have h : DE false (mat K false (.Q (nD hM) x))ᵀ (MvPolynomial.X g)
      = -gradE false (MvPolynomial.X g) (some (true, nD hM)) (some (false, x)) :=
    DE_transpose_eq_neg_gradE (K := K) false (MvPolynomial.X g)
      (⟨.Q (nD hM) x, isLE_QD hM hx⟩ : LE false N M)
  rw [h]
  unfold gradE
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gradY_last_zero, zero_mul, zero_sub, neg_neg, gradM_X]

theorem DE_TD_X [CharZero K] (hM : 2 ≤ M) (g : LE false N M) :
    DE false (mat K false (.T (lD hM) (nD hM)))ᵀ (MvPolynomial.X g)
      = -∑ k, gradY K false (some (false, lD hM)) k
          * MvPolynomial.C (mat K false g.1 k (some (false, nD hM))) := by
  have h : DE false (mat K false (.T (lD hM) (nD hM)))ᵀ (MvPolynomial.X g)
      = -gradE false (MvPolynomial.X g) (some (false, lD hM)) (some (false, nD hM)) :=
    DE_transpose_eq_neg_gradE (K := K) false (MvPolynomial.X g)
      (⟨.T (lD hM) (nD hM), isLE_TD hM⟩ : LE false N M)
  rw [h]
  unfold gradE
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
  rw [gradY_first_zero, mul_zero, sub_zero, gradM_X]

/-- The last row of the matrix of a generator, in terms of its first column. -/
theorem mat_last_row (hM : 2 ≤ M) (g : LE false N M) (k : IdxO N M) :
    mat K false g.1 (some (true, nD hM)) k
      = -mat K false g.1 (barO k) (some (false, nD hM)) := by
  have h := mirror_entry (starM_mat (K := K) false g.1) (barO k) (some (false, nD hM))
  rw [barO_barO] at h
  have hb : barO (some (false, nD hM) : IdxO N M) = some (true, nD hM) := rfl
  rw [hb] at h
  by_cases hz : mat K false g.1 (barO k) (some (false, nD hM)) = 0
  · rw [h, hz, mul_zero, neg_zero]
  · have ht := mat_type false g.2 hz
    have h0 : pO (some (false, nD hM) : IdxO N M) = false := pO_u (le_refl N)
    have h1 : pO (barO k) = false := ht.1.trans (ht.2.symm.trans h0)
    rw [h, thO_of_pO_false h1 h0, neg_mul, one_mul]

/-- **The combination vanishes on the variables** when `z`, `w` satisfy the triangular system. -/
theorem DzD_X [CharZero K] (hM : 2 ≤ M) (z : Idx N M → MvPolynomial (LE false N M) K)
    (w : MvPolynomial (LE false N M) K) (hz : ∀ x : Idx N M, (x : ℕ) ≤ N → z x = 0)
    (hR : ∀ y : Idx N M, N < (y : ℕ) → (y : ℕ) < N + M - 1 →
      ∑ x, z x * gradY K false (some (false, y)) (some (false, x))
        + w * gradY K false (some (false, lD hM)) (some (true, y)) = 0)
    (g : LE false N M) : DzD hM z w (MvPolynomial.X g) = 0 := by
  classical
  have e1 : ∀ x : Idx N M,
      z x * DE false (mat K false (.Q (nD hM) x))ᵀ (MvPolynomial.X g)
        = ∑ k, -(MvPolynomial.C (mat K false g.1 k (some (false, nD hM)))
            * (z x * gradY K false (barO k) (some (false, x)))) := by
    intro x
    by_cases hx : N < (x : ℕ)
    · rw [DE_QD_X hM hx, Finset.mul_sum]
      have hre : ∑ k : IdxO N M, -(MvPolynomial.C (mat K false g.1 k (some (false, nD hM)))
            * (z x * gradY K false (barO k) (some (false, x))))
          = ∑ k : IdxO N M, -(MvPolynomial.C (mat K false g.1 (barO k) (some (false, nD hM)))
            * (z x * gradY K false (barO (barO k)) (some (false, x)))) :=
        (Equiv.sum_comp (Function.Involutive.toPerm barO
          (barO_barO : Function.Involutive (barO (N := N) (M := M))))
          (fun k : IdxO N M => -(MvPolynomial.C (mat K false g.1 k (some (false, nD hM)))
            * (z x * gradY K false (barO k) (some (false, x)))))).symm
      rw [hre]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [barO_barO, mat_last_row hM g k, map_neg]
      ring
    · rw [hz x (not_lt.mp hx), zero_mul]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [zero_mul, mul_zero, neg_zero]
  have e2 : w * DE false (mat K false (.T (lD hM) (nD hM)))ᵀ (MvPolynomial.X g)
      = ∑ k, -(MvPolynomial.C (mat K false g.1 k (some (false, nD hM)))
          * (w * gradY K false (some (false, lD hM)) k)) := by
    rw [DE_TD_X hM g, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  unfold DzD
  rw [Finset.sum_congr rfl fun x _ => e1 x, e2, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← neg_add, ← mul_add]
  by_cases hm : mat K false g.1 k (some (false, nD hM)) = 0
  · rw [hm, map_zero, zero_mul, neg_zero]
  -- the bracket vanishes
  obtain ⟨hlt, hpk, hdk, hnn⟩ := grad_mat_ne_zero false g hm
  have hlt' := Fin.lt_def.mp hlt
  rw [posV_false, nD_val] at hlt'
  have key : ∑ x, z x * gradY K false (barO k) (some (false, x))
      + w * gradY K false (some (false, lD hM)) k = 0 := by
    rcases k with _ | ⟨_ | _, y⟩
    · exact absurd rfl (hnn rfl).1
    · -- `k = (0, y)` with `N < y`
      rw [posV_false] at hlt'
      have hy := y.isLt
      have z1 : ∀ x : Idx N M,
          gradY K false (barO (some (false, y) : IdxO N M)) (some (false, x)) = 0 := by
        intro x
        by_contra hne
        have h1 := Fin.lt_def.mp (gradY_ne_zero false hne).1
        have hx := x.isLt
        have hb : barO (some (false, y) : IdxO N M) = some (true, y) := rfl
        rw [hb, posV_true, posV_false] at h1
        omega
      have z2 : gradY K false (some (false, lD hM)) (some (false, y) : IdxO N M) = 0 := by
        by_contra hne
        have h1 := Fin.lt_def.mp (gradY_ne_zero false hne).1
        rw [posV_false, posV_false, lD_val] at h1
        omega
      rw [z2, mul_zero, add_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [z1 x, mul_zero]
    · -- `k = (1, y)`
      have hy := y.isLt
      have hyN : N ≤ (y : ℕ) := by
        by_contra hcon
        have : pO (some (true, y) : IdxO N M) = true := decide_eq_true (not_le.mp hcon)
        rw [hpk] at this
        have h0 : pO (some (false, nD hM) : IdxO N M) = false := pO_u (le_refl N)
        rw [h0] at this
        exact Bool.noConfusion this
      have hb : barO (some (true, y) : IdxO N M) = some (false, y) := rfl
      rw [hb]
      have hyne : (y : ℕ) ≠ N := by
        intro e
        apply hm
        have hyn : y = nD hM := Fin.ext e
        rw [hyn]
        exact mat_anti_zero false g (some (false, nD hM)) (pO_u (le_refl N))
      by_cases hlast : (y : ℕ) < N + M - 1
      · exact hR y (by omega) hlast
      · have hyl : y = lD hM := Fin.ext (by rw [lD_val]; omega)
        have z1 : ∀ x : Idx N M,
            gradY K false (some (false, y) : IdxO N M) (some (false, x)) = 0 := by
          intro x
          by_contra hne
          have h1 := Fin.lt_def.mp (gradY_ne_zero false hne).1
          have hx := x.isLt
          rw [posV_false, posV_false] at h1
          omega
        have z2 : gradY K false (some (false, lD hM)) (some (true, y) : IdxO N M) = 0 := by
          unfold gradY
          refine Finset.sum_eq_zero fun g' _ => ?_
          rw [hyl]
          have := mat_anti_zero (K := K) false g' (some (false, lD hM))
            (pO_u (by rw [lD_val]; omega))
          have hb' : barO (some (false, lD hM) : IdxO N M) = some (true, lD hM) := rfl
          rw [hb'] at this
          rw [this, zero_smul]
        rw [z2, mul_zero, add_zero]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [z1 x, mul_zero]
  rw [key, mul_zero, neg_zero]

/-! ### The triangular system -/

variable (K) in
/-- The entry of the generic element at the simple root `ε_{L-1} - ε_L`. -/
noncomputable def sD (hM : 2 ≤ M) : MvPolynomial (LE false N M) K :=
  gradY K false (some (false, l1D hM)) (some (false, lD hM))

variable (K) in
/-- The entry of the generic element at the simple root `ε_{L-1} + ε_L`. -/
noncomputable def tD (hM : 2 ≤ M) : MvPolynomial (LE false N M) K :=
  gradY K false (some (false, lD hM)) (some (true, l1D hM))

theorem sum_ite_mul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (a : ι) (c : R)
    (f : ι → R) : ∑ x, (if x = a then c else 0) * f x = c * f a := by
  rw [Finset.sum_eq_single a]
  · rw [ite_pos' rfl]
  · intro x _ hne
    rw [ite_neg' hne, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem gradY_T_ne_zero {x y : Idx N M} (hy : N ≤ (y : ℕ)) (hxy : y < x) :
    gradY K false (some (false, y)) (some (false, x)) ≠ 0 := by
  have hLE : IsLE false (.T x y : Gen N M) :=
    ⟨hxy, fun h => absurd h (not_lt.mpr hy)⟩
  have h := gradY_lead (K := K) false (⟨.T x y, hLE⟩ : LE false N M)
  have h' : gradY K false (some (false, y)) (some (false, x))
      = MvPolynomial.X (⟨.T x y, hLE⟩ : LE false N M) := h
  rw [h']
  exact MvPolynomial.X_ne_zero _

/-- The triangular system, solved from the bottom. -/
theorem tri_step (hM : 2 ≤ M) : ∀ (k y₀ : ℕ), N ≤ y₀ → y₀ + k + 1 = N + M - 1 →
    ∃ (z : Idx N M → MvPolynomial (LE false N M) K) (d : MvPolynomial (LE false N M) K),
      d ≠ 0 ∧ z (lD hM) = d * tD K hM ∧ (∀ x : Idx N M, (x : ℕ) ≤ y₀ → z x = 0)
        ∧ ∀ y : Idx N M, y₀ ≤ (y : ℕ) → (y : ℕ) < N + M - 1 →
          ∑ x, z x * gradY K false (some (false, y)) (some (false, x))
            + (-(d * sD K hM)) * gradY K false (some (false, lD hM)) (some (true, y)) = 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro y₀ hy₀ hk
    refine ⟨fun x => if x = lD hM then tD K hM else 0, 1, one_ne_zero, ?_, ?_, ?_⟩
    · show (if lD hM = lD hM then tD K hM else 0) = 1 * tD K hM
      rw [ite_pos' rfl, one_mul]
    · intro x hx
      show (if x = lD hM then tD K hM else 0) = 0
      rw [ite_neg' (fun e => by rw [e, lD_val] at hx; omega)]
    · intro y hy1 hy2
      have hyl : y = l1D hM := Fin.ext (by rw [l1D_val]; omega)
      rw [sum_ite_mul, hyl]
      show tD K hM * sD K hM + -(1 * sD K hM) * tD K hM = 0
      ring
  | succ k ih =>
    intro y₀ hy₀ hk
    obtain ⟨z, d, hd, hzl, hz0, hR⟩ := ih (y₀ + 1) (by omega) (by omega)
    set yh : Idx N M := ⟨y₀, by omega⟩ with hyh
    set xh : Idx N M := ⟨y₀ + 1, by omega⟩ with hxh
    have hyhv : (yh : ℕ) = y₀ := rfl
    have hxhv : (xh : ℕ) = y₀ + 1 := rfl
    have hπ : gradY K false (some (false, yh)) (some (false, xh)) ≠ 0 :=
      gradY_T_ne_zero (by rw [hyhv]; exact hy₀) (Fin.lt_def.mpr (by rw [hyhv, hxhv]; omega))
    obtain ⟨π, hπe⟩ : ∃ π, π = gradY K false (some (false, yh)) (some (false, xh)) := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = -(∑ x, z x * gradY K false (some (false, yh)) (some (false, x))
        + (-(d * sD K hM)) * gradY K false (some (false, lD hM)) (some (true, yh))) := ⟨_, rfl⟩
    have hzxh : z xh = 0 := hz0 xh (by rw [hxhv])
    refine ⟨fun x => π * z x + (if x = xh then c else 0), π * d,
      mul_ne_zero (by rw [hπe]; exact hπ) hd, ?_, ?_, ?_⟩
    · show π * z (lD hM) + (if lD hM = xh then c else 0) = π * d * tD K hM
      rw [ite_neg' (fun e => by
        have := congrArg (fun t : Idx N M => (t : ℕ)) e
        simp only [lD_val, hxhv] at this
        omega), hzl]
      ring
    · intro x hx
      show π * z x + (if x = xh then c else 0) = 0
      rw [hz0 x (by omega), ite_neg' (fun e => by rw [e, hxhv] at hx; omega), mul_zero,
        add_zero]
    · intro y hy1 hy2
      have hsplit : ∀ G : Idx N M → MvPolynomial (LE false N M) K,
          ∑ x, (π * z x + (if x = xh then c else 0)) * G x
            = π * ∑ x, z x * G x + c * G xh := by
        intro G
        have : ∀ x : Idx N M, (π * z x + (if x = xh then c else 0)) * G x
            = π * (z x * G x) + (if x = xh then c else 0) * G x := fun x => by ring
        rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_ite_mul]
      show ∑ x, (π * z x + (if x = xh then c else 0))
            * gradY K false (some (false, y)) (some (false, x))
          + (-(π * d * sD K hM)) * gradY K false (some (false, lD hM)) (some (true, y)) = 0
      rw [hsplit]
      by_cases hyy : y = yh
      · rw [hyy, ← hπe, hc]
        ring
      · have hy3 : y₀ + 1 ≤ (y : ℕ) := by
          have : (y : ℕ) ≠ y₀ := fun e => hyy (Fin.ext e)
          omega
        have hz : gradY K false (some (false, y)) (some (false, xh) : IdxO N M) = 0 := by
          by_contra hne
          have h1 := Fin.lt_def.mp (gradY_ne_zero false hne).1
          rw [posV_false, posV_false, hxhv] at h1
          omega
        have hrow := hR y hy3 hy2
        rw [hz, mul_zero, add_zero]
        linear_combination π * hrow

/-- **A solution of the triangular system** with a non-zero last entry. -/
theorem tri_solve (hM : 2 ≤ M) :
    ∃ (z : Idx N M → MvPolynomial (LE false N M) K) (d : MvPolynomial (LE false N M) K),
      d ≠ 0 ∧ z (lD hM) = d * tD K hM ∧ (∀ x : Idx N M, (x : ℕ) ≤ N → z x = 0)
        ∧ ∀ y : Idx N M, N < (y : ℕ) → (y : ℕ) < N + M - 1 →
          ∑ x, z x * gradY K false (some (false, y)) (some (false, x))
            + (-(d * sD K hM)) * gradY K false (some (false, lD hM)) (some (true, y)) = 0 := by
  obtain ⟨z, d, hd, hzl, hz0, hR⟩ := tri_step (K := K) hM (M - 2) N (le_refl N) (by omega)
  exact ⟨z, d, hd, hzl, hz0, fun y hy1 hy2 => hR y (le_of_lt hy1) hy2⟩

/-! ### The second equation between the two middle entries -/

theorem mat_QD_col (hM : 2 ≤ M) {x : Idx N M} (hx : N < (x : ℕ)) (k : IdxO N M) :
    mat K false (.Q (nD hM) x) k (some (false, nD hM))
      = if k = some (true, x) then -1 else 0 := by
  have hxn : x ≠ nD hM := fun e => by rw [e, nD_val] at hx; exact lt_irrefl N hx
  show (Matrix.single (some (true, nD hM)) (some (false, x)) (1 : K)
      + tauQ K (nD hM) x • Matrix.single (some (true, x)) (some (false, nD hM)) 1
        : Matrix (IdxO N M) (IdxO N M) K) k (some (false, nD hM)) = _
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply]
  have c1 : ¬ ((some (true, nD hM) : IdxO N M) = k
      ∧ (some (false, x) : IdxO N M) = some (false, nD hM)) :=
    fun h => hxn (Prod.mk.inj (Option.some.inj h.2)).2
  have ht : tauQ K (nD hM) x = -1 := by
    unfold tauQ
    rw [ite_neg' (fun h => lt_irrefl N h.1)]
  rw [ite_neg' c1, zero_add, ht]
  by_cases hk : k = some (true, x)
  · rw [ite_pos' hk, ite_pos' ⟨hk.symm, rfl⟩, smul_eq_mul, mul_one]
  · rw [ite_neg' hk, ite_neg' (fun h => hk h.1.symm), smul_zero]

theorem mat_TD_col (hM : 2 ≤ M) (k : IdxO N M) :
    mat K false (.T (lD hM) (nD hM)) k (some (false, nD hM))
      = if k = some (false, lD hM) then 1 else 0 := by
  show (Matrix.single (some (false, lD hM)) (some (false, nD hM)) (1 : K)
      + sigT K (lD hM) (nD hM) • Matrix.single (some (true, nD hM)) (some (true, lD hM)) 1
        : Matrix (IdxO N M) (IdxO N M) K) k (some (false, nD hM)) = _
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply]
  have c2 : ¬ ((some (true, nD hM) : IdxO N M) = k
      ∧ (some (true, lD hM) : IdxO N M) = some (false, nD hM)) :=
    fun h => Bool.noConfusion (Prod.mk.inj (Option.some.inj h.2)).1
  rw [ite_neg' c2, smul_zero, add_zero]
  by_cases hk : k = some (false, lD hM)
  · rw [ite_pos' hk, ite_pos' ⟨hk.symm, rfl⟩]
  · rw [ite_neg' hk, ite_neg' (fun h => hk h.1.symm)]

/-- The equation given by the vanishing combination of derivations, on the first row of the
matrix of the symbols. -/
theorem EqC [CharZero K] (hM : 2 ≤ M) (P : LO false N M → MvPolynomial (LE false N M) K)
    (hsym : ∀ (h : LE false N M) (c : LO false N M),
      DE false (mat K false h.1)ᵀ (P c) + ∑ c', aE false (mat K false h.1)ᵀ c c' • P c' = 0)
    (z : Idx N M → MvPolynomial (LE false N M) K) (w : MvPolynomial (LE false N M) K)
    (hz : ∀ x : Idx N M, (x : ℕ) ≤ N → z x = 0)
    (hD : ∀ Q, DzD hM z w Q = 0) (j : IdxO N M) (hj : pO j = true) :
    ∑ x : Idx N M, z x * PhiM false P (some (true, x)) j
      - w * PhiM false P (some (false, lD hM)) j = 0 := by
  classical
  have h := hD (PhiM false P (some (false, nD hM)) j)
  unfold DzD at h
  have hrow : ∀ g : LE false N M, tyG g.1 = false → ∀ k, mat K false g.1 j k = 0 := by
    intro g hg k
    by_contra hne
    have := (mat_type false g.2 hne).1
    rw [hj, hg] at this
    exact Bool.noConfusion this
  have eQ : ∀ x : Idx N M,
      z x * DE false (mat K false (.Q (nD hM) x))ᵀ (PhiM false P (some (false, nD hM)) j)
        = z x * PhiM false P (some (true, x)) j := by
    intro x
    by_cases hx : N < (x : ℕ)
    · have hty : tyG (Gen.Q (nD hM) x : Gen N M) = false := pO_d (le_refl N)
      have h1 : DE false (mat K false (.Q (nD hM) x))ᵀ (PhiM false P (some (false, nD hM)) j)
          = -∑ k, (mat K false (.Q (nD hM) x) k (some (false, nD hM)) • PhiM false P k j
              - mat K false (.Q (nD hM) x) j k • PhiM false P (some (false, nD hM)) k) :=
        DE_PhiM_eq false P hsym (⟨.Q (nD hM) x, isLE_QD hM hx⟩ : LE false N M)
          (some (false, nD hM)) j
      rw [h1, Finset.sum_eq_single (some (true, x) : IdxO N M)]
      · rw [mat_QD_col hM hx, ite_pos' rfl, hrow ⟨_, isLE_QD hM hx⟩ hty, zero_smul, sub_zero,
          neg_smul, one_smul, neg_neg]
      · intro k _ hk
        rw [mat_QD_col hM hx, ite_neg' hk, hrow ⟨_, isLE_QD hM hx⟩ hty, zero_smul, zero_smul,
          sub_zero]
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [hz x (not_lt.mp hx), zero_mul, zero_mul]
  have eT : DE false (mat K false (.T (lD hM) (nD hM)))ᵀ (PhiM false P (some (false, nD hM)) j)
      = -PhiM false P (some (false, lD hM)) j := by
    have hty : tyG (Gen.T (lD hM) (nD hM) : Gen N M) = false :=
      pO_u (by rw [lD_val]; omega)
    have h1 : DE false (mat K false (.T (lD hM) (nD hM)))ᵀ
          (PhiM false P (some (false, nD hM)) j)
        = -∑ k, (mat K false (.T (lD hM) (nD hM)) k (some (false, nD hM)) • PhiM false P k j
            - mat K false (.T (lD hM) (nD hM)) j k • PhiM false P (some (false, nD hM)) k) :=
      DE_PhiM_eq false P hsym (⟨.T (lD hM) (nD hM), isLE_TD hM⟩ : LE false N M)
        (some (false, nD hM)) j
    rw [h1, Finset.sum_eq_single (some (false, lD hM) : IdxO N M)]
    · rw [mat_TD_col, ite_pos' rfl, hrow ⟨_, isLE_TD hM⟩ hty, zero_smul, sub_zero, one_smul]
    · intro k _ hk
      rw [mat_TD_col, ite_neg' hk, hrow ⟨_, isLE_TD hM⟩ hty, zero_smul, zero_smul, sub_zero]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  rw [Finset.sum_congr rfl fun x _ => eQ x, eT] at h
  linear_combination h

theorem tD_ne_zero (hM : 2 ≤ M) : (tD K hM : MvPolynomial (LE false N M) K) ≠ 0 := by
  have hLE : IsLE false (.Q (l1D hM) (lD hM) : Gen N M) :=
    ⟨by rw [l1D_val]; omega, Fin.lt_def.mpr (by rw [l1D_val, lD_val]; omega)⟩
  have h := gradY_lead (K := K) false (⟨.Q (l1D hM) (lD hM), hLE⟩ : LE false N M)
  have h' : tD K hM = MvPolynomial.X (⟨.Q (l1D hM) (lD hM), hLE⟩ : LE false N M) := h
  rw [h']
  exact MvPolynomial.X_ne_zero _

theorem gradY_mid (hM : 2 ≤ M) :
    gradY K false (some (false, l1D hM) : IdxO N M) (some (true, lD hM)) = -tD K hM := by
  have h := gradY_mirror' (K := K) false (some (false, lD hM) : IdxO N M) (some (true, l1D hM))
  have h' : gradY K false (some (false, l1D hM)) (some (true, lD hM))
      = (-(gO K (some (false, lD hM) : IdxO N M) * gO K (some (true, l1D hM) : IdxO N M)))
        • tD K hM := h
  rw [h', gO_of_pO_false (pO_u (by rw [lD_val]; omega)),
    gO_of_pO_false (pO_d (by rw [l1D_val]; omega)), mul_one, neg_smul, one_smul]

/-- **The middle entry.** If the entries of a column below the two middle positions vanish, so
does the entry at the position `(1, L)`. -/
theorem mid_elimD [CharZero K] (hM : 2 ≤ M) (P : LO false N M → MvPolynomial (LE false N M) K)
    (hsym : ∀ (h : LE false N M) (c : LO false N M),
      DE false (mat K false h.1)ᵀ (P c) + ∑ c', aE false (mat K false h.1)ᵀ c c' • P c' = 0)
    (j : IdxO N M) (hj : pO j = true)
    (hlow : ∀ b : Idx N M, N ≤ (b : ℕ) → (b : ℕ) < N + M - 1 →
      PhiM false P (some (true, b)) j = 0) :
    PhiM false P (some (true, lD hM)) j = 0 := by
  classical
  obtain ⟨z, d, hd, hzl, hz0, hR⟩ := tri_solve (K := K) hM
  have hD : ∀ Q, DzD hM z (-(d * sD K hM)) Q = 0 :=
    fun Q => DzD_of_X hM z _ (DzD_X hM z _ hz0 hR) Q
  have hC := EqC hM P hsym z (-(d * sD K hM)) hz0 hD j hj
  rw [Finset.sum_eq_single (lD hM)] at hC
  rotate_left
  · intro x _ hx
    by_cases hxN : N ≤ (x : ℕ)
    · have hx' : (x : ℕ) < N + M - 1 := by
        have h1 := x.isLt
        have h2 : (x : ℕ) ≠ N + M - 1 := fun e => hx (Fin.ext (by rw [lD_val]; exact e))
        omega
      rw [hlow x hxN hx', mul_zero]
    · rw [hz0 x (by omega), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  rw [hzl] at hC
  have hC' : tD K hM * PhiM false P (some (true, lD hM)) j
      + sD K hM * PhiM false P (some (false, lD hM)) j = 0 := by
    have : d * (tD K hM * PhiM false P (some (true, lD hM)) j
        + sD K hM * PhiM false P (some (false, lD hM)) j) = 0 := by
      linear_combination hC
    exact (mul_eq_zero.mp this).resolve_left hd
  -- the equation of the generic element at the row `L - 1`
  have hY := Y_eq false false P hsym (some (false, l1D hM)) j
  have e1 : ∀ k : IdxO N M,
      Ygen false false (some (false, l1D hM)) k * PhiM false P k j
        - PhiM false P (some (false, l1D hM)) k * Ygen false false k j
      = gradY K false (some (false, l1D hM)) k * PhiM false P k j := by
    intro k
    have : (Ygen false false k j : MvPolynomial (LE false N M) K) = 0 := by
      by_contra hne
      have := (Ygen_type false false hne).2
      rw [hj] at this
      exact Bool.noConfusion this
    rw [this, mul_zero, sub_zero, gradY_eq_Ygen, pO_u (by rw [l1D_val]; omega)]
  rw [Finset.sum_congr rfl fun k _ => e1 k,
    Finset.sum_eq_add (some (false, lD hM) : IdxO N M) (some (true, lD hM)) (by simp)] at hY
  rotate_left
  · intro k _ hk
    by_cases hz : gradY K false (some (false, l1D hM)) k = 0
    · rw [hz, zero_mul]
    · obtain ⟨hlt, hpk, -, hnn⟩ := gradY_ne_zero false hz
      have hlt' := Fin.lt_def.mp hlt
      rw [posV_false, l1D_val] at hlt'
      rcases k with _ | ⟨_ | _, b⟩
      · exact absurd rfl (hnn rfl).2
      · exfalso
        rw [posV_false] at hlt'
        have hb := b.isLt
        exact hk.1 (by rw [show b = lD hM from Fin.ext (by rw [lD_val]; omega)])
      · have hbN : N ≤ (b : ℕ) := by
          by_contra hcon
          have h1 : pO (some (true, b) : IdxO N M) = true := decide_eq_true (not_le.mp hcon)
          rw [← hpk, pO_u (by rw [l1D_val]; omega)] at h1
          exact Bool.noConfusion h1
        have hb := b.isLt
        have hbl : (b : ℕ) < N + M - 1 := by
          have h2 : (b : ℕ) ≠ N + M - 1 := fun e =>
            hk.2 (by rw [show b = lD hM from Fin.ext (by rw [lD_val]; exact e)])
          omega
        rw [hlow b hbN hbl, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro h
    exact absurd (Finset.mem_univ _) h
  have hs : gradY K false (some (false, l1D hM) : IdxO N M) (some (false, lD hM)) = sD K hM :=
    rfl
  rw [hs, gradY_mid hM] at hY
  have h2 : (2 : K) • (tD K hM * PhiM false P (some (true, lD hM)) j) = 0 := by
    rw [two_smul]
    linear_combination hC' - hY
  exact (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left two_ne_zero)).resolve_left
    (tD_ne_zero hM)

/-! ### The elimination of the rows -/

/-- In the block of the `ε`'s of `osp(2M|2N)`, every position except the first one and the
position `(1, L)` has a predecessor, and the entry of the generic element between them is not
zero. -/
theorem pred_pivotD (hM : 2 ≤ M) (k : IdxO N M) (hk : pO k = false) (hkn : k ≠ none)
    (hpos : N < ((posV k : Idx (DV N M) 0) : ℕ)) (hmid : k ≠ some (true, lD hM)) :
    ∃ i : IdxO N M, ((posV i : Idx (DV N M) 0) : ℕ) + 1 = (posV k : Idx (DV N M) 0) ∧
      (Ygen false false i k : MvPolynomial (LE false N M) K) ≠ 0 := by
  rcases k with _ | ⟨_ | _, b⟩
  · exact absurd rfl hkn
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
    have hLE : IsLE false (.T b b' : Gen N M) :=
      ⟨hlt, fun h => by rw [hb'] at h; simp only at h; omega⟩
    have hty : tyG (.T b b' : Gen N M) = false := by
      show decide ((b : ℕ) < N) = false
      exact decide_eq_false (not_lt.mpr hb)
    refine ⟨some (false, b'), ?_, ?_⟩
    · rw [posV_false, posV_false, hb']
      simp only
      omega
    · have h2 := Ygen_lead (K := K) false (⟨.T b b', hLE⟩ : LE false N M) hty
      have h3 : (Ygen false false (some (false, b')) (some (false, b))
          : MvPolynomial (LE false N M) K)
          = MvPolynomial.X (⟨.T b b', hLE⟩ : LE false N M) := h2
      rw [h3]
      exact MvPolynomial.X_ne_zero _
  · -- `k = (1, b)` with `b < L`
    have hb : N ≤ (b : ℕ) := by
      by_contra h
      have : pO (some (true, b) : IdxO N M) = true := decide_eq_true (not_le.mp h)
      rw [hk] at this
      exact Bool.noConfusion this
    have hbl := b.isLt
    have hlast : (b : ℕ) + 1 < N + M := by
      have h2 : (b : ℕ) ≠ N + M - 1 := fun e =>
        hmid (by rw [show b = lD hM from Fin.ext (by rw [lD_val]; exact e)])
      omega
    set b₁ : Idx N M := ⟨(b : ℕ) + 1, hlast⟩ with hb₁
    have hlt : b < b₁ := Fin.lt_def.mpr (by rw [hb₁]; simp)
    have hLE : IsLE false (.T b₁ b : Gen N M) :=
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
    · have h1 := Ygen_mirror (K := K) false false (some (false, b) : IdxO N M) (some (false, b₁))
      have h2 := Ygen_lead (K := K) false (⟨.T b₁ b, hLE⟩ : LE false N M) hty
      have h3 : (Ygen false false (some (true, b₁)) (some (true, b))
          : MvPolynomial (LE false N M) K)
          = (-thO K (some (false, b₁)) (some (false, b) : IdxO N M))
            • MvPolynomial.X (⟨.T b₁ b, hLE⟩ : LE false N M) := by
        rw [← h2]
        exact h1
      rw [h3]
      exact smul_ne_zero (neg_ne_zero.mpr (thO_ne_zero _ _)) (MvPolynomial.X_ne_zero _)

/-- For `osp(2M|2N)` with `M ≥ 2`: in a column of the block of the `δ`'s, the matrix of the
symbols vanishes in all the rows of the block of the `ε`'s except the first one. -/
theorem row_elimD [CharZero K] (hM : 2 ≤ M)
    (P : LO false N M → MvPolynomial (LE false N M) K)
    (hsym : ∀ (h : LE false N M) (c : LO false N M),
      DE false (mat K false h.1)ᵀ (P c) + ∑ c', aE false (mat K false h.1)ᵀ c c' • P c' = 0)
    (j : IdxO N M) (hj : pO j = true) :
    ∀ (n : ℕ) (k : IdxO N M), pO k = false → k ≠ none →
      N < ((posV k : Idx (DV N M) 0) : ℕ) →
      2 * (N + M) - ((posV k : Idx (DV N M) 0) : ℕ) = n → PhiM false P k j = 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk hkn hpos hn
    by_cases hmid : k = some (true, lD hM)
    · rw [hmid]
      refine mid_elimD hM P hsym j hj fun b hb1 hb2 => ?_
      have hbl := b.isLt
      refine ih (2 * (N + M) - ((posV (some (true, b) : IdxO N M) : Idx (DV N M) 0) : ℕ)) ?_ _
        (pO_d hb1) (by simp) ?_ rfl
      · rw [← hn, hmid, posV_true, posV_true, lD_val]
        omega
      · rw [posV_true]
        omega
    · obtain ⟨i, hi, hpiv⟩ := pred_pivotD (K := K) hM k hk hkn hpos hmid
      have heq := Y_eq false false P hsym i j
      have e1 : ∀ k' : IdxO N M,
          Ygen false false i k' * PhiM false P k' j - PhiM false P i k' * Ygen false false k' j
          = Ygen false false i k' * PhiM false P k' j := by
        intro k'
        have : (Ygen false false k' j : MvPolynomial (LE false N M) K) = 0 := by
          by_contra hne
          have := (Ygen_type false false hne).2
          rw [hj] at this
          exact Bool.noConfusion this
        rw [this, mul_zero, sub_zero]
      rw [Finset.sum_congr rfl fun k' _ => e1 k', Finset.sum_eq_single k] at heq
      · exact (mul_eq_zero.mp heq).resolve_left hpiv
      · intro k' _ hk'
        by_cases hz : (Ygen false false i k' : MvPolynomial (LE false N M) K) = 0
        · rw [hz, zero_mul]
        · have hlt := Fin.lt_def.mp (Ygen_lt false false hz)
          have hty := Ygen_type false false hz
          have hne : ((posV k' : Idx (DV N M) 0) : ℕ) ≠ (posV k : Idx (DV N M) 0) :=
            fun e => hk' (posV_injective (Fin.ext e))
          have h2 := posV_le_two k'
          have h3 := posV_le_two k
          have hk'n : k' ≠ none := by
            have hg : gradY K false i k' ≠ 0 := by
              rw [gradY_eq_Ygen, hty.1]
              exact hz
            exact ((gradY_ne_zero false hg).2.2.2 rfl).2
          rw [ih (2 * (N + M) - ((posV k' : Idx (DV N M) 0) : ℕ)) (by omega) k' hty.2 hk'n
            (by omega) rfl, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h

/-! ### Only the highest odd generator carries a symbol, for `osp(2M|2N)` with `M ≥ 2` -/

section TypeD

variable [CharZero K] (hM : 2 ≤ M) (P : LO false N M → MvPolynomial (LE false N M) K)
  (hsym : ∀ (h : LE false N M) (c : LO false N M),
    DE false (mat K false h.1)ᵀ (P c) + ∑ c', aE false (mat K false h.1)ᵀ c c' • P c' = 0)

include hM hsym

theorem P_zero_TD (x a : Idx N M) (hc : IsLO false (.T x a : Gen N M))
    (h : (a : ℕ) + 1 < N ∨ N < (x : ℕ)) : P ⟨.T x a, hc⟩ = 0 := by
  have e := PhiM_lead false P (⟨.T x a, hc⟩ : LO false N M)
  have e' : PhiM false P (some (false, x)) (some (false, a)) = P ⟨.T x a, hc⟩ := e
  rw [← e']
  rcases h with h | h
  · exact col_elim false P hsym (some (false, x)) (decide_eq_false (not_lt.mpr hc.2)) _ a rfl h
  · exact row_elimD hM P hsym (some (false, a)) (decide_eq_true hc.1) _ (some (false, x))
      (decide_eq_false (not_lt.mpr hc.2)) (by simp) (by rw [posV_false]; exact h) rfl

theorem P_zero_QD (a x : Idx N M) (hc : IsLO false (.Q a x : Gen N M)) :
    P ⟨.Q a x, hc⟩ = 0 := by
  have e := PhiM_lead false P (⟨.Q a x, hc⟩ : LO false N M)
  have e' : PhiM false P (some (true, a)) (some (false, x)) = P ⟨.Q a x, hc⟩ := e
  rw [← e']
  have hm := PhiM_mirror false P (some (true, a) : IdxO N M) (some (false, x))
  have hx := x.isLt
  have hz : PhiM false P (some (true, x)) (some (false, a)) = 0 :=
    row_elimD hM P hsym (some (false, a)) (decide_eq_true hc.1) _ (some (true, x))
      (decide_eq_false (not_lt.mpr hc.2)) (by simp) (by rw [posV_true]; omega) rfl
  have hm' : PhiM false P (some (true, x)) (some (false, a))
      = (-thO K (some (true, a) : IdxO N M) (some (false, x)))
        • PhiM false P (some (true, a)) (some (false, x)) := hm
  rw [hz] at hm'
  exact (smul_eq_zero.mp hm'.symm).resolve_left (neg_ne_zero.mpr (thO_ne_zero _ _))

end TypeD

end OddSingularVector
