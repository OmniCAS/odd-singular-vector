/-
Casimir-type operators of `osp` in the Fock space model.

Write `F_{i,j} = Theta (FM E_{i,j})` (`ThF`) for the operator of the projection of the matrix unit
`E_{i,j}` to `osp`, and `σ_j = (-1)^{p_j}` (`sgp`). For a set `S` of indices put

  `Cas S = ∑_{i,j ∈ S} σ_j F_{i,j} F_{j,i}`.

* `Theta_ThF`: the bracket of the operator of a matrix `X` of `osp` with `F_{i,j}` is
  `∑_k X_{k,i} F_{k,j} ∓ ∑_k X_{j,k} F_{i,k}`, as for the matrix units of `gl`.
* `Cas_comm`: if no non-zero entry of `X` joins `S` and its complement, the operator of `X`
  commutes with `Cas S`.
* `Cas_normal`: the normal form of `Cas S` with respect to the order `posV` of the indices. The
  products `F_{i,j} F_{j,i}` with `i` before `j` are moved to the other order with

    `F_{i,j} F_{j,i} = ε F_{j,i} F_{i,j} + c (F_{i,i} - ε F_{j,j})`,   `ε = (-1)^{p_i + p_j}`

  (`ThF_swap`; `ε` is `ssO` and `c` is `ccO`, which is `1` unless `j` is the index opposite to `i`).
-/
import OddSingularVector.OSP.Graded

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Definitions -/

variable (K) in
/-- `(-1)^{p_i}`. -/
def sgp (i : IdxO N M) : K := if pO i then -1 else 1

/-- The operator of `FM (E_{i,j})`. -/
noncomputable def ThF (lam : Idx N M → K) (i j : IdxO N M) : Op K (DV N M) 0 :=
  Theta lam (FM K (Matrix.single i j 1))

/-- The Casimir-type operator of a set of indices. -/
noncomputable def Cas (lam : Idx N M → K) (S : Finset (IdxO N M)) : Op K (DV N M) 0 :=
  ∑ i ∈ S, ∑ j ∈ S, sgp K j • (ThF lam i j * ThF lam j i)

variable (K) in
/-- The coefficient of the diagonal part in `ThF_swap`: `1`, unless `j` is the index opposite to
`i`. -/
def ccO (i j : IdxO N M) : K := 1 - (if j = barO i then thO K i j else 0)

variable (K) in
/-- `(-1)^{p_i + p_j}`. -/
def ssO (i j : IdxO N M) : K := if xor (pO i) (pO j) then -1 else 1

/-! ### Signs -/

theorem pvV_symm (i j : IdxO N M) : pvV j i = pvV i j := by
  rw [pvV_eq, pvV_eq, Bool.xor_comm]

theorem sgp_mul_self (i : IdxO N M) : sgp K i * sgp K i = 1 := by
  unfold sgp
  split_ifs <;> ring

theorem sgp_barO (i : IdxO N M) : sgp K (barO i) = sgp K i := by
  unfold sgp
  rw [pO_barO]

theorem ssO_mul_self (i j : IdxO N M) : ssO K i j * ssO K i j = 1 := by
  unfold ssO
  split_ifs <;> ring

theorem ssO_symm (i j : IdxO N M) : ssO K j i = ssO K i j := by
  unfold ssO
  rw [Bool.xor_comm]

theorem ssO_bar_right (i : IdxO N M) : ssO K i (barO i) = 1 := by
  unfold ssO
  rw [pO_barO]
  cases pO i <;> simp

/-- The sign of the bracket of two elements of the parity of `E_{i,j}`. -/
theorem sg_pvV_self (i j : IdxO N M) : sg K (pvV i j) (pvV i j) = ssO K i j := by
  rw [pvV_eq]
  unfold sg ssO
  cases pO i <;> cases pO j <;> simp

/-- `σ_j (-1)^{p_i + p_j} = σ_i`. -/
theorem sgp_mul_ssO (i j : IdxO N M) : sgp K j * ssO K i j = sgp K i := by
  unfold sgp ssO
  cases pO i <;> cases pO j <;> simp

/-- The change of the sign `σ_j (-1)^{q (p_i + p_j)}` along an entry `(j, k)` of parity `q`. -/
theorem sgp_mul_sg (i j k : IdxO N M) :
    sgp K k * sg K (pvV j k) (pvV i k) = sgp K j * sg K (pvV j k) (pvV i j) := by
  rw [pvV_eq, pvV_eq, pvV_eq]
  unfold sgp sg
  cases pO i <;> cases pO j <;> cases pO k <;> simp

theorem thO_self (i : IdxO N M) : thO K i i = 1 := by
  unfold thO
  rw [gO_mul_self]
  cases pO i <;> simp

theorem thO_bar_right (i : IdxO N M) : thO K i (barO i) = sgp K i := by
  unfold thO sgp
  rw [gO_mul_bar, pO_barO]
  cases pO i <;> simp

theorem thO_bar_left (i : IdxO N M) : thO K (barO i) i = sgp K i := by
  unfold thO sgp
  rw [mul_comm (gO K (barO i)), gO_mul_bar, pO_barO]
  cases pO i <;> simp

/-- `θ(i,j) θ(j,i) = (-1)^{p_i + p_j}`. -/
theorem thO_mul_swap (i j : IdxO N M) : thO K i j * thO K j i = ssO K i j := by
  rw [thO_cocycle, thO_self, mul_one]
  unfold sg ssO
  cases pO i <;> cases pO j <;> simp

/-! ### Matrix units -/

theorem single_parity (i j : IdxO N M) :
    ∀ a b, Matrix.single i j (1 : K) a b ≠ 0 → pvV a b = pvV i j := by
  intro a b h
  obtain ⟨rfl, rfl⟩ := single_apply_ne_zero h
  rfl

theorem FM_single_parity (i j : IdxO N M) :
    ∀ a b, FM K (Matrix.single i j (1 : K)) a b ≠ 0 → pvV a b = pvV i j :=
  FM_parity (pvV i j) _ (single_parity i j)

theorem mul_single_eq_sum (X : Matrix (IdxO N M) (IdxO N M) K) (i j : IdxO N M) :
    X * Matrix.single i j (1 : K) = ∑ k, X k i • Matrix.single k j 1 := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, Matrix.mul_apply]
  by_cases hb : j = b
  · simp [hb]
  · simp [hb]

theorem single_mul_eq_sum (X : Matrix (IdxO N M) (IdxO N M) K) (i j : IdxO N M) :
    Matrix.single i j (1 : K) * X = ∑ k, X j k • Matrix.single i k 1 := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, Matrix.mul_apply]
  by_cases ha : i = a
  · simp [ha]
  · simp [ha]

/-! ### The bracket with `F_{i,j}` -/

/-- **The bracket of the operator of a matrix of `osp` with `F_{i,j}`.** -/
theorem Theta_ThF (lam : Idx N M → K) (q : Bool) (X : Matrix (IdxO N M) (IdxO N M) K)
    (hq : ∀ i j, X i j ≠ 0 → pvV i j = q) (hs : starM K X = -X) (i j : IdxO N M) :
    Theta lam X * ThF lam i j - sg K q (pvV i j) • (ThF lam i j * Theta lam X)
      = ∑ k, X k i • ThF lam k j - sg K q (pvV i j) • ∑ k, X j k • ThF lam i k := by
  have h1 := Theta_bracket lam q (pvV i j) X (FM K (Matrix.single i j 1)) hq
    (FM_single_parity i j)
  have h2 := FM_bracket (pvV i j) q (Matrix.single i j (1 : K)) X (single_parity i j) hq hs
  unfold ThF
  rw [h1, h2, mul_single_eq_sum, single_mul_eq_sum, FM_sub, FM_smul, FM_sum, FM_sum, map_sub,
    map_smul, map_sum, map_sum]
  simp only [FM_smul, map_smul]

/-! ### The operator of a matrix of `osp` commutes with the Casimir-type operator -/

/-- The commutator of the operator of `X` with one term `F_{i,j} F_{j,i}`. -/
theorem Theta_comm_pair (lam : Idx N M → K) (q : Bool) (X : Matrix (IdxO N M) (IdxO N M) K)
    (hq : ∀ i j, X i j ≠ 0 → pvV i j = q) (hs : starM K X = -X) (i j : IdxO N M) :
    Theta lam X * (ThF lam i j * ThF lam j i) - ThF lam i j * ThF lam j i * Theta lam X
      = (∑ k, X k i • ThF lam k j) * ThF lam j i
        - sg K q (pvV i j) • ((∑ k, X j k • ThF lam i k) * ThF lam j i)
        + sg K q (pvV i j) • (ThF lam i j * ∑ k, X k j • ThF lam k i)
        - ThF lam i j * ∑ k, X i k • ThF lam j k := by
  have h1 := Theta_ThF lam q X hq hs i j
  have h2 := Theta_ThF lam q X hq hs j i
  rw [pvV_symm i j] at h2
  have hss : sg K q (pvV i j) * sg K q (pvV i j) = 1 := sg_mul_self _ _
  have key : ∀ (s : K) (T A B : Op K (DV N M) 0), s * s = 1 →
      T * (A * B) - A * B * T
        = (T * A - s • (A * T)) * B + s • (A * (T * B - s • (B * T))) := by
    intro s T A B hs'
    simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, hs',
      one_smul, mul_assoc]
    abel
  rw [key _ _ _ _ hss, h1, h2]
  simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, hss, one_smul]
  abel

/-- A double sum weighted by the entries of `X`, over a set that no non-zero entry of `X` leaves:
the restriction to the set may be put on either index. -/
theorem sum_supp_swap {V : Type*} [AddCommMonoid V] [Module K V] (S : Finset (IdxO N M))
    (X : Matrix (IdxO N M) (IdxO N M) K) (hS : ∀ i j, X i j ≠ 0 → (i ∈ S ↔ j ∈ S))
    (f : IdxO N M → IdxO N M → V) :
    ∑ i ∈ S, ∑ k, X k i • f k i = ∑ k ∈ S, ∑ i, X k i • f k i := by
  have eL : ∑ i ∈ S, ∑ k, X k i • f k i = ∑ i ∈ S, ∑ k ∈ S, X k i • f k i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_
    by_cases hx : X k i = 0
    · rw [hx, zero_smul]
    · exact absurd ((hS k i hx).mpr hi) hk
  have eR : ∑ k ∈ S, ∑ i, X k i • f k i = ∑ k ∈ S, ∑ i ∈ S, X k i • f k i := by
    refine Finset.sum_congr rfl fun k hk => ?_
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    by_cases hx : X k i = 0
    · rw [hx, zero_smul]
    · exact absurd ((hS k i hx).mp hk) hi
  rw [eL, eR, Finset.sum_comm]

/-- **The operator of a matrix of `osp` commutes with the Casimir-type operator of a set of
indices that no non-zero entry of the matrix leaves.** -/
theorem Cas_comm (lam : Idx N M → K) (S : Finset (IdxO N M)) (q : Bool)
    (X : Matrix (IdxO N M) (IdxO N M) K) (hq : ∀ i j, X i j ≠ 0 → pvV i j = q)
    (hs : starM K X = -X) (hS : ∀ i j, X i j ≠ 0 → (i ∈ S ↔ j ∈ S)) :
    Theta lam X * Cas lam S = Cas lam S * Theta lam X := by
  -- the commutator, term by term
  have e : Theta lam X * Cas lam S - Cas lam S * Theta lam X
      = ∑ i ∈ S, ∑ j ∈ S, sgp K j • ((∑ k, X k i • ThF lam k j) * ThF lam j i)
        - ∑ i ∈ S, ∑ j ∈ S,
            sgp K j • (sg K q (pvV i j) • ((∑ k, X j k • ThF lam i k) * ThF lam j i))
        + ∑ i ∈ S, ∑ j ∈ S,
            sgp K j • (sg K q (pvV i j) • (ThF lam i j * ∑ k, X k j • ThF lam k i))
        - ∑ i ∈ S, ∑ j ∈ S, sgp K j • (ThF lam i j * ∑ k, X i k • ThF lam j k) := by
    unfold Cas
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Theta_comm_pair lam q X hq hs i j, smul_sub,
      smul_add, smul_sub]
  -- the first and the last sums are equal
  have hA : ∑ i ∈ S, ∑ j ∈ S, sgp K j • ((∑ k, X k i • ThF lam k j) * ThF lam j i)
      = ∑ i ∈ S, ∑ j ∈ S, sgp K j • (ThF lam i j * ∑ k, X i k • ThF lam j k) := by
    have e1 : ∀ i : IdxO N M,
        ∑ j ∈ S, sgp K j • ((∑ k, X k i • ThF lam k j) * ThF lam j i)
          = ∑ k, X k i • ∑ j ∈ S, sgp K j • (ThF lam k j * ThF lam j i) := by
      intro i
      simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm]
    have e2 : ∀ i : IdxO N M,
        ∑ j ∈ S, sgp K j • (ThF lam i j * ∑ k, X i k • ThF lam j k)
          = ∑ k, X i k • ∑ j ∈ S, sgp K j • (ThF lam i j * ThF lam j k) := by
      intro i
      simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm]
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i]
    exact sum_supp_swap S X hS fun k i => ∑ j ∈ S, sgp K j • (ThF lam k j * ThF lam j i)
  -- the two middle sums are equal
  have hB : ∑ i ∈ S, ∑ j ∈ S,
        sgp K j • (sg K q (pvV i j) • ((∑ k, X j k • ThF lam i k) * ThF lam j i))
      = ∑ i ∈ S, ∑ j ∈ S,
        sgp K j • (sg K q (pvV i j) • (ThF lam i j * ∑ k, X k j • ThF lam k i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : ∑ j ∈ S, sgp K j • (sg K q (pvV i j) • ((∑ k, X j k • ThF lam i k) * ThF lam j i))
        = ∑ j ∈ S, ∑ k, X j k
            • ((sgp K j * sg K q (pvV i j)) • (ThF lam i k * ThF lam j i)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, smul_comm]
    have e2 : ∑ j ∈ S, sgp K j • (sg K q (pvV i j) • (ThF lam i j * ∑ k, X k j • ThF lam k i))
        = ∑ j ∈ S, ∑ k, X k j
            • ((sgp K k * sg K q (pvV i k)) • (ThF lam i j * ThF lam k i)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hx : X k j = 0
      · rw [hx, zero_smul, zero_smul, smul_zero, smul_zero]
      · have hsg := sgp_mul_sg (K := K) i k j
        rw [hq k j hx] at hsg
        rw [smul_smul, hsg, smul_comm]
    rw [e1, e2]
    exact (sum_supp_swap S X hS
      fun j k => (sgp K j * sg K q (pvV i j)) • (ThF lam i k * ThF lam j i)).symm
  rw [← sub_eq_zero, e, hA, hB]
  abel

/-! ### Exchanging `F_{i,j}` and `F_{j,i}` -/

theorem FM_single_diag (i : IdxO N M) :
    FM K (Matrix.single i i (1 : K))
      = Matrix.single i i 1 - Matrix.single (barO i) (barO i) 1 := by
  rw [FM_single, thO_self, neg_one_smul, sub_eq_add_neg]

/-- `FM E_{i,\bar i} = (1 - σ_i) E_{i,\bar i}`. -/
theorem FM_single_bar (i : IdxO N M) :
    FM K (Matrix.single i (barO i) (1 : K)) = (1 - sgp K i) • Matrix.single i (barO i) 1 := by
  rw [FM_single, barO_barO, thO_bar_right, sub_smul, one_smul, neg_smul, sub_eq_add_neg]

/-- The product `FM E_{i,j} * FM E_{j,i}`, when `j` is not the index opposite to `i`. -/
theorem FM_single_mul_swap (i j : IdxO N M) (h : j ≠ barO i) :
    FM K (Matrix.single i j (1 : K)) * FM K (Matrix.single j i 1)
      = Matrix.single i i 1 + ssO K i j • Matrix.single (barO j) (barO j) 1 := by
  have e1 : Matrix.single i j (1 : K) * Matrix.single j i 1 = Matrix.single i i 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have e2 : Matrix.single i j (1 : K) * Matrix.single (barO i) (barO j) 1 = 0 :=
    Matrix.single_mul_single_of_ne (c := (1 : K)) i j (barO i) h 1
  have e3 : Matrix.single (barO j) (barO i) (1 : K) * Matrix.single j i 1 = 0 :=
    Matrix.single_mul_single_of_ne (c := (1 : K)) (barO j) (barO i) j (Ne.symm h) 1
  have e4 : Matrix.single (barO j) (barO i) (1 : K) * Matrix.single (barO i) (barO j) 1
      = Matrix.single (barO j) (barO j) 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have e5 : (-thO K (barO i) (barO j)) * (-thO K (barO j) (barO i)) = ssO K i j := by
    rw [neg_mul_neg, thO_mul_swap]
    unfold ssO
    rw [pO_barO, pO_barO]
  rw [FM_single, FM_single]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, e1, e2, e3, e4, smul_zero, add_zero,
    zero_add, smul_smul, e5]

/-- The super bracket of `FM E_{i,j}` and `FM E_{j,i}`. -/
theorem FM_single_comm (i j : IdxO N M) :
    FM K (Matrix.single i j (1 : K)) * FM K (Matrix.single j i 1)
        - ssO K i j • (FM K (Matrix.single j i 1) * FM K (Matrix.single i j 1))
      = ccO K i j • (FM K (Matrix.single i i 1) - ssO K i j • FM K (Matrix.single j j 1)) := by
  by_cases h : j = barO i
  · subst h
    have hσ := sgp_mul_self (K := K) i
    have e1 : FM K (Matrix.single (barO i) i (1 : K))
        = (1 - sgp K i) • Matrix.single (barO i) i 1 := by
      have e := FM_single_bar (K := K) (barO i)
      rw [barO_barO, sgp_barO] at e
      exact e
    have e2 : Matrix.single i (barO i) (1 : K) * Matrix.single (barO i) i 1
        = Matrix.single i i 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    have e3 : Matrix.single (barO i) i (1 : K) * Matrix.single i (barO i) 1
        = Matrix.single (barO i) (barO i) 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    have e4 : ccO K i (barO i) = 1 - sgp K i := by
      unfold ccO
      rw [ite_pos' rfl, thO_bar_right]
    rw [FM_single_bar i, e1, ssO_bar_right, e4, FM_single_diag, FM_single_diag, barO_barO,
      smul_mul_smul_comm, smul_mul_smul_comm, e2, e3]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination
      (Matrix.single i i (1 : K) a b - Matrix.single (barO i) (barO i) (1 : K) a b) * hσ
  · have h' : i ≠ barO j := fun e => h (by rw [e, barO_barO])
    have hε := ssO_mul_self (K := K) i j
    have e1 : ccO K i j = 1 := by
      unfold ccO
      rw [ite_neg' h, sub_zero]
    rw [FM_single_mul_swap i j h, FM_single_mul_swap j i h', ssO_symm i j, e1, FM_single_diag,
      FM_single_diag]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (-(Matrix.single (barO i) (barO i) (1 : K) a b)) * hε

/-- **Exchanging `F_{i,j}` and `F_{j,i}`.** -/
theorem ThF_swap (lam : Idx N M → K) (i j : IdxO N M) :
    ThF lam i j * ThF lam j i
      = ssO K i j • (ThF lam j i * ThF lam i j)
        + ccO K i j • (ThF lam i i - ssO K i j • ThF lam j j) := by
  have hji : ∀ a b, FM K (Matrix.single j i (1 : K)) a b ≠ 0 → pvV a b = pvV i j := by
    rw [← pvV_symm i j]
    exact FM_single_parity j i
  have h := Theta_bracket lam (pvV i j) (pvV i j) (FM K (Matrix.single i j 1))
    (FM K (Matrix.single j i 1)) (FM_single_parity i j) hji
  rw [sg_pvV_self, FM_single_comm, map_smul, map_sub, map_smul] at h
  exact sub_eq_iff_eq_add'.mp h

/-! ### The normal form of the Casimir-type operator -/

/-- **The normal form of the Casimir-type operator** with respect to the order `posV` of the
indices: the diagonal terms, the terms of the Cartan subalgebra produced by the exchanges, and
twice the terms `F_{i,j} F_{j,i}` with `j` before `i`. -/
theorem Cas_normal (lam : Idx N M → K) (S : Finset (IdxO N M)) :
    Cas lam S
      = ∑ i ∈ S, sgp K i • (ThF lam i i * ThF lam i i)
        + ∑ i ∈ S, ∑ j ∈ S, (if (posV i : Idx (DV N M) 0) < posV j then
            (sgp K j * ccO K i j) • (ThF lam i i - ssO K i j • ThF lam j j) else 0)
        + (2 : K) • ∑ i ∈ S, ∑ j ∈ S, (if (posV j : Idx (DV N M) 0) < posV i then
            sgp K j • (ThF lam i j * ThF lam j i) else 0) := by
  -- the three kinds of pairs of indices
  have tri : ∀ i j : IdxO N M, sgp K j • (ThF lam i j * ThF lam j i)
      = (if i = j then sgp K j • (ThF lam i j * ThF lam j i) else 0)
        + (if (posV i : Idx (DV N M) 0) < posV j then
            sgp K j • (ThF lam i j * ThF lam j i) else 0)
        + (if (posV j : Idx (DV N M) 0) < posV i then
            sgp K j • (ThF lam i j * ThF lam j i) else 0) := by
    intro i j
    rcases lt_trichotomy (posV i : Idx (DV N M) 0) (posV j) with h | h | h
    · rw [ite_neg' (fun e => (ne_of_lt h) (congrArg posV e)), ite_pos' h,
        ite_neg' (not_lt_of_gt h), zero_add, add_zero]
    · have e := posV_injective h
      subst e
      rw [ite_pos' rfl, ite_neg' (lt_irrefl _), add_zero, add_zero]
    · rw [ite_neg' (fun e => (ne_of_gt h) (congrArg posV e)), ite_neg' (not_lt_of_gt h),
        ite_pos' h, zero_add, zero_add]
  -- the pairs with `i` before `j`: exchange the two factors
  have upper : ∀ i j : IdxO N M,
      (if (posV i : Idx (DV N M) 0) < posV j then
          sgp K j • (ThF lam i j * ThF lam j i) else 0)
        = (if (posV i : Idx (DV N M) 0) < posV j then
            sgp K i • (ThF lam j i * ThF lam i j) else 0)
          + (if (posV i : Idx (DV N M) 0) < posV j then
            (sgp K j * ccO K i j) • (ThF lam i i - ssO K i j • ThF lam j j) else 0) := by
    intro i j
    by_cases h : (posV i : Idx (DV N M) 0) < posV j
    · rw [ite_pos' h, ite_pos' h, ite_pos' h, ThF_swap, smul_add, smul_smul, smul_smul,
        sgp_mul_ssO]
    · rw [ite_neg' h, ite_neg' h, ite_neg' h, add_zero]
  have eD : ∑ i ∈ S, ∑ j ∈ S, (if i = j then sgp K j • (ThF lam i j * ThF lam j i) else 0)
      = ∑ i ∈ S, sgp K i • (ThF lam i i * ThF lam i i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_ite_eq S i fun j => sgp K j • (ThF lam i j * ThF lam j i), ite_pos' hi]
  have eU : ∑ i ∈ S, ∑ j ∈ S, (if (posV i : Idx (DV N M) 0) < posV j then
          sgp K j • (ThF lam i j * ThF lam j i) else 0)
      = ∑ i ∈ S, ∑ j ∈ S, (if (posV j : Idx (DV N M) 0) < posV i then
          sgp K j • (ThF lam i j * ThF lam j i) else 0)
        + ∑ i ∈ S, ∑ j ∈ S, (if (posV i : Idx (DV N M) 0) < posV j then
            (sgp K j * ccO K i j) • (ThF lam i i - ssO K i j • ThF lam j j) else 0) := by
    rw [Finset.sum_comm (s := S) (t := S)
      (f := fun i j => if (posV j : Idx (DV N M) 0) < posV i then
        sgp K j • (ThF lam i j * ThF lam j i) else 0), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => upper i j
  have e0 : Cas lam S = ∑ i ∈ S, ∑ j ∈ S,
      ((if i = j then sgp K j • (ThF lam i j * ThF lam j i) else 0)
        + (if (posV i : Idx (DV N M) 0) < posV j then
            sgp K j • (ThF lam i j * ThF lam j i) else 0)
        + (if (posV j : Idx (DV N M) 0) < posV i then
            sgp K j • (ThF lam i j * ThF lam j i) else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => tri i j
  rw [e0]
  simp only [Finset.sum_add_distrib]
  rw [eD, eU, two_smul]
  abel

end OddSingularVector
