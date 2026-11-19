/-
Casimir-type operators of `osp(2M|2N)` in the Fock space model of the Borel subalgebra (II).

This is `OSP/Casimir.lean` with the model `Theta` of the order `posV` replaced by the model
`ThetaE` of the order `posE` (`OSPE/Model.lean`); the statements about matrices (`FM`, `starM`,
`thO`, the signs `sgp`, `ssO`, `ccO`) do not depend on the order and are used from `OSP/`.

* `ThFE lam i j = ThetaE lam (FM E_{i,j})`, `CasE lam S = ∑_{i,j ∈ S} σ_j F_{i,j} F_{j,i}`.
* `CasE_comm`: the operator of a matrix of `osp` that does not join `S` and its complement
  commutes with `CasE S`.
* `CasE_normal`: the normal form of `CasE S` with respect to the order `posE`.
-/
import OddSingularVector.OSPE.Model
import OddSingularVector.OSP.Casimir

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Definitions -/

/-- The operator of `FM (E_{i,j})` in the model of (II). -/
noncomputable def ThFE (lam : Idx N M → K) (i j : IdxO N M) : Op K (DVE N M) 0 :=
  ThetaE lam (FM K (Matrix.single i j 1))

/-- The Casimir-type operator of a set of indices, in the model of (II). -/
noncomputable def CasE (lam : Idx N M → K) (S : Finset (IdxO N M)) : Op K (DVE N M) 0 :=
  ∑ i ∈ S, ∑ j ∈ S, sgp K j • (ThFE lam i j * ThFE lam j i)

/-- `ThetaE_bracket` with the parities written with `pvV`. -/
theorem ThetaE_bracket' (lam : Idx N M → K) (p q : Bool) (X Y : Matrix (IdxO N M) (IdxO N M) K)
    (hX : ∀ i j, X i j ≠ 0 → pvV i j = p) (hY : ∀ i j, Y i j ≠ 0 → pvV i j = q) :
    ThetaE lam X * ThetaE lam Y - sg K p q • (ThetaE lam Y * ThetaE lam X)
      = ThetaE lam (X * Y - sg K p q • (Y * X)) :=
  ThetaE_bracket lam p q X Y (fun i j h => (pvE_eq_pvV i j).trans (hX i j h))
    (fun i j h => (pvE_eq_pvV i j).trans (hY i j h))

/-! ### The bracket with `F_{i,j}` -/

/-- **The bracket of the operator of a matrix of `osp` with `F_{i,j}`.** -/
theorem ThetaE_ThFE (lam : Idx N M → K) (q : Bool) (X : Matrix (IdxO N M) (IdxO N M) K)
    (hq : ∀ i j, X i j ≠ 0 → pvV i j = q) (hs : starM K X = -X) (i j : IdxO N M) :
    ThetaE lam X * ThFE lam i j - sg K q (pvV i j) • (ThFE lam i j * ThetaE lam X)
      = ∑ k, X k i • ThFE lam k j - sg K q (pvV i j) • ∑ k, X j k • ThFE lam i k := by
  have h1 := ThetaE_bracket' lam q (pvV i j) X (FM K (Matrix.single i j 1)) hq
    (FM_single_parity i j)
  have h2 := FM_bracket (pvV i j) q (Matrix.single i j (1 : K)) X (single_parity i j) hq hs
  unfold ThFE
  rw [h1, h2, mul_single_eq_sum, single_mul_eq_sum, FM_sub, FM_smul, FM_sum, FM_sum, map_sub,
    map_smul, map_sum, map_sum]
  simp only [FM_smul, map_smul]

/-! ### The operator of a matrix of `osp` commutes with the Casimir-type operator -/

/-- The commutator of the operator of `X` with one term `F_{i,j} F_{j,i}`. -/
theorem ThetaE_comm_pair (lam : Idx N M → K) (q : Bool) (X : Matrix (IdxO N M) (IdxO N M) K)
    (hq : ∀ i j, X i j ≠ 0 → pvV i j = q) (hs : starM K X = -X) (i j : IdxO N M) :
    ThetaE lam X * (ThFE lam i j * ThFE lam j i) - ThFE lam i j * ThFE lam j i * ThetaE lam X
      = (∑ k, X k i • ThFE lam k j) * ThFE lam j i
        - sg K q (pvV i j) • ((∑ k, X j k • ThFE lam i k) * ThFE lam j i)
        + sg K q (pvV i j) • (ThFE lam i j * ∑ k, X k j • ThFE lam k i)
        - ThFE lam i j * ∑ k, X i k • ThFE lam j k := by
  have h1 := ThetaE_ThFE lam q X hq hs i j
  have h2 := ThetaE_ThFE lam q X hq hs j i
  rw [pvV_symm i j] at h2
  have hss : sg K q (pvV i j) * sg K q (pvV i j) = 1 := sg_mul_self _ _
  have key : ∀ (s : K) (T A B : Op K (DVE N M) 0), s * s = 1 →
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
theorem sum_supp_swapE {V : Type*} [AddCommMonoid V] [Module K V] (S : Finset (IdxO N M))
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
theorem CasE_comm (lam : Idx N M → K) (S : Finset (IdxO N M)) (q : Bool)
    (X : Matrix (IdxO N M) (IdxO N M) K) (hq : ∀ i j, X i j ≠ 0 → pvV i j = q)
    (hs : starM K X = -X) (hS : ∀ i j, X i j ≠ 0 → (i ∈ S ↔ j ∈ S)) :
    ThetaE lam X * CasE lam S = CasE lam S * ThetaE lam X := by
  -- the commutator, term by term
  have e : ThetaE lam X * CasE lam S - CasE lam S * ThetaE lam X
      = ∑ i ∈ S, ∑ j ∈ S, sgp K j • ((∑ k, X k i • ThFE lam k j) * ThFE lam j i)
        - ∑ i ∈ S, ∑ j ∈ S,
            sgp K j • (sg K q (pvV i j) • ((∑ k, X j k • ThFE lam i k) * ThFE lam j i))
        + ∑ i ∈ S, ∑ j ∈ S,
            sgp K j • (sg K q (pvV i j) • (ThFE lam i j * ∑ k, X k j • ThFE lam k i))
        - ∑ i ∈ S, ∑ j ∈ S, sgp K j • (ThFE lam i j * ∑ k, X i k • ThFE lam j k) := by
    unfold CasE
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ThetaE_comm_pair lam q X hq hs i j, smul_sub,
      smul_add, smul_sub]
  -- the first and the last sums are equal
  have hA : ∑ i ∈ S, ∑ j ∈ S, sgp K j • ((∑ k, X k i • ThFE lam k j) * ThFE lam j i)
      = ∑ i ∈ S, ∑ j ∈ S, sgp K j • (ThFE lam i j * ∑ k, X i k • ThFE lam j k) := by
    have e1 : ∀ i : IdxO N M,
        ∑ j ∈ S, sgp K j • ((∑ k, X k i • ThFE lam k j) * ThFE lam j i)
          = ∑ k, X k i • ∑ j ∈ S, sgp K j • (ThFE lam k j * ThFE lam j i) := by
      intro i
      simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm]
    have e2 : ∀ i : IdxO N M,
        ∑ j ∈ S, sgp K j • (ThFE lam i j * ∑ k, X i k • ThFE lam j k)
          = ∑ k, X i k • ∑ j ∈ S, sgp K j • (ThFE lam i j * ThFE lam j k) := by
      intro i
      simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm]
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i]
    exact sum_supp_swapE S X hS fun k i => ∑ j ∈ S, sgp K j • (ThFE lam k j * ThFE lam j i)
  -- the two middle sums are equal
  have hB : ∑ i ∈ S, ∑ j ∈ S,
        sgp K j • (sg K q (pvV i j) • ((∑ k, X j k • ThFE lam i k) * ThFE lam j i))
      = ∑ i ∈ S, ∑ j ∈ S,
        sgp K j • (sg K q (pvV i j) • (ThFE lam i j * ∑ k, X k j • ThFE lam k i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : ∑ j ∈ S, sgp K j • (sg K q (pvV i j) • ((∑ k, X j k • ThFE lam i k) * ThFE lam j i))
        = ∑ j ∈ S, ∑ k, X j k
            • ((sgp K j * sg K q (pvV i j)) • (ThFE lam i k * ThFE lam j i)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, smul_comm]
    have e2 : ∑ j ∈ S, sgp K j • (sg K q (pvV i j) • (ThFE lam i j * ∑ k, X k j • ThFE lam k i))
        = ∑ j ∈ S, ∑ k, X k j
            • ((sgp K k * sg K q (pvV i k)) • (ThFE lam i j * ThFE lam k i)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hx : X k j = 0
      · rw [hx, zero_smul, zero_smul, smul_zero, smul_zero]
      · have hsg := sgp_mul_sg (K := K) i k j
        rw [hq k j hx] at hsg
        rw [smul_smul, hsg, smul_comm]
    rw [e1, e2]
    exact (sum_supp_swapE S X hS
      fun j k => (sgp K j * sg K q (pvV i j)) • (ThFE lam i k * ThFE lam j i)).symm
  rw [← sub_eq_zero, e, hA, hB]
  abel

/-! ### Exchanging `F_{i,j}` and `F_{j,i}` -/

/-- **Exchanging `F_{i,j}` and `F_{j,i}`.** -/
theorem ThFE_swap (lam : Idx N M → K) (i j : IdxO N M) :
    ThFE lam i j * ThFE lam j i
      = ssO K i j • (ThFE lam j i * ThFE lam i j)
        + ccO K i j • (ThFE lam i i - ssO K i j • ThFE lam j j) := by
  have hji : ∀ a b, FM K (Matrix.single j i (1 : K)) a b ≠ 0 → pvV a b = pvV i j := by
    rw [← pvV_symm i j]
    exact FM_single_parity j i
  have h := ThetaE_bracket' lam (pvV i j) (pvV i j) (FM K (Matrix.single i j 1))
    (FM K (Matrix.single j i 1)) (FM_single_parity i j) hji
  rw [sg_pvV_self, FM_single_comm, map_smul, map_sub, map_smul] at h
  exact sub_eq_iff_eq_add'.mp h

/-! ### The normal form of the Casimir-type operator -/

/-- **The normal form of the Casimir-type operator** with respect to the order `posV` of the
indices: the diagonal terms, the terms of the Cartan subalgebra produced by the exchanges, and
twice the terms `F_{i,j} F_{j,i}` with `j` before `i`. -/
theorem CasE_normal (lam : Idx N M → K) (S : Finset (IdxO N M)) :
    CasE lam S
      = ∑ i ∈ S, sgp K i • (ThFE lam i i * ThFE lam i i)
        + ∑ i ∈ S, ∑ j ∈ S, (if posE i < posE j then
            (sgp K j * ccO K i j) • (ThFE lam i i - ssO K i j • ThFE lam j j) else 0)
        + (2 : K) • ∑ i ∈ S, ∑ j ∈ S, (if posE j < posE i then
            sgp K j • (ThFE lam i j * ThFE lam j i) else 0) := by
  -- the three kinds of pairs of indices
  have tri : ∀ i j : IdxO N M, sgp K j • (ThFE lam i j * ThFE lam j i)
      = (if i = j then sgp K j • (ThFE lam i j * ThFE lam j i) else 0)
        + (if posE i < posE j then
            sgp K j • (ThFE lam i j * ThFE lam j i) else 0)
        + (if posE j < posE i then
            sgp K j • (ThFE lam i j * ThFE lam j i) else 0) := by
    intro i j
    rcases lt_trichotomy (posE i) (posE j) with h | h | h
    · rw [ite_neg' (fun e => (ne_of_lt h) (congrArg posE e)), ite_pos' h,
        ite_neg' (not_lt_of_gt h), zero_add, add_zero]
    · have e := posE_injective h
      subst e
      rw [ite_pos' rfl, ite_neg' (lt_irrefl _), add_zero, add_zero]
    · rw [ite_neg' (fun e => (ne_of_gt h) (congrArg posE e)), ite_neg' (not_lt_of_gt h),
        ite_pos' h, zero_add, zero_add]
  -- the pairs with `i` before `j`: exchange the two factors
  have upper : ∀ i j : IdxO N M,
      (if posE i < posE j then
          sgp K j • (ThFE lam i j * ThFE lam j i) else 0)
        = (if posE i < posE j then
            sgp K i • (ThFE lam j i * ThFE lam i j) else 0)
          + (if posE i < posE j then
            (sgp K j * ccO K i j) • (ThFE lam i i - ssO K i j • ThFE lam j j) else 0) := by
    intro i j
    by_cases h : posE i < posE j
    · rw [ite_pos' h, ite_pos' h, ite_pos' h, ThFE_swap, smul_add, smul_smul, smul_smul,
        sgp_mul_ssO]
    · rw [ite_neg' h, ite_neg' h, ite_neg' h, add_zero]
  have eD : ∑ i ∈ S, ∑ j ∈ S, (if i = j then sgp K j • (ThFE lam i j * ThFE lam j i) else 0)
      = ∑ i ∈ S, sgp K i • (ThFE lam i i * ThFE lam i i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_ite_eq S i fun j => sgp K j • (ThFE lam i j * ThFE lam j i), ite_pos' hi]
  have eU : ∑ i ∈ S, ∑ j ∈ S, (if posE i < posE j then
          sgp K j • (ThFE lam i j * ThFE lam j i) else 0)
      = ∑ i ∈ S, ∑ j ∈ S, (if posE j < posE i then
          sgp K j • (ThFE lam i j * ThFE lam j i) else 0)
        + ∑ i ∈ S, ∑ j ∈ S, (if posE i < posE j then
            (sgp K j * ccO K i j) • (ThFE lam i i - ssO K i j • ThFE lam j j) else 0) := by
    rw [Finset.sum_comm (s := S) (t := S)
      (f := fun i j => if posE j < posE i then
        sgp K j • (ThFE lam i j * ThFE lam j i) else 0), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => upper i j
  have e0 : CasE lam S = ∑ i ∈ S, ∑ j ∈ S,
      ((if i = j then sgp K j • (ThFE lam i j * ThFE lam j i) else 0)
        + (if posE i < posE j then
            sgp K j • (ThFE lam i j * ThFE lam j i) else 0)
        + (if posE j < posE i then
            sgp K j • (ThFE lam i j * ThFE lam j i) else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => tri i j
  rw [e0]
  simp only [Finset.sum_add_distrib]
  rw [eD, eU, two_smul]
  abel

end OddSingularVector
