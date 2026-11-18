/-
Families of polynomials whose vector of the model is annihilated by the positive part of `g_0`.

* `Wof p = ∑_c f_c · Qu (p c) · vac`, and `IsSingFam`: `Wof p` has weight `μ` and is annihilated
  by the transposes of the even lowering generators of `g_0`.
* `IsSingFam.hsym`, `IsSingFam.hwt`: the equations satisfied by the components of top degree.
* `exists_hc_ne_zero`: a non-zero family has a non-zero component of top degree.
* `singFam_of_primitive`: a primitive vector of weight `μ` and of `δ`-degree `-1` of the Verma
  module comes from such a family.
-/
import OddSingularVector.OSP.Weights

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-- The vector of the model attached to a family of polynomials. -/
noncomputable def Wof (odd : Bool) (lam : Idx N M → K)
    (p : LO odd N M → MvPolynomial (LE odd N M) K) : Fock K (DV N M) 0 :=
  ∑ c, Theta lam (mat K odd c.1) (repO odd lam (Qu K odd (p c)) vac)

theorem Wof_add (odd : Bool) (lam : Idx N M → K)
    (p p' : LO odd N M → MvPolynomial (LE odd N M) K) :
    Wof odd lam (fun c => p c + p' c) = Wof odd lam p + Wof odd lam p' := by
  unfold Wof
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_add, map_add, LinearMap.add_apply, map_add]

theorem Wof_smul (odd : Bool) (lam : Idx N M → K) (s : K)
    (p : LO odd N M → MvPolynomial (LE odd N M) K) :
    Wof odd lam (fun c => s • p c) = s • Wof odd lam p := by
  unfold Wof
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, map_smul]

/-- The vector of the family has weight `μ` and is annihilated by the positive part of `g_0`. -/
structure IsSingFam (odd : Bool) (lam mu : Idx N M → K)
    (p : LO odd N M → MvPolynomial (LE odd N M) K) : Prop where
  wt : ∀ a, Theta lam (mat K odd (.T a a)) (Wof odd lam p) = mu a • Wof odd lam p
  sing : ∀ h : LE odd N M, Theta lam (mat K odd h.1)ᵀ (Wof odd lam p) = 0

theorem IsSingFam.add {odd : Bool} {lam mu : Idx N M → K}
    {p p' : LO odd N M → MvPolynomial (LE odd N M) K} (hp : IsSingFam odd lam mu p)
    (hp' : IsSingFam odd lam mu p') : IsSingFam odd lam mu (fun c => p c + p' c) where
  wt := fun a => by rw [Wof_add, map_add, hp.wt a, hp'.wt a, smul_add]
  sing := fun h => by rw [Wof_add, map_add, hp.sing h, hp'.sing h, add_zero]

theorem IsSingFam.smul {odd : Bool} {lam mu : Idx N M → K}
    {p : LO odd N M → MvPolynomial (LE odd N M) K} (hp : IsSingFam odd lam mu p) (s : K) :
    IsSingFam odd lam mu (fun c => s • p c) where
  wt := fun a => by rw [Wof_smul, map_smul, hp.wt a, smul_comm]
  sing := fun h => by rw [Wof_smul, map_smul, hp.sing h, smul_zero]

/-- The symbol equations of the positive part of `g_0` for the components of degree `k`. -/
theorem IsSingFam.hsym [CharZero K] {odd : Bool} {lam mu : Idx N M → K}
    {p : LO odd N M → MvPolynomial (LE odd N M) K} (hs : IsSingFam odd lam mu p) (k : ℕ)
    (hp : ∀ c, (p c).totalDegree ≤ k) (h : LE odd N M) (c : LO odd N M) :
    DE odd (mat K odd h.1)ᵀ (MvPolynomial.homogeneousComponent k (p c))
      + ∑ c', aE odd (mat K odd h.1)ᵀ c c' • MvPolynomial.homogeneousComponent k (p c') = 0 := by
  have h1 := sym_eq odd lam (isUp0_transpose (K := K) odd h) k p hp 0 (by
    have := hs.sing h
    unfold Wof at this
    rw [this, zero_smul]) c
  rwa [chiE_transpose, zero_smul, add_zero] at h1

/-- The weight equations for the components of degree `k`. -/
theorem IsSingFam.hwt [CharZero K] {odd : Bool} {lam mu : Idx N M → K}
    {p : LO odd N M → MvPolynomial (LE odd N M) K} (hs : IsSingFam odd lam mu p) (k : ℕ)
    (hp : ∀ c, (p c).totalDegree ≤ k) (a : Idx N M) (c : LO odd N M) :
    DE odd (mat K odd (.T a a)) (MvPolynomial.homogeneousComponent k (p c))
      = (mu a - lam a - wtG K c.1 a) • MvPolynomial.homogeneousComponent k (p c) := by
  classical
  have h1 := sym_eq odd lam (isUp0_Tdiag (K := K) odd a) k p hp (mu a) (by
    have := hs.wt a
    unfold Wof at this
    exact this) c
  have e : ∑ c', aE odd (mat K odd (.T a a)) c c' • MvPolynomial.homogeneousComponent k (p c')
      = wtG K c.1 a • MvPolynomial.homogeneousComponent k (p c) := by
    rw [Finset.sum_eq_single c]
    · rw [aE_Tdiag, ite_pos' rfl]
    · intro c' _ hne
      rw [aE_Tdiag, ite_neg' hne, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [chiE_Tdiag, e] at h1
  rw [sub_smul, sub_smul, ← h1]
  abel

/-! ### The top degree of a family -/

/-- The largest degree of the polynomials of a family. -/
noncomputable def dgF (odd : Bool) (p : LO odd N M → MvPolynomial (LE odd N M) K) : ℕ :=
  Finset.univ.sup fun c => (p c).totalDegree

theorem le_dgF (odd : Bool) (p : LO odd N M → MvPolynomial (LE odd N M) K) (c : LO odd N M) :
    (p c).totalDegree ≤ dgF odd p :=
  Finset.le_sup (f := fun c => (p c).totalDegree) (Finset.mem_univ c)

/-- A non-zero family has a non-zero component of top degree. -/
theorem exists_hc_ne_zero (odd : Bool) (p : LO odd N M → MvPolynomial (LE odd N M) K)
    (hp : p ≠ 0) : ∃ c, MvPolynomial.homogeneousComponent (dgF odd p) (p c) ≠ 0 := by
  by_contra hall
  have hall' : ∀ c, MvPolynomial.homogeneousComponent (dgF odd p) (p c) = 0 := by
    intro c
    by_contra hne
    exact hall ⟨c, hne⟩
  rcases Nat.eq_zero_or_pos (dgF odd p) with h0 | hpos
  · apply hp
    funext c
    have := le_dgF odd p c
    rw [h0] at this
    have hz := hall' c
    rw [h0] at hz
    exact eq_zero_of_hc_zero (p c) this hz
  · obtain ⟨k, hk⟩ : ∃ k, dgF odd p = k + 1 := ⟨dgF odd p - 1, by omega⟩
    have hle : dgF odd p ≤ k := by
      refine Finset.sup_le fun c _ => ?_
      have h1 := le_dgF odd p c
      have h2 := hall' c
      rw [hk] at h1 h2
      exact totalDegree_le_of_hc (p c) k h1 h2
    omega

/-! ### From the Verma module to the families -/

theorem vermaOToModel_family (odd : Bool) (lam : Idx N M → K)
    (p : LO odd N M → MvPolynomial (LE odd N M) K) :
    vermaOToModel odd lam (∑ c, (gen K odd c.1 * Qu K odd (p c)) • hwvO odd lam)
      = toModelO odd lam (Wof odd lam p) := by
  unfold Wof
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, vermaOToModel_hwvO, smul_toModelO, map_mul, repO_gen, Module.End.mul_apply]

/-- The sum of the `λ_a` over the `δ`'s, for the weight `λ - β`, `β = δ_s + ε_t`. -/
theorem lamD_shiftPlus (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) : lamD (shiftPlus lam p q) = lamD lam - 1 := by
  classical
  unfold lamD shiftPlus
  have e : ∀ c : Idx N M, (if (c : ℕ) < N then
        lam c - (if c = p then (1 : K) else 0) - (if c = q then 1 else 0) else 0)
      = (if (c : ℕ) < N then lam c else 0) - (if c = p then 1 else 0) := by
    intro c
    by_cases hc : (c : ℕ) < N
    · have hcq : ¬ c = q := fun h => by
        rw [h] at hc
        omega
      rw [ite_pos' hc, ite_pos' hc, ite_neg' hcq, sub_zero]
    · have hcp : ¬ c = p := fun h => hc (by rw [h]; exact hp)
      rw [ite_neg' hc, ite_neg' hc, ite_neg' hcp, sub_zero]
  rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ p,
    ite_pos' (Finset.mem_univ _)]

theorem Cd_smul_of_weight (odd : Bool) {mu : Idx N M → K} {V : Type*} [AddCommGroup V]
    [Module K V] [Module (UO K odd N M) V] [IsScalarTower K (UO K odd N M) V] {x : V}
    (hw : HasWeightO K odd mu x) : Cd K N M odd • x = lamD mu • x := by
  unfold Cd lamD
  rw [Finset.sum_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [hw c, algebraMap_smul]
  · rw [zero_smul, zero_smul]

/-- A primitive vector of weight `λ - β` (`β = δ_s + ε_t`) of the Verma module comes from a family
of polynomials whose vector is annihilated by the positive part of `g_0`. -/
theorem singFam_of_primitive [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) {x : VermaO odd lam}
    (hx : IsPrimitiveO K odd N M x) (hw : HasWeightO K odd (shiftPlus lam p q) x) :
    ∃ P : LO odd N M → MvPolynomial (LE odd N M) K,
      x = ∑ c, (gen K odd c.1 * Qu K odd (P c)) • hwvO odd lam ∧
        IsSingFam odd lam (shiftPlus lam p q) P := by
  have hC : Cd K N M odd • x = (lamD lam - 1) • x := by
    rw [Cd_smul_of_weight odd hw, lamD_shiftPlus lam hp hq]
  obtain ⟨P, hP⟩ := verma_deg_neg_one odd lam hC
  refine ⟨P, hP, ?_, ?_⟩
  · intro a
    have h1 := congrArg (vermaOToModel odd lam) (hw a)
    rw [map_smul, map_smul, hP, vermaOToModel_family, gen_smul_toModelO, algebraMap_smul,
      ← map_smul] at h1
    exact (toModelO odd lam).injective h1
  · intro h
    obtain ⟨ε, hε, hpos⟩ := transpose_mat (K := K) odd h.2
    have h1 := congrArg (vermaOToModel odd lam) (hx (dagG h.1) hpos)
    rw [map_smul, hP, vermaOToModel_family, gen_smul_toModelO, map_zero] at h1
    have h2 : Theta lam (mat K odd (dagG h.1)) (Wof odd lam P) = 0 :=
      (toModelO odd lam).injective (h1.trans (map_zero _).symm)
    rw [hε, map_smul, LinearMap.smul_apply, h2, smul_zero]

end OddSingularVector
