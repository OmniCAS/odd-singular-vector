/-
The reduction of the existence half of Conjecture 8 (`β = δ_s + ε_t`) to `g_0`.

* `lemmaA`: for a `β`-atypical weight, every positive generator annihilates the vector of a family
  of weight `λ - β` that is annihilated by the positive part of `g_0`.
* `inj_Zs`: the homomorphism from the Verma module to the model is injective on the vectors of
  `δ`-degree `≥ -1`.
* `primitive_of_singFam`, `hom_of_singFam`: such a family gives a primitive vector of weight
  `λ - β` of the Verma module, and, if it is not zero, a non-zero homomorphism
  `M(λ - β) → M(λ)`.
-/
import OddSingularVector.OSP.LemmaA
import OddSingularVector.OSP.HvalShift

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

theorem Hval_eq_of_atypical (odd : Bool) (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (hat : AtypicalPlus odd lam p q) :
    Hval (Sall odd) (hatv lam) = Hval (Sall odd) (hatv (shiftPlus lam p q)) := by
  have h := Hval_shiftPlus odd lam hp hq
  unfold AtypicalPlus at hat
  rw [hat, mul_zero] at h
  exact sub_eq_zero.mp h

theorem gdeg_pos {e : Gen N M} (he : IsPos e) : 0 ≤ gdeg e := by
  cases e with
  | T a b =>
    have h1 : (a : ℕ) < b := Fin.lt_def.mp he
    rw [gdeg_T]
    split_ifs <;> omega
  | P a b =>
    show 0 ≤ dO (some (false, a) : IdxO N M) - dO (some (true, b))
    rw [dO_f, dO_t]
    split_ifs <;> omega
  | Rp a =>
    show 0 ≤ dO (some (false, a) : IdxO N M) - dO (none : IdxO N M)
    rw [dO_f, dO_n]
    split_ifs <;> omega
  | Q a b => exact he.elim
  | Rm a => exact he.elim

/-- **Lemma A.** For a `β`-atypical weight `λ` (`β = δ_s + ε_t`), a vector of `δ`-degree `-1` and
of weight `λ - β` that is annihilated by the positive part of `g_0` is annihilated by all the
positive generators. -/
theorem lemmaA [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (P : LO odd N M → MvPolynomial (LE odd N M) K)
    (hs : IsSingFam odd lam (shiftPlus lam p q) P) (hat : AtypicalPlus odd lam p q)
    (e : Gen N M) (he : IsPos e) : Theta lam (mat K odd e) (Wof odd lam P) = 0 := by
  have hH := Hval_eq_of_atypical odd lam hp hq hat
  -- the position of a positive generator
  have key : ∀ j i : IdxO N M, (posV j : Idx (DV N M) 0) < posV i →
      (odd = false → j ≠ none ∧ i ≠ none) → ThF lam j i (Wof odd lam P) = 0 := by
    intro j i hlt hz
    have h5 := dO_anti hlt
    have hj : j ∈ Sall odd := (mem_Sall_iff odd j).mpr fun ho => (hz ho).1
    have hi : i ∈ Sall odd := (mem_Sall_iff odd i).mpr fun ho => (hz ho).2
    rcases (by omega : dO j = dO i ∨ dO j - dO i = 1 ∨ dO j - dO i = 2) with h6 | h6 | h6
    · exact ThF_deg_zero odd lam hs.sing hlt h6 hz
    · exact lemmaA_pos odd lam _ P hs hH j i hj hi h6
    · exact ThF_deg_two odd lam P j i hz h6
  cases e with
  | T a b =>
    rw [← FM_ff odd a b]
    exact key _ _ ((posV_lt_ff b a).mpr he)
      (fun _ => ⟨Option.some_ne_none _, Option.some_ne_none _⟩)
  | P a b =>
    rw [← FM_ft odd a b]
    exact key _ _ (posV_lt_tf b a) (fun _ => ⟨Option.some_ne_none _, Option.some_ne_none _⟩)
  | Rp a =>
    cases odd with
    | false =>
      have : mat K false (.Rp a : Gen N M) = 0 := rfl
      rw [this, map_zero, LinearMap.zero_apply]
    | true =>
      rw [← FM_fn a]
      exact key _ _ (posV_lt_nf a) (fun ho => Bool.noConfusion ho)
  | Q a b => exact he.elim
  | Rm a => exact he.elim

/-- The homomorphism from the Verma module to the model is injective on the vectors of
`δ`-degree at least `-1`. -/
theorem inj_Zs [CharZero K] (odd : Bool) (lam : Idx N M → K) {d : ℤ} (hd : -1 ≤ d)
    {y : VermaO odd lam} (hy : y ∈ Zs odd lam d) (h0 : vermaOToModel odd lam y = 0) : y = 0 := by
  rcases (by omega : d = -1 ∨ d = 0 ∨ 0 < d) with rfl | rfl | hpos
  · obtain ⟨P, hP⟩ := Zs_neg_one_form odd lam hy
    rw [hP, vermaOToModel_family] at h0
    have hW : Wof odd lam P = 0 := (toModelO odd lam).injective (h0.trans (map_zero _).symm)
    unfold Wof at hW
    have hz := QuO_vac_injective odd lam (dgF odd P) P (le_dgF odd P) hW
    rw [hP]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hz c, map_zero, mul_zero, zero_smul]
  · obtain ⟨r, hr⟩ := Zs_zero_form odd lam hy
    rw [hr, map_smul, vermaOToModel_hwvO, smul_toModelO] at h0
    have hz := Qu_vac_injective odd lam r
      ((toModelO odd lam).injective (h0.trans (map_zero _).symm))
    rw [hr, hz, map_zero, zero_smul]
  · exact Zs_pos odd lam hpos hy

/-- A family of weight `λ - β` annihilated by the positive part of `g_0` gives, for a
`β`-atypical weight, a primitive vector of weight `λ - β` of the Verma module. -/
theorem primitive_of_singFam [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) (P : LO odd N M → MvPolynomial (LE odd N M) K)
    (hs : IsSingFam odd lam (shiftPlus lam p q) P) (hat : AtypicalPlus odd lam p q) :
    IsPrimitiveO K odd N M (∑ c, (gen K odd c.1 * Qu K odd (P c)) • hwvO odd lam)
      ∧ HasWeightO K odd (shiftPlus lam p q)
          (∑ c, (gen K odd c.1 * Qu K odd (P c)) • hwvO odd lam) := by
  have hxZ := family_mem_Zs odd lam P
  constructor
  · intro e he
    have h1 := gen_Zs odd lam e hxZ
    have hge := gdeg_pos he
    refine inj_Zs odd lam (by omega) h1 ?_
    rw [map_smul, vermaOToModel_family, gen_smul_toModelO, lemmaA odd lam hp hq P hs hat e he,
      map_zero]
  · intro a
    have h1 : gen K odd (.T a a) • (∑ c, (gen K odd c.1 * Qu K odd (P c)) • hwvO odd lam)
        - algebraMap K (UO K odd N M) (shiftPlus lam p q a)
          • (∑ c, (gen K odd c.1 * Qu K odd (P c)) • hwvO odd lam) ∈ Zs odd lam (-1) := by
      have h2 := gen_Zs odd lam (.T a a) hxZ
      rw [gdeg_Tdiag, zero_add] at h2
      refine Submodule.sub_mem _ h2 ?_
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ _ hxZ
    have h3 := inj_Zs odd lam (le_refl _) h1 (by
      rw [map_sub, map_smul, map_smul, vermaOToModel_family, gen_smul_toModelO, algebraMap_smul,
        hs.wt a, ← map_smul, sub_self])
    exact sub_eq_zero.mp h3

/-- A non-zero family gives a non-zero homomorphism `M(λ - β) → M(λ)`. -/
theorem hom_of_singFam [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) (P : LO odd N M → MvPolynomial (LE odd N M) K)
    (hs : IsSingFam odd lam (shiftPlus lam p q) P) (hat : AtypicalPlus odd lam p q)
    (hP : P ≠ 0) :
    ∃ f : VermaO odd (shiftPlus lam p q) →ₗ[UO K odd N M] VermaO odd lam, f ≠ 0 := by
  obtain ⟨h1, h2⟩ := primitive_of_singFam odd lam hp hq P hs hat
  refine ⟨vermaLiftO odd (shiftPlus lam p q) _ h1 h2, fun h0 => ?_⟩
  have e := vermaLiftO_hwvO odd (shiftPlus lam p q) _ h1 h2
  rw [h0, LinearMap.zero_apply] at e
  have hW : Wof odd lam P = 0 := by
    have h3 := congrArg (vermaOToModel odd lam) e.symm
    rw [vermaOToModel_family, map_zero] at h3
    exact (toModelO odd lam).injective (h3.trans (map_zero _).symm)
  apply hP
  funext c
  unfold Wof at hW
  exact QuO_vac_injective odd lam (dgF odd P) P (le_dgF odd P) hW c

end OddSingularVector
