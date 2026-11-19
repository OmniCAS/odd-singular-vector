/-
The chain-sum vector spans the vectors of its weight annihilated by `n⁺`, for the roots
`δ_s - ε_t` (both series) and for the non-isotropic root `δ_s` of `osp(2M+1|2N)`.

* `chainO_minus_unique`: `β = δ_s - ε_t`. A primitive vector of weight `λ - β` and the chain-sum
  vector are both multiples of the vector `S_{-β} v_λ⁺` of Proposition 9
  (`unique_of_primitiveO`), and the chain-sum vector is not zero.
* `singFam_of_primitive_gen`: a primitive vector whose weight has `δ`-degree `-1` comes from a
  family of polynomials (`singFam_of_primitive` for an arbitrary weight).
* `chainO_zero_unique`: `β = δ_s`, `osp(2M+1|2N)`, `M ≥ 1`. Two families of the same weight are
  proportional (`singFam_unique`), and the chain-sum vector is not zero.
* `hom_zero`: `Hom(M(λ - δ_s), M(λ))` is one-dimensional.
-/
import OddSingularVector.OSP.ChainZero

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The roots `δ_s - ε_t` -/

/-- **The chain-sum vector for `β = δ_s - ε_t` spans**: for a `β`-atypical weight `λ`, every
vector of weight `λ - β` annihilated by `n⁺` is a multiple of it. -/
theorem chainO_minus_unique [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) (hat : Atypical lam p q) (w : VermaO odd lam)
    (hw : IsPrimitiveO K odd N M w) (hwt : HasWeightO K odd (shift lam p q) w) :
    ∃ c : K, w = c • (chainO odd lam (some (false, q)) p • hwvO odd lam) := by
  obtain ⟨hWt, hPr⟩ := chainO_minus odd lam hp hq
  obtain ⟨c, hc⟩ := unique_of_primitiveO odd lam hp hq hat hw hwt
  obtain ⟨c', hc'⟩ := unique_of_primitiveO odd lam hp hq hat (hPr hat) hWt
  have hc0 : c' ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc'
    exact chainO_minus_ne_zero odd lam hp hq hc'
  refine ⟨c * c'⁻¹, ?_⟩
  rw [hc', smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  exact hc

/-! ### Families for an arbitrary weight of `δ`-degree `-1` -/

/-- The sum of the `λ_a` over the `δ`'s, for the weight `λ - δ_s`. -/
theorem lamD_shiftZero (lam : Idx N M → K) {p : Idx N M} (hp : (p : ℕ) < N) :
    lamD (shiftZero lam p) = lamD lam - 1 := by
  classical
  unfold lamD shiftZero
  have e : ∀ c : Idx N M, (if (c : ℕ) < N then lam c - (if c = p then (1 : K) else 0) else 0)
      = (if (c : ℕ) < N then lam c else 0) - (if c = p then 1 else 0) := by
    intro c
    by_cases hc : (c : ℕ) < N
    · rw [ite_pos' hc, ite_pos' hc]
    · have hcp : ¬ c = p := fun h => hc (by rw [h]; exact hp)
      rw [ite_neg' hc, ite_neg' hc, ite_neg' hcp, sub_zero]
  rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ p,
    ite_pos' (Finset.mem_univ _)]

/-- A primitive vector whose weight `μ` has `δ`-degree `-1` comes from a family. -/
theorem singFam_of_primitive_gen [CharZero K] (odd : Bool) (lam mu : Idx N M → K)
    (hmu : lamD mu = lamD lam - 1) {x : VermaO odd lam}
    (hx : IsPrimitiveO K odd N M x) (hw : HasWeightO K odd mu x) :
    ∃ P : LO odd N M → MvPolynomial (LE odd N M) K,
      x = ∑ c, (gen K odd c.1 * Qu K odd (P c)) • hwvO odd lam ∧ IsSingFam odd lam mu P := by
  have hC : Cd K N M odd • x = (lamD lam - 1) • x := by
    rw [Cd_smul_of_weight odd hw, hmu]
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

/-! ### The non-isotropic root `δ_s` of `osp(2M+1|2N)` -/

/-- **Uniqueness for the non-isotropic root `β = δ_s` of `osp(2M+1|2N)`**, `M ≥ 1`: when
`2 (λ + ρ, δ_s) = (δ_s, δ_s)`, every vector of weight `λ - δ_s` annihilated by `n⁺` is a multiple
of the chain-sum vector. -/
theorem chainO_zero_unique [CharZero K] (hM : 0 < M) (lam : Idx N M → K) {p : Idx N M}
    (hp : (p : ℕ) < N) (hat : AtypicalZero lam p) (w : VermaO true lam)
    (hw : IsPrimitiveO K true N M w) (hwt : HasWeightO K true (shiftZero lam p) w) :
    ∃ c : K, w = c • (chainO true lam none p • hwvO true lam) := by
  have hN : 0 < N := by omega
  obtain ⟨hWt, hPr⟩ := chainO_zero lam hp
  have hmu := lamD_shiftZero lam hp
  obtain ⟨Py, hPy, hsy⟩ :=
    singFam_of_primitive_gen true lam (shiftZero lam p) hmu (hPr hat) hWt
  obtain ⟨Pw, hPw, hsw⟩ := singFam_of_primitive_gen true lam (shiftZero lam p) hmu hw hwt
  have hPy0 : Py ≠ 0 := by
    intro h0
    apply chainO_ne_zero_odd lam none_mem_Se_true hp
    rw [hPy, h0]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Pi.zero_apply, map_zero, mul_zero, zero_smul]
  obtain ⟨s, hs⟩ := singFam_unique hN hM hsy hsw hPy0
  refine ⟨s, ?_⟩
  rw [hPw, hs, hPy, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, mul_smul_comm, smul_assoc]

/-- **`Hom(M(λ - δ_s), M(λ))` is one-dimensional** for `osp(2M+1|2N)`, `M ≥ 1`, when
`2 (λ + ρ, δ_s) = (δ_s, δ_s)`. -/
theorem hom_zero [CharZero K] (hM : 0 < M) (lam : Idx N M → K) {p : Idx N M}
    (hp : (p : ℕ) < N) (hat : AtypicalZero lam p) :
    ∃ f : VermaO true (shiftZero lam p) →ₗ[UO K true N M] VermaO true lam, f ≠ 0 ∧
      ∀ g : VermaO true (shiftZero lam p) →ₗ[UO K true N M] VermaO true lam,
        ∃ c : K, ∀ x, g x = c • f x := by
  obtain ⟨hWt, hPr⟩ := chainO_zero lam hp
  refine ⟨vermaLiftO true (shiftZero lam p) _ (hPr hat) hWt, ?_, ?_⟩
  · intro h
    have e := vermaLiftO_hwvO true (shiftZero lam p) _ (hPr hat) hWt
    rw [h, LinearMap.zero_apply] at e
    exact chainO_ne_zero_odd lam none_mem_Se_true hp e.symm
  · intro g
    have hgP : IsPrimitiveO K true N M (g (hwvO true (shiftZero lam p))) := by
      intro x hx
      rw [← map_smul, isPrimitiveO_hwvO true _ x hx, map_zero]
    have hgW : HasWeightO K true (shiftZero lam p) (g (hwvO true (shiftZero lam p))) := by
      intro a
      rw [← map_smul, hasWeightO_hwvO true _ a, map_smul]
    obtain ⟨c, hc⟩ := chainO_zero_unique hM lam hp hat _ hgP hgW
    refine ⟨c, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have e : (Submodule.Quotient.mk a : VermaO true (shiftZero lam p))
        = a • hwvO true (shiftZero lam p) := by
      unfold hwvO
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, hc, vermaLiftO_hwvO]
    exact smul_alg_comm c a (chainO true lam none p • hwvO true lam)

end OddSingularVector
