/-
Off the hyperplane `2 (λ + ρ, β) = (β, β)` there is no singular vector of weight `λ - β`, for the
Borel subalgebra (II) and `β = ε_p ± δ_q`.

A vector of weight `λ - β` has `ε`-degree `-1` (`lamDE_shiftPlus`, `lamDE_shift`), so it is a
family `∑_c f_c Qu(p_c) v` (`verma_deg_neg_oneE`) and the map to the model is injective on it
(`inj_ZsE`); its image is zero when the Casimir scalars of `λ` and `λ - β` differ
(`model_eq_zero_of_HvalE_ne`), and they differ by `4` times the left-hand side of the hyperplane
equation (`HvalE_shiftPlus`, `HvalE_shift`). Homomorphisms are determined by the image of the highest
weight vector.
-/
import OddSingularVector.OSPE.Inj
import OddSingularVector.OSPE.OffModel

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-- A primitive vector of `ε`-degree `-1` vanishes when the Casimir scalars of `λ` and of its
weight differ. -/
theorem eq_zero_of_HvalE_ne [CharZero K] (lam mu : Idx N M → K)
    (hmu : lamDE mu = lamDE lam - 1) {w : VermaE lam} (hw : IsPrimitiveE K N M w)
    (hwt : HasWeightO K false mu w)
    (hne : HvalE (Sall false) (hatv lam) ≠ HvalE (Sall false) (hatv mu)) : w = 0 := by
  have hC : CdE K N M • w = (lamDE lam - 1) • w := by
    rw [CdE_smul_of_weight hwt, hmu]
  obtain ⟨P, hP⟩ := verma_deg_neg_oneE lam hC
  have hZ : w ∈ ZsE lam (-1) := by
    rw [hP]
    exact family_mem_ZsE lam P
  obtain ⟨u, hu⟩ : ∃ u : UO K false N M, w = u • hwvE lam := by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    refine ⟨u, ?_⟩
    unfold hwvE
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [hu] at hw hwt hZ ⊢
  refine inj_ZsE lam (le_refl _) hZ ?_
  rw [vermaEToModel_smul_hwvE, model_eq_zero_of_HvalE_ne lam mu u hw hwt hne, map_zero]

theorem HvalE_ne_of_mul [CharZero K] {a b c : K} (h : a - b = 4 * c) (hc : c ≠ 0) : a ≠ b := by
  intro e
  rw [e, sub_self] at h
  have h4 : (4 : K) ≠ 0 := by norm_num
  exact hc ((mul_eq_zero.mp h.symm).resolve_left h4)

/-- **Off the hyperplane there is no singular vector of weight `λ - (ε_p + δ_q)`.** -/
theorem primitiveE_eq_zero_plus [CharZero K] (lam : Idx N M → K) {e d : Idx N M}
    (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N) (hat : ¬ AtypicalPlusE lam e d)
    {w : VermaE lam} (hw : IsPrimitiveE K N M w)
    (hwt : HasWeightO K false (shiftPlus lam d e) w) : w = 0 :=
  eq_zero_of_HvalE_ne lam _ (lamDE_shiftPlus lam hd he) hw hwt
    (HvalE_ne_of_mul (HvalE_shiftPlus lam he hd) hat)

/-- **Off the hyperplane there is no singular vector of weight `λ - (ε_p - δ_q)`.** -/
theorem primitiveE_eq_zero_minus [CharZero K] (lam : Idx N M → K) {e d : Idx N M}
    (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N) (hat : ¬ AtypicalMinusE lam e d)
    {w : VermaE lam} (hw : IsPrimitiveE K N M w)
    (hwt : HasWeightO K false (shift lam e d) w) : w = 0 :=
  eq_zero_of_HvalE_ne lam _ (lamDE_shift lam hd he) hw hwt
    (HvalE_ne_of_mul (HvalE_shift lam he hd) hat)

/-- A homomorphism `M(μ) → M(λ)` of (II) is zero when every primitive vector of weight `μ` of
`M(λ)` is zero. -/
theorem homE_eq_zero_of_primitive (lam mu : Idx N M → K)
    (h : ∀ w : VermaE lam, IsPrimitiveE K N M w → HasWeightO K false mu w → w = 0)
    (f : VermaE mu →ₗ[UO K false N M] VermaE lam) : f = 0 := by
  have hgP : IsPrimitiveE K N M (f (hwvE mu)) := by
    intro x hx
    rw [← map_smul, isPrimitiveE_hwvE mu x hx, map_zero]
  have hgW : HasWeightO K false mu (f (hwvE mu)) := by
    intro a
    rw [← map_smul, hasWeightO_hwvE mu a, map_smul]
  have h0 := h _ hgP hgW
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have e : (Submodule.Quotient.mk a : VermaE mu) = a • hwvE mu := by
    unfold hwvE
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [e, map_smul, h0, smul_zero, LinearMap.zero_apply]

end OddSingularVector
