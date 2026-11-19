/-
The Casimir argument in the model of the Borel subalgebra (II).

* `model_of_hasWeightE`, `model_of_isPrimitiveE`: a vector `u • v_λ` of the Verma module of weight
  `μ`, resp. annihilated by `n⁺`, has an image in the model with the same property.
* `ThFE_up_of_primitive`: an image annihilated by the operators of the positive generators of (II)
  is annihilated by every raising operator `F_{j,i}` (`j` before `i` in the order `posE`).
* `model_eq_zero_of_HvalE_ne`: if moreover it has weight `μ` and the Casimir scalars of `λ` and
  `μ` differ, the image is zero.
-/
import OddSingularVector.OSPE.HvalE
import OddSingularVector.OSPE.Weight

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

theorem model_of_hasWeightE (lam mu : Idx N M → K) (u : UO K false N M)
    (h : HasWeightO K false mu (u • hwvE lam)) (a : Idx N M) :
    ThetaE lam (mat K false (.T a a)) (repE lam u vac) = mu a • repE lam u vac := by
  have hm := vermaEToModel_smul_hwvE lam u
  obtain ⟨y, hy⟩ : ∃ y : VermaE lam, y = u • hwvE lam := ⟨_, rfl⟩
  rw [← hy] at hm
  have h1 : gen K false (.T a a) • y = algebraMap K (UO K false N M) (mu a) • y := by
    rw [hy]
    exact h a
  have h2 := congrArg (vermaEToModel lam) h1
  rw [map_smul, map_smul, hm, gen_smul_toModelE, algebraMap_smul,
    ← LinearEquiv.map_smul] at h2
  exact (toModelE lam).injective h2

theorem model_of_isPrimitiveE (lam : Idx N M → K) (u : UO K false N M)
    (h : IsPrimitiveE K N M (u • hwvE lam)) (e : Gen N M) (he : IsPosE e) :
    ThetaE lam (mat K false e) (repE lam u vac) = 0 := by
  have hm := vermaEToModel_smul_hwvE lam u
  obtain ⟨y, hy⟩ : ∃ y : VermaE lam, y = u • hwvE lam := ⟨_, rfl⟩
  rw [← hy] at hm
  have h1 : gen K false e • y = 0 := by
    rw [hy]
    exact h e he
  have h2 := congrArg (vermaEToModel lam) h1
  rw [map_smul, hm, gen_smul_toModelE, map_zero] at h2
  exact (toModelE lam).injective (h2.trans (map_zero _).symm)

/-- A vector of the model annihilated by the operators of the positive generators of (II) is
annihilated by every raising operator `F_{j,i}` between indices of `Sall false`. -/
theorem ThFE_up_of_primitive (lam : Idx N M → K) {W : Fock K (DVE N M) 0}
    (h : ∀ e : Gen N M, IsPosE e → ThetaE lam (mat K false e) W = 0) {j i : IdxO N M}
    (hj : j ∈ Sall false) (hi : i ∈ Sall false) (hlt : posE j < posE i) :
    ThFE lam j i W = 0 := by
  unfold ThFE
  rcases j with _ | ⟨_ | _, b⟩
  · exact absurd rfl ((mem_Sall_iff false _).mp hj rfl)
  all_goals rcases i with _ | ⟨_ | _, a⟩
  · exact absurd rfl ((mem_Sall_iff false _).mp hi rfl)
  · rw [FM_ff false b a]
    exact h (.T b a) hlt
  · rw [FM_ft false b a]
    exact h (.P b a) trivial
  · exact absurd rfl ((mem_Sall_iff false _).mp hi rfl)
  · exact absurd hlt (hvE_not_lt_tf b a)
  · rw [FM_tt false b a, map_smul, LinearMap.smul_apply, h (.T a b) ((hvE_lt_tt b a).mp hlt),
      smul_zero]

/-- **The Casimir argument in the model.** -/
theorem model_eq_zero_of_HvalE_ne (lam mu : Idx N M → K) (u : UO K false N M)
    (hw : IsPrimitiveE K N M (u • hwvE lam)) (hwt : HasWeightO K false mu (u • hwvE lam))
    (hne : HvalE (Sall false) (hatv lam) ≠ HvalE (Sall false) (hatv mu)) :
    repE lam u vac = 0 := by
  have hdiag := model_of_hasWeightE lam mu u hwt
  have hprim := model_of_isPrimitiveE lam u hw
  set W := repE lam u vac with hW
  have h1 := CasE_repE lam u
  rw [← hW] at h1
  have h2 := CasE_apply lam (Sall false) W (hatv mu) (ThFE_diag_of_weight lam mu W hdiag)
  have h3 : ∑ i ∈ Sall false, ∑ j ∈ Sall false, (if posE j < posE i then
      sgp K j • ThFE lam i j (ThFE lam j i W) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    split_ifs with hlt
    · rw [ThFE_up_of_primitive lam hprim hj hi hlt, map_zero, smul_zero]
    · rfl
  rw [h3, smul_zero, add_zero, h1] at h2
  have h4 : (HvalE (Sall false) (hatv lam) - HvalE (Sall false) (hatv mu)) • W = 0 := by
    rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h4 with h5 | h5
  · exact absurd (sub_eq_zero.mp h5) hne
  · exact h5

end OddSingularVector
