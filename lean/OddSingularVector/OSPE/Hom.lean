/-
Homomorphisms of Verma modules for the Borel subalgebra (II).

* `vermaLiftE`: the homomorphism `M(μ) → W` determined by a vector of weight `μ` annihilated by the
  positive generators of (II).
* `homE_eq_of_span`: if a non-zero primitive vector `y` of weight `μ` spans the primitive vectors of
  weight `μ` of `M(λ)`, then `Hom(M(μ), M(λ))` is one-dimensional.
-/
import OddSingularVector.OSPE.Weight
import OddSingularVector.OSP.Prop9

namespace OddSingularVector

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-- The homomorphism from the Verma module of (II) determined by a vector of weight `μ`
annihilated by the positive generators. -/
noncomputable def vermaLiftE {W : Type u} [AddCommGroup W] [Module (UO K false N M) W]
    (mu : Idx N M → K) (v : W) (hv : IsPrimitiveE K N M v) (hw : HasWeightO K false mu v) :
    VermaE mu →ₗ[UO K false N M] W :=
  (vermaIdealE mu).liftQ (LinearMap.toSpanSingleton (UO K false N M) W v) (by
    unfold vermaIdealE
    rw [Submodule.span_le]
    rintro x (⟨g, hg, rfl⟩ | ⟨a, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hv g hg
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
        sub_eq_zero]
      exact hw a)

theorem vermaLiftE_hwvE {W : Type u} [AddCommGroup W] [Module (UO K false N M) W]
    (mu : Idx N M → K) (v : W) (hv : IsPrimitiveE K N M v) (hw : HasWeightO K false mu v) :
    vermaLiftE mu v hv hw (hwvE mu) = v := by
  unfold vermaLiftE hwvE
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-- **`Hom(M(μ), M(λ))` is one-dimensional** when a non-zero primitive vector of weight `μ` spans
the primitive vectors of weight `μ`. -/
theorem homE_eq_of_span (lam mu : Idx N M → K) {y : VermaE lam} (hyP : IsPrimitiveE K N M y)
    (hyW : HasWeightO K false mu y) (hy0 : y ≠ 0)
    (hspan : ∀ w : VermaE lam, IsPrimitiveE K N M w → HasWeightO K false mu w →
      ∃ c : K, w = c • y) :
    ∃ f : VermaE mu →ₗ[UO K false N M] VermaE lam, f ≠ 0 ∧
      ∀ g : VermaE mu →ₗ[UO K false N M] VermaE lam, ∃ c : K, ∀ x, g x = c • f x := by
  refine ⟨vermaLiftE mu y hyP hyW, ?_, ?_⟩
  · intro h
    have e := vermaLiftE_hwvE mu y hyP hyW
    rw [h, LinearMap.zero_apply] at e
    exact hy0 e.symm
  · intro g
    have hgP : IsPrimitiveE K N M (g (hwvE mu)) := by
      intro x hx
      rw [← map_smul, isPrimitiveE_hwvE mu x hx, map_zero]
    have hgW : HasWeightO K false mu (g (hwvE mu)) := by
      intro a
      rw [← map_smul, hasWeightO_hwvE mu a, map_smul]
    obtain ⟨c, hc⟩ := hspan _ hgP hgW
    refine ⟨c, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have e : (Submodule.Quotient.mk a : VermaE mu) = a • hwvE mu := by
      unfold hwvE
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, hc, vermaLiftE_hwvE]
    exact smul_alg_comm c a y

end OddSingularVector
