/-
Transport of the Verma modules of the second Borel subalgebra of `gl(m|n)` (`Defs/GLSecond.lean`)
along `phiGl2 K m n : U(gl(m|n)) → U(gl(n|m))` (`GlSecond/Iso.lean`).

For `λ' ∘ σ = λ` (`σ = finAddFlip`), `x ∈ vermaIdeal2 λ ↔ φ(x) ∈ vermaIdeal λ'`
(`mem_vermaIdeal2_iff_Gl2`): `φ` maps the generators `E_{i,j}`, `place2 i < place2 j`, to the `E_{i',j'}`,
`i' < j'`, and `E_{i,i} - λ_i` to `E_{σ i, σ i} - λ'_{σ i}`; `φ⁻¹ = phiGl2 K n m` does the converse.
This gives the injective semilinear map `vermaMapGl2 : M_2(λ) → M(λ')`, `u v ↦ φ(u) v'`, which sends
`v_λ⁺` to `v_{λ'}⁺`, and primitive vectors and weights (`μ' ∘ σ = μ`) correspond.

The homomorphisms of Verma modules `M_2(μ) → M_2(λ)` are given by the primitive vectors of weight `μ`
(`homVerma2_eq_of_span_Gl2`, `homVerma2_eq_zero_Gl2`).
-/
import OddSingularVector.GlSecond.Iso

namespace OddSingularVector

universe u v

variable {K : Type u} [Field K] {m n : ℕ}

/-! ### The highest weight vector of `Verma2` -/

section Hwv

theorem smul_hwv2_Gl2 (lam : Idx m n → K) (x : U K m n) :
    x • hwv2 lam = Submodule.Quotient.mk x := by
  unfold hwv2
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

theorem isPrimitive2_hwv2_Gl2 (lam : Idx m n → K) : IsPrimitive2 K m n (hwv2 lam) := by
  intro i j h
  rw [smul_hwv2_Gl2, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨i, j, h, rfl⟩)

theorem hasWeight_hwv2_Gl2 (lam : Idx m n → K) : HasWeight K lam (hwv2 lam) := by
  intro i
  rw [smul_hwv2_Gl2, smul_hwv2_Gl2, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)

end Hwv

/-! ### Homomorphisms of Verma modules -/

section Hom

/-- The homomorphism from `Verma2 μ` determined by a primitive vector of weight `μ`. -/
noncomputable def vermaLift2Gl2 {W : Type v} [AddCommGroup W] [Module (U K m n) W]
    (mu : Idx m n → K) (y : W) (hy : IsPrimitive2 K m n y) (hw : HasWeight K mu y) :
    Verma2 mu →ₗ[U K m n] W :=
  (vermaIdeal2 mu).liftQ (LinearMap.toSpanSingleton (U K m n) W y) (by
    unfold vermaIdeal2
    rw [Submodule.span_le]
    rintro x (⟨i, j, hij, rfl⟩ | ⟨a, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hy i j hij
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
        sub_eq_zero]
      exact hw a)

theorem vermaLift2Gl2_hwv2 {W : Type v} [AddCommGroup W] [Module (U K m n) W]
    (mu : Idx m n → K) (y : W) (hy : IsPrimitive2 K m n y) (hw : HasWeight K mu y) :
    vermaLift2Gl2 mu y hy hw (hwv2 mu) = y := by
  unfold vermaLift2Gl2 hwv2
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

theorem isPrimitive2_hom_hwv2_Gl2 {W : Type v} [AddCommGroup W] [Module (U K m n) W]
    (mu : Idx m n → K) (g : Verma2 mu →ₗ[U K m n] W) : IsPrimitive2 K m n (g (hwv2 mu)) := by
  intro i j h
  rw [← map_smul, isPrimitive2_hwv2_Gl2 mu i j h, map_zero]

theorem hasWeight_hom_hwv2_Gl2 {W : Type v} [AddCommGroup W] [Module (U K m n) W]
    (mu : Idx m n → K) (g : Verma2 mu →ₗ[U K m n] W) : HasWeight K mu (g (hwv2 mu)) := by
  intro i
  rw [← map_smul, hasWeight_hwv2_Gl2 mu i, map_smul]

/-- `Hom(M_2(μ), M_2(λ))` is one-dimensional when a non-zero primitive vector `y` of weight `μ`
spans the primitive vectors of weight `μ`. -/
theorem homVerma2_eq_of_span_Gl2 (lam mu : Idx m n → K) {y : Verma2 lam}
    (hyP : IsPrimitive2 K m n y) (hyW : HasWeight K mu y) (hy0 : y ≠ 0)
    (hspan : ∀ w : Verma2 lam, IsPrimitive2 K m n w → HasWeight K mu w →
      ∃ c : K, w = algebraMap K (U K m n) c • y) :
    ∃ f : Verma2 mu →ₗ[U K m n] Verma2 lam, f ≠ 0 ∧
      ∀ g : Verma2 mu →ₗ[U K m n] Verma2 lam,
        ∃ c : K, ∀ x, g x = algebraMap K (U K m n) c • f x := by
  refine ⟨vermaLift2Gl2 mu y hyP hyW, ?_, ?_⟩
  · intro h
    have e := vermaLift2Gl2_hwv2 mu y hyP hyW
    rw [h, LinearMap.zero_apply] at e
    exact hy0 e.symm
  · intro g
    obtain ⟨c, hc⟩ := hspan _ (isPrimitive2_hom_hwv2_Gl2 mu g) (hasWeight_hom_hwv2_Gl2 mu g)
    refine ⟨c, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← smul_hwv2_Gl2, map_smul, map_smul, hc, vermaLift2Gl2_hwv2, ← mul_smul, ← mul_smul,
      Algebra.commutes]

/-- A homomorphism `M_2(μ) → M_2(λ)` is zero when there is no non-zero primitive vector of
weight `μ`. -/
theorem homVerma2_eq_zero_Gl2 (lam mu : Idx m n → K)
    (h : ∀ w : Verma2 lam, IsPrimitive2 K m n w → HasWeight K mu w → w = 0)
    (f : Verma2 mu →ₗ[U K m n] Verma2 lam) : f = 0 := by
  have hf : f (hwv2 mu) = 0 :=
    h _ (isPrimitive2_hom_hwv2_Gl2 mu f) (hasWeight_hom_hwv2_Gl2 mu f)
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← smul_hwv2_Gl2, map_smul, hf, smul_zero, LinearMap.zero_apply]

end Hom

/-! ### The left ideals -/

section Ideal

variable (m n) in
/-- `phiGl2 K m n` as a semilinear map of `U K m n` (over itself) to `U K n m`. -/
noncomputable def phiSlGl2 : U K m n →ₛₗ[(phiGl2 K m n).toRingHom] U K n m where
  toFun := phiGl2 K m n
  map_add' := map_add (phiGl2 K m n)
  map_smul' r x := map_mul (phiGl2 K m n) r x

theorem phiSlGl2_apply (x : U K m n) : phiSlGl2 m n x = phiGl2 K m n x := rfl

variable {lam : Idx m n → K} {lam' : Idx n m → K}

theorem vermaIdeal2_le_comap_Gl2 (hl : ∀ i, lam' (finAddFlip i) = lam i) :
    vermaIdeal2 lam ≤ (vermaIdeal lam').comap (phiSlGl2 m n) := by
  conv_lhs => unfold vermaIdeal2
  rw [Submodule.span_le]
  rintro x (⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩)
  · rw [SetLike.mem_coe, Submodule.mem_comap, phiSlGl2_apply, phiGl2_E]
    refine Submodule.subset_span (Or.inl ⟨_, _, ?_, rfl⟩)
    rw [Fin.lt_def, ← place2_eq_Gl2, ← place2_eq_Gl2]
    exact hij
  · rw [SetLike.mem_coe, Submodule.mem_comap, phiSlGl2_apply, map_sub, phiGl2_E,
      AlgHom.commutes, ← hl i]
    exact Submodule.subset_span (Or.inr ⟨_, rfl⟩)

theorem vermaIdeal_le_comap_Gl2 (hl : ∀ i, lam' (finAddFlip i) = lam i) :
    vermaIdeal lam' ≤ (vermaIdeal2 lam).comap (phiSlGl2 n m) := by
  conv_lhs => unfold vermaIdeal
  rw [Submodule.span_le]
  rintro x (⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩)
  · rw [SetLike.mem_coe, Submodule.mem_comap, phiSlGl2_apply, phiGl2_E]
    refine Submodule.subset_span (Or.inl ⟨_, _, ?_, rfl⟩)
    rw [place2_eq_Gl2, place2_eq_Gl2, finAddFlip_finAddFlip_Gl2, finAddFlip_finAddFlip_Gl2]
    exact hij
  · have e : lam' i = lam (finAddFlip i) := by rw [← hl, finAddFlip_finAddFlip_Gl2]
    rw [SetLike.mem_coe, Submodule.mem_comap, phiSlGl2_apply, map_sub, phiGl2_E,
      AlgHom.commutes, e]
    exact Submodule.subset_span (Or.inr ⟨_, rfl⟩)

/-- **The left ideals correspond.** -/
theorem mem_vermaIdeal2_iff_Gl2 (hl : ∀ i, lam' (finAddFlip i) = lam i) (x : U K m n) :
    x ∈ vermaIdeal2 lam ↔ phiGl2 K m n x ∈ vermaIdeal lam' := by
  constructor
  · intro h
    exact vermaIdeal2_le_comap_Gl2 hl h
  · intro h
    have h' := vermaIdeal_le_comap_Gl2 hl h
    rwa [Submodule.mem_comap, phiSlGl2_apply, phiGl2_phiGl2] at h'

end Ideal

/-! ### The transport of Verma modules -/

section Map

variable {lam : Idx m n → K} {lam' : Idx n m → K} (hl : ∀ i, lam' (finAddFlip i) = lam i)

/-- **The transport `M_2(λ) → M(λ')`**, `u v_λ⁺ ↦ φ(u) v_{λ'}⁺`, for `λ' ∘ σ = λ`. -/
noncomputable def vermaMapGl2 : Verma2 lam →ₛₗ[(phiGl2 K m n).toRingHom] Verma lam' :=
  Submodule.mapQ _ _ (phiSlGl2 m n) (vermaIdeal2_le_comap_Gl2 hl)

theorem vermaMapGl2_mk (u : U K m n) :
    vermaMapGl2 hl (Submodule.Quotient.mk u) = Submodule.Quotient.mk (phiGl2 K m n u) := rfl

theorem vermaMapGl2_smul (u : U K m n) (x : Verma2 lam) :
    vermaMapGl2 hl (u • x) = phiGl2 K m n u • vermaMapGl2 hl x :=
  LinearMap.map_smulₛₗ _ _ _

theorem vermaMapGl2_hwv2 : vermaMapGl2 hl (hwv2 lam) = hwv lam' := by
  unfold hwv2 hwv
  rw [vermaMapGl2_mk, map_one]

theorem vermaMapGl2_injective : Function.Injective (vermaMapGl2 hl) := by
  intro x y h
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [vermaMapGl2_mk, vermaMapGl2_mk, Submodule.Quotient.eq, ← map_sub] at h
  rw [Submodule.Quotient.eq, mem_vermaIdeal2_iff_Gl2 hl]
  exact h

theorem vermaMapGl2_eq_zero_iff (x : Verma2 lam) : vermaMapGl2 hl x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply vermaMapGl2_injective hl
    rw [h, map_zero]
  · rintro rfl
    exact map_zero _

theorem isPrimitive2_of_map_Gl2 {x : Verma2 lam}
    (h : IsPrimitive K n m (vermaMapGl2 hl x)) : IsPrimitive2 K m n x := by
  intro i j hij
  apply vermaMapGl2_injective hl
  rw [vermaMapGl2_smul, map_zero, phiGl2_E]
  refine h _ _ ?_
  rw [Fin.lt_def, ← place2_eq_Gl2, ← place2_eq_Gl2]
  exact hij

theorem isPrimitive_map_Gl2 {x : Verma2 lam} (h : IsPrimitive2 K m n x) :
    IsPrimitive K n m (vermaMapGl2 hl x) := by
  intro i j hij
  have e : E K i j = phiGl2 K m n (E K (finAddFlip i) (finAddFlip j)) := by
    rw [phiGl2_E, finAddFlip_finAddFlip_Gl2, finAddFlip_finAddFlip_Gl2]
  rw [e, ← vermaMapGl2_smul]
  refine (vermaMapGl2_eq_zero_iff hl _).mpr (h _ _ ?_)
  rw [place2_eq_Gl2, place2_eq_Gl2, finAddFlip_finAddFlip_Gl2, finAddFlip_finAddFlip_Gl2]
  exact hij

theorem hasWeight_of_map_Gl2 {mu : Idx m n → K} {mu' : Idx n m → K}
    (hmu : ∀ i, mu' (finAddFlip i) = mu i) {x : Verma2 lam}
    (h : HasWeight K mu' (vermaMapGl2 hl x)) : HasWeight K mu x := by
  intro i
  apply vermaMapGl2_injective hl
  rw [vermaMapGl2_smul, vermaMapGl2_smul, phiGl2_E, AlgHom.commutes, ← hmu i]
  exact h _

theorem hasWeight_map_Gl2 {mu : Idx m n → K} {mu' : Idx n m → K}
    (hmu : ∀ i, mu' (finAddFlip i) = mu i) {x : Verma2 lam} (h : HasWeight K mu x) :
    HasWeight K mu' (vermaMapGl2 hl x) := by
  intro i
  have e : E K i i = phiGl2 K m n (E K (finAddFlip i) (finAddFlip i)) := by
    rw [phiGl2_E, finAddFlip_finAddFlip_Gl2]
  have e' : mu' i = mu (finAddFlip i) := by rw [← hmu, finAddFlip_finAddFlip_Gl2]
  rw [e, ← vermaMapGl2_smul, h, vermaMapGl2_smul, AlgHom.commutes, e']

end Map

end OddSingularVector
