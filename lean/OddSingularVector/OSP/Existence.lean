/-
Proposition 9, existence: for `osp` the vector `S_{-β} v` is not zero.

The restriction `Phi` is a homomorphism of `U(gl(N|M))`-modules from the model of `osp`, regarded
as a module over `U(gl(N|M))` through the generators `T a b`, to the model of `gl(N|M)`
(`PhiL`); it sends the vacuum to the vacuum. The formula `SO` is the image of the formula `S` of
`gl(N|M)`, so `Phi (SO vac) = S vac`, which is not zero (`Model/Rep.lean`).
-/
import OddSingularVector.OSP.Intertwine

namespace OddSingularVector

universe u

variable {K : Type u} [Field K] {N M : ℕ}

attribute [local instance] stdParity

/-- The restriction, between the modules. -/
noncomputable def PhiK (odd : Bool) (lam : Idx N M → K) :
    ResO odd (ModelO odd lam) →ₗ[K] Model lam :=
  (toModel lam).toLinearMap ∘ₗ Phi ∘ₗ (toModelO odd lam).symm.toLinearMap
    ∘ₗ (toRes K odd).symm.toLinearMap

theorem PhiK_apply (odd : Bool) (lam : Idx N M → K) (u : Fock K (DV N M) 0) :
    PhiK odd lam (toRes K odd (toModelO odd lam u)) = toModel lam (Phi u) := by
  unfold PhiK
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem PhiK_smul (odd : Bool) (lam : Idx N M → K) (x : U K N M) :
    ∀ v : ResO odd (ModelO odd lam), PhiK odd lam (x • v) = x • PhiK odd lam v := by
  induction x using U_induction with
  | h0 c =>
    intro v
    rw [algebraMap_smul, algebraMap_smul, map_smul]
  | h1 a b =>
    intro v
    obtain ⟨w, rfl⟩ := (toRes K odd).surjective v
    obtain ⟨u, rfl⟩ := (toModelO odd lam).surjective w
    rw [E_smul_toRes, gen_smul_toModelO, PhiK_apply, PhiK_apply, Phi_T, E_smul_toModel]
  | hmul x y hx hy =>
    intro v
    rw [mul_smul, hx, hy, mul_smul]
  | hadd x y hx hy =>
    intro v
    rw [add_smul, map_add, hx, hy, add_smul]

/-- **The restriction is a homomorphism of `U(gl(N|M))`-modules.** -/
noncomputable def PhiL (odd : Bool) (lam : Idx N M → K) :
    ResO odd (ModelO odd lam) →ₗ[U K N M] Model lam :=
  { PhiK odd lam with map_smul' := fun x v => PhiK_smul odd lam x v }

theorem PhiL_apply (odd : Bool) (lam : Idx N M → K) (u : Fock K (DV N M) 0) :
    PhiL odd lam (toRes K odd (toModelO odd lam u)) = toModel lam (Phi u) :=
  PhiK_apply odd lam u

/-- The vector `S_{-β} v` is not zero in the model of `osp`. -/
theorem SO_smul_vacO_ne_zero (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hpq : (p : ℕ) < q) : SO odd lam p q • toModelO odd lam vac ≠ 0 := by
  intro h
  have e : PhiL odd lam (S lam p q • toRes K odd (toModelO odd lam vac))
      = S lam p q • toModel lam vac := by
    rw [map_smul, PhiL_apply, Phi_vac]
  rw [smul_toRes, glToOsp_S, h, map_zero, map_zero] at e
  exact S_smul_vacM_ne_zero lam hpq e.symm

/-- **Proposition 9, the vector is not zero** (for every field and every weight). -/
theorem SO_smul_hwvO_ne_zero' (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hpq : (p : ℕ) < q) : SO odd lam p q • hwvO odd lam ≠ 0 := by
  intro h
  have e : vermaOToModel odd lam (SO odd lam p q • hwvO odd lam)
      = SO odd lam p q • toModelO odd lam vac := by
    rw [map_smul, vermaOToModel_hwvO]
  rw [h, map_zero] at e
  exact SO_smul_vacO_ne_zero odd lam hpq e.symm

end OddSingularVector
