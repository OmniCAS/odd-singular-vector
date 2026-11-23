/-
The Fock model of `F(4)` for the Borel subalgebra of row (ii) (`Defs/F4ii.lean`): the adjoint representation
embeds `F(4)` in `gl(24|16)`, and the Fock model of `gl` (`Model/`) restricts to a module over `UF4 K`
(`[CharZero K]`). This is `F4/Model.lean` with the positions of row (ii); the structure constants `bcF`,
`adF`, the relation lemma `relF_image` and the super Jacobi identity `adF_bracket` are those of `F4/`.

* Positions (`posFii`): the basis ordered by decreasing (ii)-height (`F4ii/Struct.lean`), on the new
  dimension `DimFii` with its own parity sequence (`f4iiParity`, `pr_posFii`). Then `adF K x` is strictly
  upper triangular for the positive generators of row (ii) (`adF_upperFii`), diagonal for `cartF i`
  (`adF_cartFii`), and strictly lower triangular for the lowering generators (`adF_lowerFii`).
* `ThetaFii` sends a matrix to an operator on the Fock space of `gl`; super brackets of homogeneous
  matrices go to super brackets of operators (`ThetaFii_bracket`), hence
  `repFii λ : UF4 K →ₐ[K] Op` with `repFii λ (genF K x) = ThetaFii λ (adF K x)`.
* The highest weight of the model of `gl` sits at the positions of `Rp 0`, `Rp 1`, `Rp 2` and `E`, whose
  weights `ε_1`, `ε_2`, `ε_3`, `δ` are linearly independent (`LamFii`), so that `cartF i` acts on the vacuum
  by `λ i`. The vacuum is primitive for row (ii) (`isPrimitiveFii_vac`) of weight `λ`
  (`hasWeightF_vacFii`), hence `vermaFiiToModel`.
* The lowering generators of row (ii) act independently of `λ` (`repFii_low_indep`).
-/
import OddSingularVector.F4ii.Struct
import OddSingularVector.F4.Jacobi
import OddSingularVector.F4.Rel
import OddSingularVector.Model.Degree

namespace OddSingularVector

open Finset

universe u

/-! ### Positions -/

/-- The number of positions, the dimension of `F(4)`. A new `def` (not `DimF`), so that its parity
sequence, through the positions of row (ii), is its own. -/
def DimFii : ℕ := 40

theorem DimFii_eq : DimFii = 40 := rfl

/-- The parity sequence: the position of a basis element has its parity. -/
instance (priority := high) f4iiParity : Parity DimFii 0 := ⟨fun i => gparF (genAtFii (i : ℕ))⟩

/-- The position of a basis element for row (ii). -/
def posFii (x : GenF) : Idx DimFii 0 := ⟨posNFii x, posNFii_lt x⟩

theorem posFii_val (x : GenF) : ((posFii x : Idx DimFii 0) : ℕ) = posNFii x := rfl

theorem posFii_injective : Function.Injective posFii := fun _ _ h =>
  posNFii_injective (congrArg (fun i : Idx DimFii 0 => (i : ℕ)) h)

/-- `posFii` is a bijection onto the positions. -/
theorem posFii_bijective : Function.Bijective posFii :=
  ⟨posFii_injective, fun i => ⟨genAtFii i, Fin.ext (posNFii_genAtFii i.isLt)⟩⟩

/-- The parity of the position of `x` is the parity of `x`. -/
theorem pr_posFii (x : GenF) : pr (posFii x) = gparF x := by
  show gparF (genAtFii (posNFii x)) = gparF x
  rw [genAtFii_posNFii]

section Field

variable {K : Type u} [Field K]

/-- The matrices of the positive generators of row (ii) are strictly upper triangular. -/
theorem adF_upperFii {x : GenF} (hx : IsPosFii x) {w u : GenF} (h : adF K x w u ≠ 0) :
    posFii w < posFii u :=
  Fin.lt_def.mpr (bcF_upperFii hx fun h' => h (by rw [adF_apply, h', Rat.cast_zero]))

/-- The matrices of the lowering generators of row (ii) are strictly lower triangular. -/
theorem adF_lowerFii {x : GenF} (hx : IsLowFii x) {w u : GenF} (h : adF K x w u ≠ 0) :
    posFii u < posFii w :=
  Fin.lt_def.mpr (bcF_lowerFii hx fun h' => h (by rw [adF_apply, h', Rat.cast_zero]))

/-- The matrices of the Cartan elements are diagonal, with the weights as entries. -/
theorem adF_cartFii [CharZero K] (i : Fin 4) (w u : GenF) :
    adF K (cartF i) w u = if w = u then wtStF K i u else 0 :=
  bcF_cart i u w

/-! ### From matrices to operators -/

/-- The highest weight of the model of `gl`: at the positions of `Rp 0`, `Rp 1`, `Rp 2`, `E`
(weights `ε_1`, `ε_2`, `ε_3`, `δ`, i.e. `(1, 0, 0, 0)`, `(0, 1, 0, 0)`, `(0, 0, 1, 0)`,
`(0, 0, 0, 2)`). -/
def LamFii (lam : Fin 4 → K) (p : Idx DimFii 0) : K :=
  (if p = posFii (.G (.Rp 0)) then lam 0 else 0)
    + (if p = posFii (.G (.Rp 1)) then lam 1 else 0)
    + (if p = posFii (.G (.Rp 2)) then lam 2 else 0)
    + (if p = posFii .E then lam 3 / 2 else 0)

/-- The operator of the matrix unit `E_{w,u}` of `gl`. -/
noncomputable def rhoOpFii (lam : Fin 4 → K) (w u : GenF) : Op K DimFii 0 :=
  rho (LamFii lam) (posFii w) (posFii u)

/-- The parity of the matrix unit `E_{w,u}`. -/
def pvFii (w u : GenF) : Bool := pv ((posFii w, posFii u) : Var DimFii 0)

theorem pvFii_eq (w u : GenF) : pvFii w u = xor (gparF w) (gparF u) := by
  unfold pvFii pv
  rw [pr_posFii, pr_posFii]

theorem rhoOpFii_rel (lam : Fin 4 → K) (i j k l : GenF) :
    rhoOpFii lam i j * rhoOpFii lam k l - sg K (pvFii i j) (pvFii k l) • (rhoOpFii lam k l * rhoOpFii lam i j)
      = (if j = k then rhoOpFii lam i l else 0)
        - sg K (pvFii i j) (pvFii k l) • (if l = i then rhoOpFii lam k j else 0) := by
  have h := rho_rel' (LamFii lam) (posFii i) (posFii j) (posFii k) (posFii l)
  simp only [posFii_injective.eq_iff] at h
  exact h

/-- The operator of a matrix: `X ↦ ∑ X w u • E_{w,u}`. -/
noncomputable def ThetaFii (lam : Fin 4 → K) : Matrix GenF GenF K →ₗ[K] Op K DimFii 0 where
  toFun X := ∑ w, ∑ u, X w u • rhoOpFii lam w u
  map_add' X Y := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem ThetaFii_apply (lam : Fin 4 → K) (X : Matrix GenF GenF K) :
    ThetaFii lam X = ∑ w, ∑ u, X w u • rhoOpFii lam w u := rfl

theorem ThetaFii_single (lam : Fin 4 → K) (i j : GenF) (c : K) :
    ThetaFii lam (Matrix.single i j c) = c • rhoOpFii lam i j := by
  rw [ThetaFii_apply, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · rw [Matrix.single_apply_same]
  · intro b _ hb
    rw [Matrix.single_apply, ite_eq_right (fun h => hb h.2.symm), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero (fun j' _ => ?_)
    rw [Matrix.single_apply, ite_eq_right (fun h => hb h.1.symm), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem ThetaFii_bracket_single (lam : Fin 4 → K) (p q : Bool) (i j k l : GenF) (a b : K)
    (ha : a ≠ 0 → pvFii i j = p) (hb : b ≠ 0 → pvFii k l = q) :
    ThetaFii lam (Matrix.single i j a) * ThetaFii lam (Matrix.single k l b)
        - sg K p q • (ThetaFii lam (Matrix.single k l b) * ThetaFii lam (Matrix.single i j a))
      = ThetaFii lam (Matrix.single i j a * Matrix.single k l b
          - sg K p q • (Matrix.single k l b * Matrix.single i j a)) := by
  by_cases ha0 : a = 0
  · subst ha0
    simp
  by_cases hb0 : b = 0
  · subst hb0
    simp
  have e1 : Matrix.single i j a * Matrix.single k l b
      = if j = k then Matrix.single i l (a * b) else 0 := by
    split_ifs with h
    · subst h
      rw [Matrix.single_mul_single_same]
    · exact Matrix.single_mul_single_of_ne (c := a) i j k h b
  have e2 : Matrix.single k l b * Matrix.single i j a
      = if l = i then Matrix.single k j (b * a) else 0 := by
    split_ifs with h
    · subst h
      rw [Matrix.single_mul_single_same]
    · exact Matrix.single_mul_single_of_ne (c := b) k l i h a
  have h := rhoOpFii_rel lam i j k l
  rw [ha ha0, hb hb0] at h
  rw [e1, e2, map_sub, map_smul, apply_ite (ThetaFii lam), apply_ite (ThetaFii lam), map_zero]
  simp only [ThetaFii_single, smul_mul_smul_comm]
  have h' := congrArg (fun T : Op K DimFii 0 => (a * b) • T) h
  simp only [smul_sub, smul_ite, smul_zero, smul_comm (a * b) (sg K p q)] at h'
  rw [mul_comm b a]
  simp only [smul_ite, smul_zero]
  exact h'

/-- **Super brackets of homogeneous matrices go to super brackets of operators.** -/
theorem ThetaFii_bracket (lam : Fin 4 → K) (p q : Bool) (X Y : Matrix GenF GenF K)
    (hX : ∀ i j, X i j ≠ 0 → pvFii i j = p) (hY : ∀ i j, Y i j ≠ 0 → pvFii i j = q) :
    ThetaFii lam X * ThetaFii lam Y - sg K p q • (ThetaFii lam Y * ThetaFii lam X)
      = ThetaFii lam (X * Y - sg K p q • (Y * X)) := by
  have key : ∀ (i j : GenF) (a : K), (a ≠ 0 → pvFii i j = p) →
      ThetaFii lam (Matrix.single i j a) * ThetaFii lam Y
          - sg K p q • (ThetaFii lam Y * ThetaFii lam (Matrix.single i j a))
        = ThetaFii lam (Matrix.single i j a * Y - sg K p q • (Y * Matrix.single i j a)) := by
    intro i j a ha
    rw [Matrix.matrix_eq_sum_single Y]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib,
      map_sub, map_smul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have e := ThetaFii_bracket_single lam p q i j k l a (Y k l) ha (hY k l)
    rw [map_sub, map_smul] at e
    exact e
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib,
    map_sub, map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e := key i j (X i j) (hX i j)
  rw [map_sub, map_smul] at e
  exact e

/-- Every non-zero entry of the matrix of `x` has the parity of `x`. -/
theorem adF_pvFii (x w u : GenF) (h : adF K x w u ≠ 0) : pvFii w u = gparF x := by
  rw [pvFii_eq, adF_parity h]
  cases gparF x <;> cases gparF u <;> rfl

/-! ### The representation of `UF4 K` -/

variable [CharZero K]

theorem repFii_rel (lam : Fin 4 → K) :
    ∀ ⦃a b : FreeAlgebra K GenF⦄, RelF K a b →
      FreeAlgebra.lift K (fun g : GenF => ThetaFii lam (adF K g)) a
        = FreeAlgebra.lift K (fun g : GenF => ThetaFii lam (adF K g)) b := by
  intro a b h
  obtain ⟨x, y, ha, hb⟩ := relF_image (FreeAlgebra.lift K fun g : GenF => ThetaFii lam (adF K g)) h
  rw [ha, hb]
  simp only [ιF, FreeAlgebra.lift_ι_apply]
  have t := ThetaFii_bracket lam (gparF x) (gparF y) (adF K x) (adF K y) (adF_pvFii x) (adF_pvFii y)
  have hs : sgF K x y = sg K (gparF x) (gparF y) := rfl
  rw [hs, t, ← hs, adF_bracket, map_sum]
  simp only [map_smul]

/-- **The representation of `UF4 K` on the Fock space of `gl(24|16)`.** -/
noncomputable def repFii (lam : Fin 4 → K) : UF4 K →ₐ[K] Op K DimFii 0 :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (fun g : GenF => ThetaFii lam (adF K g)), repFii_rel lam⟩

theorem repFii_genF (lam : Fin 4 → K) (x : GenF) :
    repFii lam (genF K x) = ThetaFii lam (adF K x) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K
    (FreeAlgebra.lift K (fun g : GenF => ThetaFii lam (adF K g))) (repFii_rel lam)
    (FreeAlgebra.ι K x)).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The module over `UF4 K`: the Fock space, with the basis elements acting by `ThetaFii`. -/
@[nolint unusedArguments]
def ModelFii (_lam : Fin 4 → K) : Type u := Fock K DimFii 0

noncomputable instance f4iiAddCommGroupModelFii (lam : Fin 4 → K) : AddCommGroup (ModelFii lam) :=
  inferInstanceAs (AddCommGroup (Fock K DimFii 0))

noncomputable instance f4iiModuleModelFii (lam : Fin 4 → K) : Module K (ModelFii lam) :=
  inferInstanceAs (Module K (Fock K DimFii 0))

noncomputable instance f4iiUModuleModelFii (lam : Fin 4 → K) : Module (UF4 K) (ModelFii lam) :=
  Module.compHom (Fock K DimFii 0) (repFii lam).toRingHom

/-- The identification of the Fock space with the module. -/
noncomputable def toModelFii (lam : Fin 4 → K) : Fock K DimFii 0 ≃ₗ[K] ModelFii lam :=
  LinearEquiv.refl K (Fock K DimFii 0)

theorem smul_toModelFii (lam : Fin 4 → K) (x : UF4 K) (f : Fock K DimFii 0) :
    x • toModelFii lam f = toModelFii lam (repFii lam x f) := rfl

instance f4iiScalarTowerModelFii (lam : Fin 4 → K) : IsScalarTower K (UF4 K) (ModelFii lam) := by
  refine ⟨fun c x f => ?_⟩
  obtain ⟨f, rfl⟩ := (toModelFii lam).surjective f
  rw [smul_toModelFii, smul_toModelFii, map_smul (repFii lam) c x, LinearMap.smul_apply,
    (toModelFii lam).map_smul]

theorem genF_smul_toModelFii (lam : Fin 4 → K) (x : GenF) (f : Fock K DimFii 0) :
    genF K x • toModelFii lam f = toModelFii lam (ThetaFii lam (adF K x) f) := by
  rw [smul_toModelFii, repFii_genF]

/-! ### The vacuum -/

omit [CharZero K] in
theorem rhoOpFii_vac_of_lt (lam : Fin 4 → K) {w u : GenF} (h : posFii w < posFii u) :
    rhoOpFii lam w u vac = 0 :=
  (stageHyp_rho (LamFii lam)).vacU (posFii w) (posFii u) (posFii u).isLt h

omit [CharZero K] in
theorem rhoOpFii_vac_diag (lam : Fin 4 → K) (u : GenF) :
    rhoOpFii lam u u vac = LamFii lam (posFii u) • vac :=
  (stageHyp_rho (LamFii lam)).vacD (posFii u) (posFii u).isLt

/-- **The positive generators of row (ii) annihilate the vacuum.** -/
theorem repFii_vac_pos (lam : Fin 4 → K) {x : GenF} (hx : IsPosFii x) :
    repFii lam (genF K x) vac = 0 := by
  rw [repFii_genF, ThetaFii_apply, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases h : adF K x w u = 0
  · rw [h, zero_smul, LinearMap.zero_apply]
  · rw [LinearMap.smul_apply, rhoOpFii_vac_of_lt lam (adF_upperFii hx h), smul_zero]

theorem sum_wtF_LamFii (lam : Fin 4 → K) (i : Fin 4) :
    ∑ u, wtStF K i u * LamFii lam (posFii u) = lam i := by
  simp only [LamFii, mul_add, Finset.sum_add_distrib, posFii_injective.eq_iff, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have p9 : posNF (.G (.Rp 0)) = 9 := rfl
  have p12 : posNF (.G (.Rp 1)) = 12 := rfl
  have p16 : posNF (.G (.Rp 2)) = 16 := rfl
  have p0 : posNF .E = 0 := rfl
  have w0_9 : wZF 0 9 = 2 := rfl
  have w1_9 : wZF 1 9 = 0 := rfl
  have w2_9 : wZF 2 9 = 0 := rfl
  have w3_9 : wZF 3 9 = 0 := rfl
  have w0_12 : wZF 0 12 = 0 := rfl
  have w1_12 : wZF 1 12 = 2 := rfl
  have w2_12 : wZF 2 12 = 0 := rfl
  have w3_12 : wZF 3 12 = 0 := rfl
  have w0_16 : wZF 0 16 = 0 := rfl
  have w1_16 : wZF 1 16 = 0 := rfl
  have w2_16 : wZF 2 16 = 2 := rfl
  have w3_16 : wZF 3 16 = 0 := rfl
  have w0_0 : wZF 0 0 = 0 := rfl
  have w1_0 : wZF 1 0 = 0 := rfl
  have w2_0 : wZF 2 0 = 0 := rfl
  have w3_0 : wZF 3 0 = 4 := rfl
  fin_cases i <;>
    simp only [wtStF, Fin.isValue, Fin.mk_zero, Fin.reduceFinMk, p0, p9, p12, p16] <;>
    simp only [w0_9, w1_9, w2_9, w3_9, w0_12, w1_12, w2_12, w3_12, w0_16, w1_16, w2_16, w3_16,
      w0_0, w1_0, w2_0, w3_0] <;> push_cast <;> ring

/-- **`cartF i` acts on the vacuum by `λ i`.** -/
theorem repFii_vac_cart (lam : Fin 4 → K) (i : Fin 4) :
    repFii lam (genF K (cartF i)) vac = lam i • vac := by
  rw [repFii_genF, ThetaFii_apply, LinearMap.sum_apply]
  have e : ∀ w, (∑ u, adF K (cartF i) w u • rhoOpFii lam w u) vac
      = (wtStF K i w * LamFii lam (posFii w)) • vac := by
    intro w
    rw [LinearMap.sum_apply, Finset.sum_eq_single w]
    · rw [adF_cartFii, ite_eq_left rfl, LinearMap.smul_apply, rhoOpFii_vac_diag, smul_smul]
    · intro u _ hu
      rw [adF_cartFii, ite_eq_right (Ne.symm hu), zero_smul, LinearMap.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [e, ← Finset.sum_smul, sum_wtF_LamFii]

/-- **The vacuum is annihilated by the positive generators of row (ii).** -/
theorem isPrimitiveFii_vac (lam : Fin 4 → K) : IsPrimitiveFii K (toModelFii lam vac) := by
  intro g hg
  rw [smul_toModelFii, repFii_vac_pos lam hg, map_zero]

/-- **The vacuum has weight `λ`.** -/
theorem hasWeightF_vacFii (lam : Fin 4 → K) : HasWeightF lam (toModelFii lam vac) := by
  intro i
  rw [smul_toModelFii, algebraMap_smul, repFii_vac_cart, map_smul]

/-! ### From the Verma module to the model -/

/-- The homomorphism from the Verma module of row (ii) sending the highest weight vector to the
vacuum. -/
noncomputable def vermaFiiToModel (lam : Fin 4 → K) : VermaFii lam →ₗ[UF4 K] ModelFii lam :=
  (vermaIdealFii K lam).liftQ
    (LinearMap.toSpanSingleton (UF4 K) (ModelFii lam) (toModelFii lam vac)) (by
      unfold vermaIdealFii
      rw [Submodule.span_le]
      rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        exact isPrimitiveFii_vac lam g hg
      · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
          sub_eq_zero]
        exact hasWeightF_vacFii lam i)

theorem vermaFiiToModel_hwvFii (lam : Fin 4 → K) :
    vermaFiiToModel lam (hwvFii lam) = toModelFii lam vac := by
  unfold vermaFiiToModel hwvFii
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

theorem vermaFiiToModel_smul_hwvFii (lam : Fin 4 → K) (x : UF4 K) :
    vermaFiiToModel lam (x • hwvFii lam) = toModelFii lam (repFii lam x vac) := by
  rw [map_smul, vermaFiiToModel_hwvFii, smul_toModelFii]

/-! ### The lowering generators -/

/-- **The lowering generators of row (ii) act independently of `λ`.** -/
theorem repFii_low_indep (lam lam' : Fin 4 → K) {x : GenF} (hx : IsLowFii x) :
    repFii lam (genF K x) = repFii lam' (genF K x) := by
  rw [repFii_genF, repFii_genF, ThetaFii_apply, ThetaFii_apply]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : adF K x w u = 0
  · rw [h, zero_smul, zero_smul]
  · rw [rhoOpFii, rhoOpFii, rho_low_indep (LamFii lam) (LamFii lam') (adF_lowerFii hx h)]

end Field

end OddSingularVector
