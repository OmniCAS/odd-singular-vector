/-
The Fock model of `F(4)`: the adjoint representation embeds `F(4)` in `gl(24|16)`, and the Fock
model of `gl` (`Model/`, any parity sequence) restricts to a module over `UF4 K`
(`[CharZero K]`).

* Positions (`posF`): the basis ordered by decreasing height (`F4/Table.lean`); the parity of the
  position of `x` is `gparF x` (`pr_posF`). Then `adF K x` is strictly upper triangular for the
  positive generators (`adF_upper`), diagonal with the weights as entries for `cartF i`
  (`adF_cart`), and strictly lower triangular for the lowering generators (`adF_lower`).
* `ThetaF` sends a matrix to an operator on the Fock space of `gl`; super brackets of homogeneous
  matrices go to super brackets of operators (`ThetaF_bracket`). Every defining relation of `UF4`
  is a bracket relation of the table (`relF_image`), and the super Jacobi identity `adF_bracket`
  gives `repF λ : UF4 K →ₐ[K] Op` with `repF λ (genF K x) = ThetaF λ (adF K x)`.
* The highest weight of the model of `gl` sits at the positions of `Rp 0`, `Rp 1`, `Rp 2` and `E`,
  whose weights `ε_1`, `ε_2`, `ε_3`, `δ` are linearly independent: `λ(T 0 0)`, `λ(T 1 1)`,
  `λ(T 2 2)`, `λ(H)/2` (`LamF`), so that `cartF i` acts on the vacuum by `λ i`. The vacuum is
  primitive (`isPrimitiveF_vac`) of weight `λ` (`hasWeightF_vac`), hence `vermaFToModel`.
* The lowering generators act independently of `λ` (`repF_low_indep`).

This follows `G3/Model.lean`.
-/
import OddSingularVector.F4.Jacobi
import OddSingularVector.F4.Rel
import OddSingularVector.Model.Degree

namespace OddSingularVector

open Finset

universe u

/-! ### Positions -/

/-- The number of positions, the dimension of `F(4)`. A `def`, so that its parity sequence is its
own. -/
def DimF : ℕ := 40

theorem DimF_eq : DimF = 40 := rfl

/-- The parity sequence: the position of a basis element has its parity. -/
instance (priority := high) f4Parity : Parity DimF 0 := ⟨fun i => gparF (genAtF (i : ℕ))⟩

/-- The position of a basis element. -/
def posF (x : GenF) : Idx DimF 0 := ⟨posNF x, posNF_lt x⟩

theorem posF_val (x : GenF) : ((posF x : Idx DimF 0) : ℕ) = posNF x := rfl

theorem posF_injective : Function.Injective posF := fun _ _ h =>
  posNF_injective (congrArg (fun i : Idx DimF 0 => (i : ℕ)) h)

/-- `posF` is a bijection onto the positions. -/
theorem posF_bijective : Function.Bijective posF :=
  ⟨posF_injective, fun i => ⟨genAtF i, Fin.ext (posNF_genAtF i.isLt)⟩⟩

/-- The parity of the position of `x` is the parity of `x`. -/
theorem pr_posF (x : GenF) : pr (posF x) = gparF x := by
  show gparF (genAtF (posNF x)) = gparF x
  rw [genAtF_posNF]

section Field

variable {K : Type u} [Field K]

/-- The matrices of the positive generators are strictly upper triangular. -/
theorem adF_upper {x : GenF} (hx : IsPosF x) {w u : GenF} (h : adF K x w u ≠ 0) :
    posF w < posF u :=
  Fin.lt_def.mpr (bcF_upper hx fun h' => h (by rw [adF_apply, h', Rat.cast_zero]))

/-- The matrices of the lowering generators are strictly lower triangular. -/
theorem adF_lower {x : GenF} (hx : IsLowF x) {w u : GenF} (h : adF K x w u ≠ 0) :
    posF u < posF w :=
  Fin.lt_def.mpr (bcF_lower hx fun h' => h (by rw [adF_apply, h', Rat.cast_zero]))

/-- The matrices of the Cartan elements are diagonal, with the weights as entries. -/
theorem adF_cart [CharZero K] (i : Fin 4) (w u : GenF) :
    adF K (cartF i) w u = if w = u then wtStF K i u else 0 :=
  bcF_cart i u w

/-! ### From matrices to operators -/

/-- The highest weight of the model of `gl`: at the positions of `Rp 0`, `Rp 1`, `Rp 2`, `E`
(weights `ε_1`, `ε_2`, `ε_3`, `δ`, i.e. `(1, 0, 0, 0)`, `(0, 1, 0, 0)`, `(0, 0, 1, 0)`,
`(0, 0, 0, 2)`). -/
def LamF (lam : Fin 4 → K) (p : Idx DimF 0) : K :=
  (if p = posF (.G (.Rp 0)) then lam 0 else 0)
    + (if p = posF (.G (.Rp 1)) then lam 1 else 0)
    + (if p = posF (.G (.Rp 2)) then lam 2 else 0)
    + (if p = posF .E then lam 3 / 2 else 0)

/-- The operator of the matrix unit `E_{w,u}` of `gl`. -/
noncomputable def rhoOpF (lam : Fin 4 → K) (w u : GenF) : Op K DimF 0 :=
  rho (LamF lam) (posF w) (posF u)

/-- The parity of the matrix unit `E_{w,u}`. -/
def pvF (w u : GenF) : Bool := pv ((posF w, posF u) : Var DimF 0)

theorem pvF_eq (w u : GenF) : pvF w u = xor (gparF w) (gparF u) := by
  unfold pvF pv
  rw [pr_posF, pr_posF]

theorem rhoOpF_rel (lam : Fin 4 → K) (i j k l : GenF) :
    rhoOpF lam i j * rhoOpF lam k l - sg K (pvF i j) (pvF k l) • (rhoOpF lam k l * rhoOpF lam i j)
      = (if j = k then rhoOpF lam i l else 0)
        - sg K (pvF i j) (pvF k l) • (if l = i then rhoOpF lam k j else 0) := by
  have h := rho_rel' (LamF lam) (posF i) (posF j) (posF k) (posF l)
  simp only [posF_injective.eq_iff] at h
  exact h

/-- The operator of a matrix: `X ↦ ∑ X w u • E_{w,u}`. -/
noncomputable def ThetaF (lam : Fin 4 → K) : Matrix GenF GenF K →ₗ[K] Op K DimF 0 where
  toFun X := ∑ w, ∑ u, X w u • rhoOpF lam w u
  map_add' X Y := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem ThetaF_apply (lam : Fin 4 → K) (X : Matrix GenF GenF K) :
    ThetaF lam X = ∑ w, ∑ u, X w u • rhoOpF lam w u := rfl

theorem ThetaF_single (lam : Fin 4 → K) (i j : GenF) (c : K) :
    ThetaF lam (Matrix.single i j c) = c • rhoOpF lam i j := by
  rw [ThetaF_apply, Finset.sum_eq_single i, Finset.sum_eq_single j]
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

theorem ThetaF_bracket_single (lam : Fin 4 → K) (p q : Bool) (i j k l : GenF) (a b : K)
    (ha : a ≠ 0 → pvF i j = p) (hb : b ≠ 0 → pvF k l = q) :
    ThetaF lam (Matrix.single i j a) * ThetaF lam (Matrix.single k l b)
        - sg K p q • (ThetaF lam (Matrix.single k l b) * ThetaF lam (Matrix.single i j a))
      = ThetaF lam (Matrix.single i j a * Matrix.single k l b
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
  have h := rhoOpF_rel lam i j k l
  rw [ha ha0, hb hb0] at h
  rw [e1, e2, map_sub, map_smul, apply_ite (ThetaF lam), apply_ite (ThetaF lam), map_zero]
  simp only [ThetaF_single, smul_mul_smul_comm]
  have h' := congrArg (fun T : Op K DimF 0 => (a * b) • T) h
  simp only [smul_sub, smul_ite, smul_zero, smul_comm (a * b) (sg K p q)] at h'
  rw [mul_comm b a]
  simp only [smul_ite, smul_zero]
  exact h'

/-- **Super brackets of homogeneous matrices go to super brackets of operators.** -/
theorem ThetaF_bracket (lam : Fin 4 → K) (p q : Bool) (X Y : Matrix GenF GenF K)
    (hX : ∀ i j, X i j ≠ 0 → pvF i j = p) (hY : ∀ i j, Y i j ≠ 0 → pvF i j = q) :
    ThetaF lam X * ThetaF lam Y - sg K p q • (ThetaF lam Y * ThetaF lam X)
      = ThetaF lam (X * Y - sg K p q • (Y * X)) := by
  have key : ∀ (i j : GenF) (a : K), (a ≠ 0 → pvF i j = p) →
      ThetaF lam (Matrix.single i j a) * ThetaF lam Y
          - sg K p q • (ThetaF lam Y * ThetaF lam (Matrix.single i j a))
        = ThetaF lam (Matrix.single i j a * Y - sg K p q • (Y * Matrix.single i j a)) := by
    intro i j a ha
    rw [Matrix.matrix_eq_sum_single Y]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib,
      map_sub, map_smul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have e := ThetaF_bracket_single lam p q i j k l a (Y k l) ha (hY k l)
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
theorem adF_pv (x w u : GenF) (h : adF K x w u ≠ 0) : pvF w u = gparF x := by
  rw [pvF_eq, adF_parity h]
  cases gparF x <;> cases gparF u <;> rfl

/-! ### The representation of `UF4 K` -/

variable [CharZero K]

theorem repF_rel (lam : Fin 4 → K) :
    ∀ ⦃a b : FreeAlgebra K GenF⦄, RelF K a b →
      FreeAlgebra.lift K (fun g : GenF => ThetaF lam (adF K g)) a
        = FreeAlgebra.lift K (fun g : GenF => ThetaF lam (adF K g)) b := by
  intro a b h
  obtain ⟨x, y, ha, hb⟩ := relF_image (FreeAlgebra.lift K fun g : GenF => ThetaF lam (adF K g)) h
  rw [ha, hb]
  simp only [ιF, FreeAlgebra.lift_ι_apply]
  have t := ThetaF_bracket lam (gparF x) (gparF y) (adF K x) (adF K y) (adF_pv x) (adF_pv y)
  have hs : sgF K x y = sg K (gparF x) (gparF y) := rfl
  rw [hs, t, ← hs, adF_bracket, map_sum]
  simp only [map_smul]

/-- **The representation of `UF4 K` on the Fock space of `gl(24|16)`.** -/
noncomputable def repF (lam : Fin 4 → K) : UF4 K →ₐ[K] Op K DimF 0 :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (fun g : GenF => ThetaF lam (adF K g)), repF_rel lam⟩

theorem repF_genF (lam : Fin 4 → K) (x : GenF) :
    repF lam (genF K x) = ThetaF lam (adF K x) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K
    (FreeAlgebra.lift K (fun g : GenF => ThetaF lam (adF K g))) (repF_rel lam)
    (FreeAlgebra.ι K x)).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The module over `UF4 K`: the Fock space, with the basis elements acting by `ThetaF`. -/
@[nolint unusedArguments]
def ModelF (_lam : Fin 4 → K) : Type u := Fock K DimF 0

noncomputable instance g3AddCommGroupModelF (lam : Fin 4 → K) : AddCommGroup (ModelF lam) :=
  inferInstanceAs (AddCommGroup (Fock K DimF 0))

noncomputable instance g3ModuleModelF (lam : Fin 4 → K) : Module K (ModelF lam) :=
  inferInstanceAs (Module K (Fock K DimF 0))

noncomputable instance g3UModuleModelF (lam : Fin 4 → K) : Module (UF4 K) (ModelF lam) :=
  Module.compHom (Fock K DimF 0) (repF lam).toRingHom

/-- The identification of the Fock space with the module. -/
noncomputable def toModelF (lam : Fin 4 → K) : Fock K DimF 0 ≃ₗ[K] ModelF lam :=
  LinearEquiv.refl K (Fock K DimF 0)

theorem smul_toModelF (lam : Fin 4 → K) (x : UF4 K) (f : Fock K DimF 0) :
    x • toModelF lam f = toModelF lam (repF lam x f) := rfl

instance g3ScalarTowerModelF (lam : Fin 4 → K) : IsScalarTower K (UF4 K) (ModelF lam) := by
  refine ⟨fun c x f => ?_⟩
  obtain ⟨f, rfl⟩ := (toModelF lam).surjective f
  rw [smul_toModelF, smul_toModelF, map_smul (repF lam) c x, LinearMap.smul_apply,
    (toModelF lam).map_smul]

theorem genF_smul_toModelF (lam : Fin 4 → K) (x : GenF) (f : Fock K DimF 0) :
    genF K x • toModelF lam f = toModelF lam (ThetaF lam (adF K x) f) := by
  rw [smul_toModelF, repF_genF]

/-! ### The vacuum -/

omit [CharZero K] in
theorem rhoOpF_vac_of_lt (lam : Fin 4 → K) {w u : GenF} (h : posF w < posF u) :
    rhoOpF lam w u vac = 0 :=
  (stageHyp_rho (LamF lam)).vacU (posF w) (posF u) (posF u).isLt h

omit [CharZero K] in
theorem rhoOpF_vac_diag (lam : Fin 4 → K) (u : GenF) :
    rhoOpF lam u u vac = LamF lam (posF u) • vac :=
  (stageHyp_rho (LamF lam)).vacD (posF u) (posF u).isLt

/-- **The positive generators annihilate the vacuum.** -/
theorem repF_vac_pos (lam : Fin 4 → K) {x : GenF} (hx : IsPosF x) :
    repF lam (genF K x) vac = 0 := by
  rw [repF_genF, ThetaF_apply, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases h : adF K x w u = 0
  · rw [h, zero_smul, LinearMap.zero_apply]
  · rw [LinearMap.smul_apply, rhoOpF_vac_of_lt lam (adF_upper hx h), smul_zero]

theorem sum_wtF_LamF (lam : Fin 4 → K) (i : Fin 4) :
    ∑ u, wtStF K i u * LamF lam (posF u) = lam i := by
  simp only [LamF, mul_add, Finset.sum_add_distrib, posF_injective.eq_iff, mul_ite, mul_zero,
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
  fin_cases i <;> simp only [wtStF, Fin.isValue, Fin.mk_zero, Fin.reduceFinMk, p0, p9, p12, p16] <;>
    simp only [w0_9, w1_9, w2_9, w3_9, w0_12, w1_12, w2_12, w3_12, w0_16, w1_16, w2_16, w3_16, w0_0, w1_0, w2_0, w3_0] <;> push_cast <;> ring

/-- **`cartF i` acts on the vacuum by `λ i`.** -/
theorem repF_vac_cart (lam : Fin 4 → K) (i : Fin 4) :
    repF lam (genF K (cartF i)) vac = lam i • vac := by
  rw [repF_genF, ThetaF_apply, LinearMap.sum_apply]
  have e : ∀ w, (∑ u, adF K (cartF i) w u • rhoOpF lam w u) vac
      = (wtStF K i w * LamF lam (posF w)) • vac := by
    intro w
    rw [LinearMap.sum_apply, Finset.sum_eq_single w]
    · rw [adF_cart, ite_eq_left rfl, LinearMap.smul_apply, rhoOpF_vac_diag, smul_smul]
    · intro u _ hu
      rw [adF_cart, ite_eq_right (Ne.symm hu), zero_smul, LinearMap.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [e, ← Finset.sum_smul, sum_wtF_LamF]

/-- **The vacuum is annihilated by the positive generators.** -/
theorem isPrimitiveF_vac (lam : Fin 4 → K) : IsPrimitiveF K (toModelF lam vac) := by
  intro g hg
  rw [smul_toModelF, repF_vac_pos lam hg, map_zero]

/-- **The vacuum has weight `λ`.** -/
theorem hasWeightF_vac (lam : Fin 4 → K) : HasWeightF lam (toModelF lam vac) := by
  intro i
  rw [smul_toModelF, algebraMap_smul, repF_vac_cart, map_smul]

/-! ### From the Verma module to the model -/

/-- The homomorphism from the Verma module sending the highest weight vector to the vacuum. -/
noncomputable def vermaFToModel (lam : Fin 4 → K) : VermaF lam →ₗ[UF4 K] ModelF lam :=
  (vermaIdealF K lam).liftQ
    (LinearMap.toSpanSingleton (UF4 K) (ModelF lam) (toModelF lam vac)) (by
      unfold vermaIdealF
      rw [Submodule.span_le]
      rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        exact isPrimitiveF_vac lam g hg
      · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
          sub_eq_zero]
        exact hasWeightF_vac lam i)

theorem vermaFToModel_hwvF (lam : Fin 4 → K) :
    vermaFToModel lam (hwvF lam) = toModelF lam vac := by
  unfold vermaFToModel hwvF
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

theorem vermaFToModel_smul_hwvF (lam : Fin 4 → K) (x : UF4 K) :
    vermaFToModel lam (x • hwvF lam) = toModelF lam (repF lam x vac) := by
  rw [map_smul, vermaFToModel_hwvF, smul_toModelF]

/-! ### The lowering generators -/

/-- **The lowering generators act independently of `λ`.** -/
theorem repF_low_indep (lam lam' : Fin 4 → K) {x : GenF} (hx : IsLowF x) :
    repF lam (genF K x) = repF lam' (genF K x) := by
  rw [repF_genF, repF_genF, ThetaF_apply, ThetaF_apply]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : adF K x w u = 0
  · rw [h, zero_smul, zero_smul]
  · rw [rhoOpF, rhoOpF, rho_low_indep (LamF lam) (LamF lam') (adF_lower hx h)]

end Field

end OddSingularVector
