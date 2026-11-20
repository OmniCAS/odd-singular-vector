/-
The Fock model of `G(3)`: the adjoint representation embeds `G(3)` in `gl(17|14)`, and the Fock
model of `gl` (`Model/`, any parity sequence) restricts to a module over `UG K`
(`[CharZero K]`).

* Positions (`posG`): the basis ordered by decreasing height (`G3/Table.lean`); the parity of the
  position of `x` is `gparG x` (`pr_posG`). Then `adG K x` is strictly upper triangular for the
  positive generators (`adG_upper`), diagonal with the weights as entries for `cartG i`
  (`adG_cart`), and strictly lower triangular for the lowering generators (`adG_lower`).
* `ThetaG` sends a matrix to an operator on the Fock space of `gl`; super brackets of homogeneous
  matrices go to super brackets of operators (`ThetaG_bracket`). Every defining relation of `UG`
  is a bracket relation of the table (`relG_image`), and the super Jacobi identity `adG_bracket`
  gives `repG λ : UG K →ₐ[K] Op` with `repG λ (genG K x) = ThetaG λ (adG K x)`.
* The highest weight of the model of `gl` sits at the positions of `E`, `L 1 0` and `S false 0`,
  whose weights `2δ`, `ε_2 - ε_1`, `ε_1` are linearly independent: `λ(H)/2`, `λ(K 0) + 2 λ(K 1)`,
  `2 λ(K 0) + 3 λ(K 1)` (`LamG`), so that `cartG i` acts on the vacuum by `λ i`. The vacuum is
  primitive (`isPrimitiveG_vac`) of weight `λ` (`hasWeightG_vac`), hence `vermaGToModel`.
* The lowering generators act independently of `λ` (`repG_low_indep`).

This follows `D21/Model.lean`.
-/
import OddSingularVector.G3.Jacobi
import OddSingularVector.G3.Rel
import OddSingularVector.Model.Degree

namespace OddSingularVector

open Finset

universe u

/-! ### Positions -/

/-- The number of positions, the dimension of `G(3)`. A `def`, so that its parity sequence is its
own. -/
def DimG : ℕ := 31

theorem DimG_eq : DimG = 31 := rfl

/-- The parity sequence: the position of a basis element has its parity. -/
instance (priority := high) g3Parity : Parity DimG 0 := ⟨fun i => gparG (genAtG (i : ℕ))⟩

/-- The position of a basis element. -/
def posG (x : GenG) : Idx DimG 0 := ⟨posNG x, posNG_lt x⟩

theorem posG_val (x : GenG) : ((posG x : Idx DimG 0) : ℕ) = posNG x := rfl

theorem posG_injective : Function.Injective posG := fun _ _ h =>
  posNG_injective (congrArg (fun i : Idx DimG 0 => (i : ℕ)) h)

/-- `posG` is a bijection onto the positions. -/
theorem posG_bijective : Function.Bijective posG :=
  ⟨posG_injective, fun i => ⟨genAtG i, Fin.ext (posNG_genAtG i.isLt)⟩⟩

/-- The parity of the position of `x` is the parity of `x`. -/
theorem pr_posG (x : GenG) : pr (posG x) = gparG x := by
  show gparG (genAtG (posNG x)) = gparG x
  rw [genAtG_posNG]

section Field

variable {K : Type u} [Field K]

/-- The matrices of the positive generators are strictly upper triangular. -/
theorem adG_upper {x : GenG} (hx : IsPosG x) {w u : GenG} (h : adG K x w u ≠ 0) :
    posG w < posG u :=
  Fin.lt_def.mpr (bcG_upper hx fun h' => h (by rw [adG_apply, h', Rat.cast_zero]))

/-- The matrices of the lowering generators are strictly lower triangular. -/
theorem adG_lower {x : GenG} (hx : IsLowG x) {w u : GenG} (h : adG K x w u ≠ 0) :
    posG u < posG w :=
  Fin.lt_def.mpr (bcG_lower hx fun h' => h (by rw [adG_apply, h', Rat.cast_zero]))

/-- The matrices of the Cartan elements are diagonal, with the weights as entries. -/
theorem adG_cart [CharZero K] (i : Fin 3) (w u : GenG) :
    adG K (cartG i) w u = if w = u then wtStG K i u else 0 :=
  bcG_cart i u w

/-! ### From matrices to operators -/

/-- The highest weight of the model of `gl`: at the positions of `E`, `L 1 0`, `S false 0`
(weights `(0, 0, 2)`, `(-3, 2, 0)`, `(2, -1, 0)`). -/
def LamG (lam : Fin 3 → K) (p : Idx DimG 0) : K :=
  (if p = posG .E then lam 2 / 2 else 0)
    + (if p = posG (.G (.L 1 0 (by decide))) then lam 0 + 2 * lam 1 else 0)
    + (if p = posG (.G (.S false 0)) then 2 * lam 0 + 3 * lam 1 else 0)

/-- The operator of the matrix unit `E_{w,u}` of `gl`. -/
noncomputable def rhoOpG (lam : Fin 3 → K) (w u : GenG) : Op K DimG 0 :=
  rho (LamG lam) (posG w) (posG u)

/-- The parity of the matrix unit `E_{w,u}`. -/
def pvG (w u : GenG) : Bool := pv ((posG w, posG u) : Var DimG 0)

theorem pvG_eq (w u : GenG) : pvG w u = xor (gparG w) (gparG u) := by
  unfold pvG pv
  rw [pr_posG, pr_posG]

theorem rhoOpG_rel (lam : Fin 3 → K) (i j k l : GenG) :
    rhoOpG lam i j * rhoOpG lam k l - sg K (pvG i j) (pvG k l) • (rhoOpG lam k l * rhoOpG lam i j)
      = (if j = k then rhoOpG lam i l else 0)
        - sg K (pvG i j) (pvG k l) • (if l = i then rhoOpG lam k j else 0) := by
  have h := rho_rel' (LamG lam) (posG i) (posG j) (posG k) (posG l)
  simp only [posG_injective.eq_iff] at h
  exact h

/-- The operator of a matrix: `X ↦ ∑ X w u • E_{w,u}`. -/
noncomputable def ThetaG (lam : Fin 3 → K) : Matrix GenG GenG K →ₗ[K] Op K DimG 0 where
  toFun X := ∑ w, ∑ u, X w u • rhoOpG lam w u
  map_add' X Y := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem ThetaG_apply (lam : Fin 3 → K) (X : Matrix GenG GenG K) :
    ThetaG lam X = ∑ w, ∑ u, X w u • rhoOpG lam w u := rfl

theorem ThetaG_single (lam : Fin 3 → K) (i j : GenG) (c : K) :
    ThetaG lam (Matrix.single i j c) = c • rhoOpG lam i j := by
  rw [ThetaG_apply, Finset.sum_eq_single i, Finset.sum_eq_single j]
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

theorem ThetaG_bracket_single (lam : Fin 3 → K) (p q : Bool) (i j k l : GenG) (a b : K)
    (ha : a ≠ 0 → pvG i j = p) (hb : b ≠ 0 → pvG k l = q) :
    ThetaG lam (Matrix.single i j a) * ThetaG lam (Matrix.single k l b)
        - sg K p q • (ThetaG lam (Matrix.single k l b) * ThetaG lam (Matrix.single i j a))
      = ThetaG lam (Matrix.single i j a * Matrix.single k l b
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
  have h := rhoOpG_rel lam i j k l
  rw [ha ha0, hb hb0] at h
  rw [e1, e2, map_sub, map_smul, apply_ite (ThetaG lam), apply_ite (ThetaG lam), map_zero]
  simp only [ThetaG_single, smul_mul_smul_comm]
  have h' := congrArg (fun T : Op K DimG 0 => (a * b) • T) h
  simp only [smul_sub, smul_ite, smul_zero, smul_comm (a * b) (sg K p q)] at h'
  rw [mul_comm b a]
  simp only [smul_ite, smul_zero]
  exact h'

/-- **Super brackets of homogeneous matrices go to super brackets of operators.** -/
theorem ThetaG_bracket (lam : Fin 3 → K) (p q : Bool) (X Y : Matrix GenG GenG K)
    (hX : ∀ i j, X i j ≠ 0 → pvG i j = p) (hY : ∀ i j, Y i j ≠ 0 → pvG i j = q) :
    ThetaG lam X * ThetaG lam Y - sg K p q • (ThetaG lam Y * ThetaG lam X)
      = ThetaG lam (X * Y - sg K p q • (Y * X)) := by
  have key : ∀ (i j : GenG) (a : K), (a ≠ 0 → pvG i j = p) →
      ThetaG lam (Matrix.single i j a) * ThetaG lam Y
          - sg K p q • (ThetaG lam Y * ThetaG lam (Matrix.single i j a))
        = ThetaG lam (Matrix.single i j a * Y - sg K p q • (Y * Matrix.single i j a)) := by
    intro i j a ha
    rw [Matrix.matrix_eq_sum_single Y]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib,
      map_sub, map_smul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have e := ThetaG_bracket_single lam p q i j k l a (Y k l) ha (hY k l)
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
theorem adG_pv (x w u : GenG) (h : adG K x w u ≠ 0) : pvG w u = gparG x := by
  rw [pvG_eq, adG_parity h]
  cases gparG x <;> cases gparG u <;> rfl

/-! ### The representation of `UG K` -/

variable [CharZero K]

theorem repG_rel (lam : Fin 3 → K) :
    ∀ ⦃a b : FreeAlgebra K GenG⦄, RelG K a b →
      FreeAlgebra.lift K (fun g : GenG => ThetaG lam (adG K g)) a
        = FreeAlgebra.lift K (fun g : GenG => ThetaG lam (adG K g)) b := by
  intro a b h
  obtain ⟨x, y, ha, hb⟩ := relG_image (FreeAlgebra.lift K fun g : GenG => ThetaG lam (adG K g)) h
  rw [ha, hb]
  simp only [ιG, FreeAlgebra.lift_ι_apply]
  have t := ThetaG_bracket lam (gparG x) (gparG y) (adG K x) (adG K y) (adG_pv x) (adG_pv y)
  have hs : sgG K x y = sg K (gparG x) (gparG y) := rfl
  rw [hs, t, ← hs, adG_bracket, map_sum]
  simp only [map_smul]

/-- **The representation of `UG K` on the Fock space of `gl(17|14)`.** -/
noncomputable def repG (lam : Fin 3 → K) : UG K →ₐ[K] Op K DimG 0 :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (fun g : GenG => ThetaG lam (adG K g)), repG_rel lam⟩

theorem repG_genG (lam : Fin 3 → K) (x : GenG) :
    repG lam (genG K x) = ThetaG lam (adG K x) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K
    (FreeAlgebra.lift K (fun g : GenG => ThetaG lam (adG K g))) (repG_rel lam)
    (FreeAlgebra.ι K x)).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The module over `UG K`: the Fock space, with the basis elements acting by `ThetaG`. -/
@[nolint unusedArguments]
def ModelG (_lam : Fin 3 → K) : Type u := Fock K DimG 0

noncomputable instance g3AddCommGroupModelG (lam : Fin 3 → K) : AddCommGroup (ModelG lam) :=
  inferInstanceAs (AddCommGroup (Fock K DimG 0))

noncomputable instance g3ModuleModelG (lam : Fin 3 → K) : Module K (ModelG lam) :=
  inferInstanceAs (Module K (Fock K DimG 0))

noncomputable instance g3UModuleModelG (lam : Fin 3 → K) : Module (UG K) (ModelG lam) :=
  Module.compHom (Fock K DimG 0) (repG lam).toRingHom

/-- The identification of the Fock space with the module. -/
noncomputable def toModelG (lam : Fin 3 → K) : Fock K DimG 0 ≃ₗ[K] ModelG lam :=
  LinearEquiv.refl K (Fock K DimG 0)

theorem smul_toModelG (lam : Fin 3 → K) (x : UG K) (f : Fock K DimG 0) :
    x • toModelG lam f = toModelG lam (repG lam x f) := rfl

instance g3ScalarTowerModelG (lam : Fin 3 → K) : IsScalarTower K (UG K) (ModelG lam) := by
  refine ⟨fun c x f => ?_⟩
  obtain ⟨f, rfl⟩ := (toModelG lam).surjective f
  rw [smul_toModelG, smul_toModelG, map_smul (repG lam) c x, LinearMap.smul_apply,
    (toModelG lam).map_smul]

theorem genG_smul_toModelG (lam : Fin 3 → K) (x : GenG) (f : Fock K DimG 0) :
    genG K x • toModelG lam f = toModelG lam (ThetaG lam (adG K x) f) := by
  rw [smul_toModelG, repG_genG]

/-! ### The vacuum -/

omit [CharZero K] in
theorem rhoOpG_vac_of_lt (lam : Fin 3 → K) {w u : GenG} (h : posG w < posG u) :
    rhoOpG lam w u vac = 0 :=
  (stageHyp_rho (LamG lam)).vacU (posG w) (posG u) (posG u).isLt h

omit [CharZero K] in
theorem rhoOpG_vac_diag (lam : Fin 3 → K) (u : GenG) :
    rhoOpG lam u u vac = LamG lam (posG u) • vac :=
  (stageHyp_rho (LamG lam)).vacD (posG u) (posG u).isLt

/-- **The positive generators annihilate the vacuum.** -/
theorem repG_vac_pos (lam : Fin 3 → K) {x : GenG} (hx : IsPosG x) :
    repG lam (genG K x) vac = 0 := by
  rw [repG_genG, ThetaG_apply, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases h : adG K x w u = 0
  · rw [h, zero_smul, LinearMap.zero_apply]
  · rw [LinearMap.smul_apply, rhoOpG_vac_of_lt lam (adG_upper hx h), smul_zero]

theorem sum_wtG_LamG (lam : Fin 3 → K) (i : Fin 3) :
    ∑ u, wtStG K i u * LamG lam (posG u) = lam i := by
  simp only [LamG, mul_add, Finset.sum_add_distrib, posG_injective.eq_iff, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e0 : wZG 0 0 = 0 := rfl
  have e1 : wZG 1 0 = 0 := rfl
  have e2 : wZG 2 0 = 2 := rfl
  have f0 : wZG 0 11 = -3 := rfl
  have f1 : wZG 1 11 = 2 := rfl
  have f2 : wZG 2 11 = 0 := rfl
  have g0 : wZG 0 12 = 2 := rfl
  have g1 : wZG 1 12 = -1 := rfl
  have g2 : wZG 2 12 = 0 := rfl
  have p0 : posNG .E = 0 := rfl
  have p11 : posNG (.G (.L 1 0 (by decide))) = 11 := rfl
  have p12 : posNG (.G (.S false 0)) = 12 := rfl
  fin_cases i <;> simp only [wtStG, Fin.isValue, Fin.mk_zero, Fin.reduceFinMk, p0, p11, p12] <;>
    simp only [e0, e1, e2, f0, f1, f2, g0, g1, g2] <;> push_cast <;> ring

/-- **`cartG i` acts on the vacuum by `λ i`.** -/
theorem repG_vac_cart (lam : Fin 3 → K) (i : Fin 3) :
    repG lam (genG K (cartG i)) vac = lam i • vac := by
  rw [repG_genG, ThetaG_apply, LinearMap.sum_apply]
  have e : ∀ w, (∑ u, adG K (cartG i) w u • rhoOpG lam w u) vac
      = (wtStG K i w * LamG lam (posG w)) • vac := by
    intro w
    rw [LinearMap.sum_apply, Finset.sum_eq_single w]
    · rw [adG_cart, ite_eq_left rfl, LinearMap.smul_apply, rhoOpG_vac_diag, smul_smul]
    · intro u _ hu
      rw [adG_cart, ite_eq_right (Ne.symm hu), zero_smul, LinearMap.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [e, ← Finset.sum_smul, sum_wtG_LamG]

/-- **The vacuum is annihilated by the positive generators.** -/
theorem isPrimitiveG_vac (lam : Fin 3 → K) : IsPrimitiveG K (toModelG lam vac) := by
  intro g hg
  rw [smul_toModelG, repG_vac_pos lam hg, map_zero]

/-- **The vacuum has weight `λ`.** -/
theorem hasWeightG_vac (lam : Fin 3 → K) : HasWeightG lam (toModelG lam vac) := by
  intro i
  rw [smul_toModelG, algebraMap_smul, repG_vac_cart, map_smul]

/-! ### From the Verma module to the model -/

/-- The homomorphism from the Verma module sending the highest weight vector to the vacuum. -/
noncomputable def vermaGToModel (lam : Fin 3 → K) : VermaG lam →ₗ[UG K] ModelG lam :=
  (vermaIdealG K lam).liftQ
    (LinearMap.toSpanSingleton (UG K) (ModelG lam) (toModelG lam vac)) (by
      unfold vermaIdealG
      rw [Submodule.span_le]
      rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        exact isPrimitiveG_vac lam g hg
      · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
          sub_eq_zero]
        exact hasWeightG_vac lam i)

theorem vermaGToModel_hwvG (lam : Fin 3 → K) :
    vermaGToModel lam (hwvG lam) = toModelG lam vac := by
  unfold vermaGToModel hwvG
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

theorem vermaGToModel_smul_hwvG (lam : Fin 3 → K) (x : UG K) :
    vermaGToModel lam (x • hwvG lam) = toModelG lam (repG lam x vac) := by
  rw [map_smul, vermaGToModel_hwvG, smul_toModelG]

/-! ### The lowering generators -/

/-- **The lowering generators act independently of `λ`.** -/
theorem repG_low_indep (lam lam' : Fin 3 → K) {x : GenG} (hx : IsLowG x) :
    repG lam (genG K x) = repG lam' (genG K x) := by
  rw [repG_genG, repG_genG, ThetaG_apply, ThetaG_apply]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : adG K x w u = 0
  · rw [h, zero_smul, zero_smul]
  · rw [rhoOpG, rhoOpG, rho_low_indep (LamG lam) (LamG lam') (adG_lower hx h)]

end Field

end OddSingularVector
