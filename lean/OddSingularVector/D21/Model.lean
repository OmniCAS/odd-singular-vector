/-
The Fock model of `D(2,1;α)`: the adjoint representation embeds `D(2,1;α)` in `gl(9|8)`, and
the Fock model of `gl` (`Model/`, any parity sequence) restricts to a module over `UD α`.

* Positions (`posD`): the basis ordered by decreasing height, `4·(ε_1-coefficient) +
  (ε_2-coefficient) + (ε_3-coefficient)` of the weight (`htD`, `posND_lt_of_htD_lt`); the parity
  of the position of `x` is `gparD x` (`pr_posD`). Then `adD α x` is strictly upper triangular for
  the positive generators (`adD_upper`), diagonal with the weights as entries for `H i`
  (`adD_H`), and strictly lower triangular for the lowering generators (`adD_lower`).
* `ThetaD` sends a matrix to an operator on the Fock space of `gl`; super brackets of homogeneous
  matrices go to super brackets of operators (`ThetaD_bracket`). By `brD_eq_sum` and the super
  Jacobi identity `adD_bracket`, `x ↦ ThetaD (adD α x)` gives `repD α λ : UD α →ₐ[K] Op`.
* The highest weight of the model of `gl` is `λ i / 2` at the position of `E i` and `0`
  elsewhere, so that `H i` acts on the vacuum by `λ i` (`[CharZero K]`). The vacuum is primitive
  (`isPrimitiveD_vac`) of weight `λ` (`hasWeightD_vac`), hence `vermaDToModel`.
* The lowering generators act independently of `λ` (`repD_low_indep`).

This follows `OSPE/Model.lean`.
-/
import OddSingularVector.D21.Jacobi
import OddSingularVector.Model.Degree

namespace OddSingularVector

open Finset

universe u

/-! ### Positions -/

/-- The number of positions, the dimension of `D(2,1;α)`. A `def`, so that its parity sequence
is its own. -/
def DimD : ℕ := 17

theorem DimD_eq : DimD = 17 := rfl

/-- The parity sequence: the position of a basis element has its parity. -/
instance (priority := high) d21Parity : Parity DimD 0 := ⟨fun i => gparD (genAtD (i : ℕ))⟩

/-- The position of a basis element. -/
def posD (x : GenD) : Idx DimD 0 := ⟨posND x, posND_lt x⟩

theorem posD_val (x : GenD) : ((posD x : Idx DimD 0) : ℕ) = posND x := rfl

theorem posD_injective : Function.Injective posD := fun _ _ h =>
  posND_injective (congrArg (fun i : Idx DimD 0 => (i : ℕ)) h)

theorem posND_genAtD {n : ℕ} (hn : n < 17) : posND (genAtD n) = n := by
  have key : ∀ m ∈ List.range 17, posND (genAtD m) = m := by decide
  exact key n (List.mem_range.mpr hn)

/-- `posD` is a bijection onto the positions. -/
theorem posD_bijective : Function.Bijective posD :=
  ⟨posD_injective, fun i => ⟨genAtD i, Fin.ext (posND_genAtD i.isLt)⟩⟩

/-- The parity of the position of `x` is the parity of `x`. -/
theorem pr_posD (x : GenD) : pr (posD x) = gparD x := by
  show gparD (genAtD (posND x)) = gparD x
  rw [genAtD_posND]

/-- The height of the weight of a basis element: `4·(ε_1-coefficient) + (ε_2-coefficient) +
(ε_3-coefficient)` (`E i` has the weight `2ε_{i+1}`, `V s` the weight `∑ ±ε_{i+1}`). -/
def htD : GenD → ℤ
  | .E i => if i.val = 0 then 8 else 2
  | .F i => if i.val = 0 then -8 else -2
  | .H _ => 0
  | .V s => 4 * sgnZD (s 0) + sgnZD (s 1) + sgnZD (s 2)

/-- The positions are ordered by decreasing height. -/
theorem posND_lt_of_htD_lt {x y : GenD} (h : htD y < htD x) : posND x < posND y := by
  have key : allD.all (fun x => allD.all fun y =>
      !decide (htD y < htD x) || decide (posND x < posND y)) = true := by decide +kernel
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at key
  exact (key x (mem_allD x) y (mem_allD y)).resolve_left (not_not.mpr h)

/-- `IsPosD`, computed. -/
def isPosBD : GenD → Bool
  | .E _ => true
  | .F _ => false
  | .H _ => false
  | .V s => s 0

/-- The lowering generators: `F i`, and `V s` with `s 0 = false`. -/
def IsLowD : GenD → Prop
  | .F _ => True
  | .V s => s 0 = false
  | _ => False

/-- `IsLowD`, computed. -/
def isLowBD : GenD → Bool
  | .F _ => true
  | .V s => !s 0
  | _ => false

theorem isPosBD_iff (x : GenD) : isPosBD x = true ↔ IsPosD x := by
  cases x <;> simp [isPosBD, IsPosD]

theorem isLowBD_iff (x : GenD) : isLowBD x = true ↔ IsLowD x := by
  cases x <;> simp [isLowBD, IsLowD]

theorem chk_triD : (allD.all fun x => allD.all fun u => allD.all fun w =>
    (bPD x u w == 0 && bQD x u w == 0) ||
      ((!isPosBD x || decide (posND w < posND u)) &&
        (!isLowBD x || decide (posND u < posND w)))) = true := by
  decide +kernel

theorem triD (x u w : GenD) (h : bPD x u w ≠ 0 ∨ bQD x u w ≠ 0) :
    (IsPosD x → posND w < posND u) ∧ (IsLowD x → posND u < posND w) := by
  have key := chk_triD
  simp only [List.all_eq_true] at key
  have k := key x (mem_allD x) u (mem_allD u) w (mem_allD w)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    decide_eq_true_eq] at k
  rcases k with k | ⟨k1, k2⟩
  · exact absurd k (by tauto)
  · refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases k1 with k1 | k1
      · rw [← Bool.not_eq_true, isPosBD_iff] at k1
        exact absurd hx k1
      · exact k1
    · rcases k2 with k2 | k2
      · rw [← Bool.not_eq_true, isLowBD_iff] at k2
        exact absurd hx k2
      · exact k2

section Field

variable {K : Type u} [Field K]

theorem tables_ne_of_adD {α : K} {x w u : GenD} (h : adD α x w u ≠ 0) :
    bPD x u w ≠ 0 ∨ bQD x u w ≠ 0 := by
  rw [adD_apply, bcD_eq] at h
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  rw [hc.1, hc.2] at h
  simp at h

/-- The matrices of the positive generators are strictly upper triangular. -/
theorem adD_upper (α : K) {x : GenD} (hx : IsPosD x) {w u : GenD} (h : adD α x w u ≠ 0) :
    posD w < posD u :=
  Fin.lt_def.mpr ((triD x u w (tables_ne_of_adD h)).1 hx)

/-- The matrices of the lowering generators are strictly lower triangular. -/
theorem adD_lower (α : K) {x : GenD} (hx : IsLowD x) {w u : GenD} (h : adD α x w u ≠ 0) :
    posD u < posD w :=
  Fin.lt_def.mpr ((triD x u w (tables_ne_of_adD h)).2 hx)

variable (K) in
/-- The value `μ(H i)` of the weight `μ` of a basis element. -/
def wtD (i : Fin 3) : GenD → K
  | .E j => if i = j then 2 else 0
  | .F j => if i = j then -2 else 0
  | .H _ => 0
  | .V s => sgnD K (s i)

/-- The matrix of `H i` is diagonal, with the weights as entries. -/
theorem adD_H (α : K) (i : Fin 3) (w u : GenD) :
    adD α (.H i) w u = if w = u then wtD K i u else 0 := by
  rw [adD_apply]
  cases u <;> simp only [bcD, wtD] <;> split_ifs <;> simp_all

/-! ### From matrices to operators -/

/-- The highest weight of the model of `gl`: `λ i / 2` at the position of `E i`, zero
elsewhere. -/
def LamD (lam : Fin 3 → K) : Idx DimD 0 → K :=
  fun p => match genAtD (p : ℕ) with
    | .E i => lam i / 2
    | _ => 0

theorem LamD_posD (lam : Fin 3 → K) (x : GenD) :
    LamD lam (posD x) = match x with
      | .E i => lam i / 2
      | _ => 0 := by
  unfold LamD
  rw [posD_val, genAtD_posND]

/-- The operator of the matrix unit `E_{w,u}` of `gl`. -/
noncomputable def rhoOpD (lam : Fin 3 → K) (w u : GenD) : Op K DimD 0 :=
  rho (LamD lam) (posD w) (posD u)

/-- The parity of the matrix unit `E_{w,u}`. -/
def pvD (w u : GenD) : Bool := pv ((posD w, posD u) : Var DimD 0)

theorem pvD_eq (w u : GenD) : pvD w u = xor (gparD w) (gparD u) := by
  unfold pvD pv
  rw [pr_posD, pr_posD]

theorem rhoOpD_rel (lam : Fin 3 → K) (i j k l : GenD) :
    rhoOpD lam i j * rhoOpD lam k l - sg K (pvD i j) (pvD k l) • (rhoOpD lam k l * rhoOpD lam i j)
      = (if j = k then rhoOpD lam i l else 0)
        - sg K (pvD i j) (pvD k l) • (if l = i then rhoOpD lam k j else 0) := by
  have h := rho_rel' (LamD lam) (posD i) (posD j) (posD k) (posD l)
  simp only [posD_injective.eq_iff] at h
  exact h

/-- The operator of a matrix: `X ↦ ∑ X w u • E_{w,u}`. -/
noncomputable def ThetaD (lam : Fin 3 → K) : Matrix GenD GenD K →ₗ[K] Op K DimD 0 where
  toFun X := ∑ w, ∑ u, X w u • rhoOpD lam w u
  map_add' X Y := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem ThetaD_apply (lam : Fin 3 → K) (X : Matrix GenD GenD K) :
    ThetaD lam X = ∑ w, ∑ u, X w u • rhoOpD lam w u := rfl

theorem ThetaD_single (lam : Fin 3 → K) (i j : GenD) (c : K) :
    ThetaD lam (Matrix.single i j c) = c • rhoOpD lam i j := by
  rw [ThetaD_apply, Finset.sum_eq_single i, Finset.sum_eq_single j]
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

theorem ThetaD_bracket_single (lam : Fin 3 → K) (p q : Bool) (i j k l : GenD) (a b : K)
    (ha : a ≠ 0 → pvD i j = p) (hb : b ≠ 0 → pvD k l = q) :
    ThetaD lam (Matrix.single i j a) * ThetaD lam (Matrix.single k l b)
        - sg K p q • (ThetaD lam (Matrix.single k l b) * ThetaD lam (Matrix.single i j a))
      = ThetaD lam (Matrix.single i j a * Matrix.single k l b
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
  have h := rhoOpD_rel lam i j k l
  rw [ha ha0, hb hb0] at h
  rw [e1, e2, map_sub, map_smul, apply_ite (ThetaD lam), apply_ite (ThetaD lam), map_zero]
  simp only [ThetaD_single, smul_mul_smul_comm]
  have h' := congrArg (fun T : Op K DimD 0 => (a * b) • T) h
  simp only [smul_sub, smul_ite, smul_zero, smul_comm (a * b) (sg K p q)] at h'
  rw [mul_comm b a]
  simp only [smul_ite, smul_zero]
  exact h'

/-- **Super brackets of homogeneous matrices go to super brackets of operators.** -/
theorem ThetaD_bracket (lam : Fin 3 → K) (p q : Bool) (X Y : Matrix GenD GenD K)
    (hX : ∀ i j, X i j ≠ 0 → pvD i j = p) (hY : ∀ i j, Y i j ≠ 0 → pvD i j = q) :
    ThetaD lam X * ThetaD lam Y - sg K p q • (ThetaD lam Y * ThetaD lam X)
      = ThetaD lam (X * Y - sg K p q • (Y * X)) := by
  have key : ∀ (i j : GenD) (a : K), (a ≠ 0 → pvD i j = p) →
      ThetaD lam (Matrix.single i j a) * ThetaD lam Y
          - sg K p q • (ThetaD lam Y * ThetaD lam (Matrix.single i j a))
        = ThetaD lam (Matrix.single i j a * Y - sg K p q • (Y * Matrix.single i j a)) := by
    intro i j a ha
    rw [Matrix.matrix_eq_sum_single Y]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib,
      map_sub, map_smul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have e := ThetaD_bracket_single lam p q i j k l a (Y k l) ha (hY k l)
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
theorem adD_pv (α : K) (x w u : GenD) (h : adD α x w u ≠ 0) : pvD w u = gparD x := by
  rw [pvD_eq, adD_parity α h]
  cases gparD x <;> cases gparD u <;> rfl

/-! ### The representation of `UD α` -/

theorem repD_rel (α : K) (lam : Fin 3 → K) :
    ∀ ⦃a b : FreeAlgebra K GenD⦄, RelD α a b →
      FreeAlgebra.lift K (fun g : GenD => ThetaD lam (adD α g)) a
        = FreeAlgebra.lift K (fun g : GenD => ThetaD lam (adD α g)) b := by
  intro a b h
  cases h with
  | bracket x y =>
    rw [brD_eq_sum]
    have t := ThetaD_bracket lam (gparD x) (gparD y) (adD α x) (adD α y) (adD_pv α x)
      (adD_pv α y)
    have hs : sgD K x y = sg K (gparD x) (gparD y) := rfl
    simp only [map_sub, map_mul, map_smul, map_sum, FreeAlgebra.lift_ι_apply, hs]
    rw [t, ← hs, adD_bracket, map_sum]
    simp only [map_smul]

/-- The representation of `UD α` on the Fock space of `gl(9|8)`. -/
noncomputable def repD (α : K) (lam : Fin 3 → K) : UD α →ₐ[K] Op K DimD 0 :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (fun g : GenD => ThetaD lam (adD α g)), repD_rel α lam⟩

theorem repD_genD (α : K) (lam : Fin 3 → K) (x : GenD) :
    repD α lam (genD α x) = ThetaD lam (adD α x) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K
    (FreeAlgebra.lift K (fun g : GenD => ThetaD lam (adD α g))) (repD_rel α lam)
    (FreeAlgebra.ι K x)).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The module over `UD α`: the Fock space, with the basis elements acting by `ThetaD`. -/
@[nolint unusedArguments]
def ModelD (_α : K) (_lam : Fin 3 → K) : Type u := Fock K DimD 0

noncomputable instance (α : K) (lam : Fin 3 → K) : AddCommGroup (ModelD α lam) :=
  inferInstanceAs (AddCommGroup (Fock K DimD 0))

noncomputable instance (α : K) (lam : Fin 3 → K) : Module K (ModelD α lam) :=
  inferInstanceAs (Module K (Fock K DimD 0))

noncomputable instance (α : K) (lam : Fin 3 → K) : Module (UD α) (ModelD α lam) :=
  Module.compHom (Fock K DimD 0) (repD α lam).toRingHom

/-- The identification of the Fock space with the module. -/
noncomputable def toModelD (α : K) (lam : Fin 3 → K) : Fock K DimD 0 ≃ₗ[K] ModelD α lam :=
  LinearEquiv.refl K (Fock K DimD 0)

theorem smul_toModelD (α : K) (lam : Fin 3 → K) (x : UD α) (f : Fock K DimD 0) :
    x • toModelD α lam f = toModelD α lam (repD α lam x f) := rfl

instance (α : K) (lam : Fin 3 → K) : IsScalarTower K (UD α) (ModelD α lam) := by
  refine ⟨fun c x f => ?_⟩
  obtain ⟨f, rfl⟩ := (toModelD α lam).surjective f
  rw [smul_toModelD, smul_toModelD, map_smul (repD α lam) c x, LinearMap.smul_apply,
    (toModelD α lam).map_smul]

theorem genD_smul_toModelD (α : K) (lam : Fin 3 → K) (x : GenD) (f : Fock K DimD 0) :
    genD α x • toModelD α lam f = toModelD α lam (ThetaD lam (adD α x) f) := by
  rw [smul_toModelD, repD_genD]

/-! ### The vacuum -/

theorem rhoOpD_vac_of_lt (lam : Fin 3 → K) {w u : GenD} (h : posD w < posD u) :
    rhoOpD lam w u vac = 0 :=
  (stageHyp_rho (LamD lam)).vacU (posD w) (posD u) (posD u).isLt h

theorem rhoOpD_vac_diag (lam : Fin 3 → K) (u : GenD) :
    rhoOpD lam u u vac = LamD lam (posD u) • vac :=
  (stageHyp_rho (LamD lam)).vacD (posD u) (posD u).isLt

/-- The positive generators annihilate the vacuum. -/
theorem repD_vac_pos (α : K) (lam : Fin 3 → K) {x : GenD} (hx : IsPosD x) :
    repD α lam (genD α x) vac = 0 := by
  rw [repD_genD, ThetaD_apply, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases h : adD α x w u = 0
  · rw [h, zero_smul, LinearMap.zero_apply]
  · rw [LinearMap.smul_apply, rhoOpD_vac_of_lt lam (adD_upper α hx h), smul_zero]

theorem sum_wtD_LamD [CharZero K] (lam : Fin 3 → K) (i : Fin 3) :
    ∑ u, wtD K i u * LamD lam (posD u) = lam i := by
  simp only [sum_genD, LamD_posD, wtD, mul_zero, Finset.sum_const_zero, add_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp

/-- `H i` acts on the vacuum by `λ i`. -/
theorem repD_vac_H [CharZero K] (α : K) (lam : Fin 3 → K) (i : Fin 3) :
    repD α lam (genD α (.H i)) vac = lam i • vac := by
  rw [repD_genD, ThetaD_apply, LinearMap.sum_apply]
  have e : ∀ w, (∑ u, adD α (.H i) w u • rhoOpD lam w u) vac
      = (wtD K i w * LamD lam (posD w)) • vac := by
    intro w
    rw [LinearMap.sum_apply, Finset.sum_eq_single w]
    · rw [adD_H, ite_eq_left rfl, LinearMap.smul_apply, rhoOpD_vac_diag, smul_smul]
    · intro u _ hu
      rw [adD_H, ite_eq_right (Ne.symm hu), zero_smul, LinearMap.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [e, ← Finset.sum_smul, sum_wtD_LamD]

/-- **The vacuum is annihilated by the positive generators.** -/
theorem isPrimitiveD_vac (α : K) (lam : Fin 3 → K) :
    IsPrimitiveD α (toModelD α lam vac) := by
  intro g hg
  rw [smul_toModelD, repD_vac_pos α lam hg, map_zero]

/-- **The vacuum has weight `λ`.** -/
theorem hasWeightD_vac [CharZero K] (α : K) (lam : Fin 3 → K) :
    HasWeightD α lam (toModelD α lam vac) := by
  intro i
  rw [smul_toModelD, algebraMap_smul, repD_vac_H, map_smul]

/-! ### From the Verma module to the model -/

/-- The homomorphism from the Verma module sending the highest weight vector to the vacuum. -/
noncomputable def vermaDToModel [CharZero K] (α : K) (lam : Fin 3 → K) :
    VermaD α lam →ₗ[UD α] ModelD α lam :=
  (vermaIdealD α lam).liftQ
    (LinearMap.toSpanSingleton (UD α) (ModelD α lam) (toModelD α lam vac)) (by
      unfold vermaIdealD
      rw [Submodule.span_le]
      rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        exact isPrimitiveD_vac α lam g hg
      · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
          sub_eq_zero]
        exact hasWeightD_vac α lam i)

theorem vermaDToModel_hwvD [CharZero K] (α : K) (lam : Fin 3 → K) :
    vermaDToModel α lam (hwvD α lam) = toModelD α lam vac := by
  unfold vermaDToModel hwvD
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

theorem vermaDToModel_smul_hwvD [CharZero K] (α : K) (lam : Fin 3 → K) (x : UD α) :
    vermaDToModel α lam (x • hwvD α lam) = toModelD α lam (repD α lam x vac) := by
  rw [map_smul, vermaDToModel_hwvD, smul_toModelD]

/-! ### The lowering generators -/

/-- **The lowering generators act independently of `λ`.** -/
theorem repD_low_indep (α : K) (lam lam' : Fin 3 → K) {x : GenD} (hx : IsLowD x) :
    repD α lam (genD α x) = repD α lam' (genD α x) := by
  rw [repD_genD, repD_genD, ThetaD_apply, ThetaD_apply]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : adD α x w u = 0
  · rw [h, zero_smul, zero_smul]
  · rw [rhoOpD, rhoOpD, rho_low_indep (LamD lam) (LamD lam') (adD_lower α hx h)]

theorem repD_low_F (α : K) (lam lam' : Fin 3 → K) (i : Fin 3) :
    repD α lam (genD α (.F i)) = repD α lam' (genD α (.F i)) :=
  repD_low_indep α lam lam' (x := .F i) trivial

theorem repD_low_V (α : K) (lam lam' : Fin 3 → K) {t : Fin 3 → Bool} (ht : t 0 = false) :
    repD α lam (genD α (.V t)) = repD α lam' (genD α (.V t)) :=
  repD_low_indep α lam lam' (x := .V t) ht

end Field

end OddSingularVector
