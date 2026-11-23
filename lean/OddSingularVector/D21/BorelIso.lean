/-
The isomorphisms of `UD α` that permute the three copies of `sl(2)`.

Let `σ` be a permutation of `Fin 3` and `a : Fin 3 → K` non-zero scalars with
`c_i = (∏ j, a j) c'_{σ i}` for all `i`, where `c = cD α` and `c' = cD α'` (`IsoDataDk`). The map on
the generators

  `E i ↦ a_i E'(σ i)`, `F i ↦ a_i⁻¹ F'(σ i)`, `H i ↦ H'(σ i)`, `V s ↦ τ_s V'(s ∘ σ⁻¹)`,

with `τ_s = ∏_{s i = true} a_i` (`tauDk`), sends every bracket of `D(2,1;α)` to the image bracket of
`D(2,1;α')` (`freeMapDk_brD`). It descends to an algebra homomorphism `phiDk d : UD α →ₐ[K] UD α'`;
the inverse data (`IsoDataDk.symm`: `σ⁻¹` and `j ↦ (a (σ⁻¹ j))⁻¹`) gives its inverse
(`phiDk_symm_phiDk`, `phiEquivDk`).

The odd–odd bracket: the term `i` of `[V s, V t]` is non-zero only if `s j ≠ t j` for all `j ≠ i`;
then `τ_s τ_t = (∏_j a_j) · m_i(s i, t i)`, where `m_i` is the rescaling of the moment map
(`mmDk`, `key_VV_Dk`).
-/
import OddSingularVector.D21.Main

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K]

/-- The data of an isomorphism `UD α ≃ UD α'`: a permutation `σ` of the copies of `sl(2)` and
non-zero rescalings `a` with `c_i = (∏ a) c'_{σ i}`. -/
structure IsoDataDk (α α' : K) where
  /-- the permutation of the copies of `sl(2)` -/
  σ : Equiv.Perm (Fin 3)
  /-- the rescaling of `E i` -/
  a : Fin 3 → K
  ha : ∀ i, a i ≠ 0
  hc : ∀ i, cD K α i = (∏ j, a j) * cD K α' (σ i)

/-- The permutation of the basis. -/
def permGDk (σ : Equiv.Perm (Fin 3)) : GenD → GenD
  | .E i => .E (σ i)
  | .F i => .F (σ i)
  | .H i => .H (σ i)
  | .V s => .V (s ∘ σ.symm)

/-- `τ_s = ∏_{s i = true} a_i`. -/
def tauDk (a : Fin 3 → K) (s : Fin 3 → Bool) : K := ∏ j, if s j = true then a j else 1

/-- The rescaling of the basis. -/
def chiDk (a : Fin 3 → K) : GenD → K
  | .E i => a i
  | .F i => (a i)⁻¹
  | .H _ => 1
  | .V s => tauDk a s

/-- The rescaling of the moment map. -/
def mmDk (a : Fin 3 → K) (i : Fin 3) : Bool → Bool → K
  | true, true => a i
  | false, false => (a i)⁻¹
  | _, _ => 1

/-- The generator map on the free algebra. -/
noncomputable def freeMapDk (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → K) :
    FreeAlgebra K GenD →ₐ[K] FreeAlgebra K GenD :=
  FreeAlgebra.lift K (fun g => chiDk a g • ιD K (permGDk σ g))

/-! ### The relations -/

section Free

variable (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → K)

theorem freeMapDk_ι (g : GenD) : freeMapDk σ a (ιD K g) = chiDk a g • ιD K (permGDk σ g) :=
  FreeAlgebra.lift_ι_apply _ _

theorem freeMapDk_momD (i : Fin 3) (b b' : Bool) :
    freeMapDk σ a (momD K i b b') = mmDk a i b b' • momD K (σ i) b b' := by
  cases b <;> cases b' <;>
    simp [momD, mmDk, freeMapDk_ι, chiDk, permGDk, smul_smul, mul_comm]

theorem sgD_permGDk (x y : GenD) : sgD K (permGDk σ x) (permGDk σ y) = sgD K x y := by
  cases x <;> cases y <;> rfl

theorem update_comp_symm_Dk (s : Fin 3 → Bool) (i : Fin 3) (b : Bool) :
    Function.update s i b ∘ σ.symm = Function.update (s ∘ σ.symm) (σ i) b := by
  rw [Function.update_comp_equiv, Equiv.symm_symm]

theorem tauDk_eq (s : Fin 3 → Bool) (i : Fin 3) :
    tauDk a s
      = (if s i = true then a i else 1) * ∏ j ∈ univ.erase i, if s j = true then a j else 1 :=
  (mul_prod_erase univ _ (mem_univ i)).symm

theorem tauDk_update (s : Fin 3 → Bool) (i : Fin 3) (b : Bool) :
    tauDk a (Function.update s i b) * (if s i = true then a i else 1)
      = tauDk a s * (if b = true then a i else 1) := by
  rw [tauDk_eq a _ i, tauDk_eq a s i, Function.update_self]
  have : ∏ j ∈ univ.erase i, (if Function.update s i b j = true then a j else 1)
      = ∏ j ∈ univ.erase i, (if s j = true then a j else 1) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this]
  ring

theorem tauDk_update_true {s : Fin 3 → Bool} {i : Fin 3} (h : s i = false) :
    tauDk a (Function.update s i true) = a i * tauDk a s := by
  have e := tauDk_update a s i true
  rw [h] at e
  simpa [mul_comm] using e

theorem tauDk_update_false (ha : ∀ i, a i ≠ 0) {s : Fin 3 → Bool} {i : Fin 3} (h : s i = true) :
    tauDk a (Function.update s i false) = (a i)⁻¹ * tauDk a s := by
  have e := tauDk_update a s i false
  rw [h] at e
  simp only [ite_true, Bool.false_eq_true, ite_false, mul_one] at e
  rw [← e]
  field_simp [ha i]

theorem psiD_ne_zero_Dk {b b' : Bool} (h : psiD K b b' ≠ 0) : b ≠ b' := by
  rintro rfl
  cases b <;> simp [psiD] at h

theorem key_VV_Dk (ha : ∀ i, a i ≠ 0) (s t : Fin 3 → Bool) (i : Fin 3) :
    (∏ j ∈ univ.erase i, psiD K (s j) (t j)) * ((∏ j, a j) * mmDk a i (s i) (t i))
      = (∏ j ∈ univ.erase i, psiD K (s j) (t j)) * (tauDk a s * tauDk a t) := by
  by_cases hP : ∏ j ∈ univ.erase i, psiD K (s j) (t j) = 0
  · rw [hP, zero_mul, zero_mul]
  congr 1
  have hne : ∀ j ∈ univ.erase i, s j ≠ t j := fun j hj =>
    psiD_ne_zero_Dk (prod_ne_zero_iff.mp hP j hj)
  have hQ : ∏ j ∈ univ.erase i,
      ((if s j = true then a j else 1) * (if t j = true then a j else 1))
      = ∏ j ∈ univ.erase i, a j := by
    refine prod_congr rfl fun j hj => ?_
    have := hne j hj
    cases hs : s j <;> cases ht : t j <;> simp_all
  rw [tauDk_eq a s i, tauDk_eq a t i, ← mul_prod_erase univ a (mem_univ i), mul_mul_mul_comm,
    ← prod_mul_distrib, hQ]
  have hai := ha i
  cases s i <;> cases t i <;> simp [mmDk] <;> field_simp

theorem prod_erase_perm_Dk (s t : Fin 3 → Bool) (i : Fin 3) :
    ∏ j ∈ univ.erase (σ i), psiD K (s (σ.symm j)) (t (σ.symm j))
      = ∏ j ∈ univ.erase i, psiD K (s j) (t j) := by
  symm
  exact prod_equiv σ (by simp) (by simp)

end Free

variable {α α' : K} (d : IsoDataDk α α')

theorem IsoDataDk.prod_ne_zero : ∏ j, d.a j ≠ 0 := prod_ne_zero_iff.mpr fun j _ => d.ha j

theorem IsoDataDk.tau_ne_zero (s : Fin 3 → Bool) : tauDk d.a s ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => by split_ifs <;> simp [d.ha j]

/-- **The generator map respects the brackets.** -/
theorem freeMapDk_brD (x y : GenD) :
    freeMapDk d.σ d.a (brD K α x y)
      = (chiDk d.a x * chiDk d.a y) • brD K α' (permGDk d.σ x) (permGDk d.σ y) := by
  have ha := d.ha
  cases x with
  | E i => cases y with
    | E j => simp [brD, permGDk]
    | F j =>
      by_cases h : i = j
      · subst h; simp [brD, permGDk, chiDk, freeMapDk_ι, ha]
      · simp [brD, permGDk, h]
    | H j =>
      by_cases h : i = j
      · subst h; simp [brD, permGDk, chiDk, freeMapDk_ι, smul_smul, mul_comm]
      · simp [brD, permGDk, h]
    | V s =>
      simp only [brD, permGDk, chiDk, Function.comp_apply, Equiv.symm_apply_apply]
      cases hs : s i
      · simp only [Bool.false_eq_true, ite_false, freeMapDk_ι, chiDk, permGDk,
          update_comp_symm_Dk, tauDk_update_true d.a hs]
      · simp
  | F i => cases y with
    | E j =>
      by_cases h : i = j
      · subst h; simp [brD, permGDk, chiDk, freeMapDk_ι, ha]
      · simp [brD, permGDk, h]
    | F j => simp [brD, permGDk]
    | H j =>
      by_cases h : i = j
      · subst h; simp [brD, permGDk, chiDk, freeMapDk_ι, smul_smul, mul_comm]
      · simp [brD, permGDk, h]
    | V s =>
      simp only [brD, permGDk, chiDk, Function.comp_apply, Equiv.symm_apply_apply]
      cases hs : s i
      · simp
      · simp only [ite_true, freeMapDk_ι, chiDk, permGDk, update_comp_symm_Dk,
          tauDk_update_false d.a ha hs]
  | H i => cases y with
    | E j =>
      by_cases h : i = j
      · subst h; simp [brD, permGDk, chiDk, freeMapDk_ι, smul_smul, mul_comm]
      · simp [brD, permGDk, h]
    | F j =>
      by_cases h : i = j
      · subst h; simp [brD, permGDk, chiDk, freeMapDk_ι, smul_smul, mul_comm]
      · simp [brD, permGDk, h]
    | H j => simp [brD, permGDk]
    | V s =>
      simp [brD, permGDk, chiDk, freeMapDk_ι, smul_smul, mul_comm]
  | V s => cases y with
    | E i =>
      simp only [brD, permGDk, chiDk, Function.comp_apply, Equiv.symm_apply_apply]
      cases hs : s i
      · simp only [Bool.false_eq_true, ite_false, map_neg, freeMapDk_ι, chiDk, permGDk,
          update_comp_symm_Dk, tauDk_update_true d.a hs, smul_neg, mul_comm]
      · simp
    | F i =>
      simp only [brD, permGDk, chiDk, Function.comp_apply, Equiv.symm_apply_apply]
      cases hs : s i
      · simp
      · simp only [ite_true, map_neg, freeMapDk_ι, chiDk, permGDk, update_comp_symm_Dk,
          tauDk_update_false d.a ha hs, smul_neg, mul_comm]
    | H i =>
      simp [brD, permGDk, chiDk, freeMapDk_ι, smul_smul, mul_comm]
    | V t =>
      simp only [brD, permGDk, chiDk, map_sum, map_smul, freeMapDk_momD]
      conv_rhs => rw [← Equiv.sum_comp d.σ]
      rw [smul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, Equiv.symm_apply_apply, smul_smul]
      rw [prod_erase_perm_Dk]
      congr 1
      rw [d.hc i]
      linear_combination cD K α' (d.σ i) * key_VV_Dk d.a ha s t i

/-! ### The algebra homomorphism -/

theorem phiDk_rel :
    ∀ ⦃x y : FreeAlgebra K GenD⦄, RelD α x y →
      ((RingQuot.mkAlgHom K (RelD α')).comp (freeMapDk d.σ d.a)) x
        = ((RingQuot.mkAlgHom K (RelD α')).comp (freeMapDk d.σ d.a)) y := by
  rintro _ _ ⟨x, y⟩
  have key : (chiDk d.a x • genD α' (permGDk d.σ x)) * (chiDk d.a y • genD α' (permGDk d.σ y))
      - sgD K x y • ((chiDk d.a y • genD α' (permGDk d.σ y))
        * (chiDk d.a x • genD α' (permGDk d.σ x)))
      = (chiDk d.a x * chiDk d.a y) • bD α' (permGDk d.σ x) (permGDk d.σ y) := by
    rw [← genD_rel, sgD_permGDk]
    simp only [smul_mul_smul_comm, smul_sub, smul_smul, mul_comm (chiDk d.a y)]
    rw [mul_comm (sgD K x y)]
  simp only [AlgHom.comp_apply, map_sub, map_mul, map_smul, freeMapDk_ι, freeMapDk_brD d]
  exact key

/-- **The algebra homomorphism `UD α → UD α'`.** -/
noncomputable def phiDk : UD α →ₐ[K] UD α' :=
  RingQuot.liftAlgHom K ⟨(RingQuot.mkAlgHom K (RelD α')).comp (freeMapDk d.σ d.a), phiDk_rel d⟩

theorem phiDk_genD (g : GenD) : phiDk d (genD α g) = chiDk d.a g • genD α' (permGDk d.σ g) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K _ (phiDk_rel d) (FreeAlgebra.ι K g)).trans (by
    rw [AlgHom.comp_apply, freeMapDk_ι, map_smul]
    rfl)

/-- The inverse data: `σ⁻¹` and `j ↦ (a (σ⁻¹ j))⁻¹`. -/
def IsoDataDk.symm : IsoDataDk α' α where
  σ := d.σ.symm
  a := fun j => (d.a (d.σ.symm j))⁻¹
  ha := fun j => inv_ne_zero (d.ha _)
  hc := fun j => by
    have h := d.hc (d.σ.symm j)
    rw [Equiv.apply_symm_apply] at h
    rw [h, prod_inv_distrib, Equiv.prod_comp d.σ.symm d.a, ← mul_assoc,
      inv_mul_cancel₀ d.prod_ne_zero, one_mul]

theorem permGDk_symm (g : GenD) : permGDk d.symm.σ (permGDk d.σ g) = g := by
  cases g with
  | V s =>
    simp only [permGDk, IsoDataDk.symm, Equiv.symm_symm]
    congr 1
    funext i
    simp
  | _ => simp [permGDk, IsoDataDk.symm]

theorem chiDk_symm (g : GenD) : chiDk d.a g * chiDk d.symm.a (permGDk d.σ g) = 1 := by
  cases g with
  | E i => simp [chiDk, permGDk, IsoDataDk.symm, d.ha i]
  | F i => simp [chiDk, permGDk, IsoDataDk.symm, d.ha i]
  | H i => simp [chiDk, permGDk]
  | V s =>
    simp only [chiDk, permGDk, tauDk, IsoDataDk.symm, Function.comp_apply]
    rw [Equiv.prod_comp d.σ.symm (fun i => if s i = true then (d.a i)⁻¹ else 1),
      ← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    split_ifs
    · exact mul_inv_cancel₀ (d.ha i)
    · exact one_mul 1

theorem phiDk_symm_comp : (phiDk d.symm).comp (phiDk d) = AlgHom.id K (UD α) := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext g
  change phiDk d.symm (phiDk d (genD α g)) = genD α g
  rw [phiDk_genD, map_smul, phiDk_genD, smul_smul, chiDk_symm, one_smul, permGDk_symm]

theorem phiDk_symm_phiDk (x : UD α) : phiDk d.symm (phiDk d x) = x :=
  AlgHom.congr_fun (phiDk_symm_comp d) x

theorem phiDk_congr {d d' : IsoDataDk α α'} (hσ : d.σ = d'.σ) (ha : d.a = d'.a) :
    phiDk d = phiDk d' := by
  cases d
  cases d'
  cases hσ
  cases ha
  rfl

theorem phiDk_symm_symm : phiDk d.symm.symm = phiDk d := by
  refine phiDk_congr ?_ ?_
  · exact Equiv.symm_symm _
  · funext j
    simp [IsoDataDk.symm]

/-- **The isomorphism `UD α ≃ UD α'`.** -/
noncomputable def phiEquivDk : UD α ≃ₐ[K] UD α' :=
  AlgEquiv.ofAlgHom (phiDk d) (phiDk d.symm)
    (by rw [← phiDk_symm_symm d]; exact phiDk_symm_comp d.symm) (phiDk_symm_comp d)

theorem phiEquivDk_apply (x : UD α) : phiEquivDk d x = phiDk d x := rfl

end OddSingularVector
