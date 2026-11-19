/-
Basic calculus in the enveloping algebra `UD α` of `D(2,1;α)` and in its Verma modules.

* `bD α x y`: the bracket `[x, y]` as an element of `UD α`; `genD_mul`:
  `x y = (-1)^{|x||y|} y x + [x, y]` for basis elements.
* The brackets of the basis elements that are used later (`bD_*`).
* `IsPrimitiveD` and `HasWeightD` in a module, and the highest weight vector of `VermaD α λ`.
-/
import OddSingularVector.Defs.D21
import OddSingularVector.Util

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] (α : K)

/-! ### The bracket in `UD α` -/

/-- The bracket `[x, y]` of two basis elements, as an element of `UD α`. -/
def bD (x y : GenD) : UD α := RingQuot.mkAlgHom K (RelD α) (brD K α x y)

theorem mkAlgHom_ιD (x : GenD) : RingQuot.mkAlgHom K (RelD α) (ιD K x) = genD α x := rfl

theorem genD_rel (x y : GenD) :
    genD α x * genD α y - sgD K x y • (genD α y * genD α x) = bD α x y := by
  have h := RingQuot.mkAlgHom_rel K (RelD.bracket (α := α) x y)
  simp only [map_sub, map_mul, map_smul] at h
  exact h

/-- `x y = (-1)^{|x||y|} y x + [x, y]`. -/
theorem genD_mul (x y : GenD) :
    genD α x * genD α y = sgD K x y • (genD α y * genD α x) + bD α x y := by
  rw [← genD_rel]
  abel

/-- For an even `x`: `x y = y x + [x, y]`. -/
theorem genD_mul_even {x : GenD} (hx : gparD x = false) (y : GenD) :
    genD α x * genD α y = genD α y * genD α x + bD α x y := by
  rw [genD_mul]
  simp [sgD, hx]

/-- For an even `y`: `x y = y x + [x, y]`. -/
theorem genD_mul_even' (x : GenD) {y : GenD} (hy : gparD y = false) :
    genD α x * genD α y = genD α y * genD α x + bD α x y := by
  rw [genD_mul]
  simp [sgD, hy]

/-- For odd `x`, `y`: `x y = -(y x) + [x, y]`. -/
theorem genD_mul_VV (s t : Fin 3 → Bool) :
    genD α (.V s) * genD α (.V t) = -(genD α (.V t) * genD α (.V s)) + bD α (.V s) (.V t) := by
  rw [genD_mul]
  simp [sgD, gparD]

/-! ### The brackets of the basis elements -/

section Brackets

/-- The quotient map, with values in `UD α`. -/
abbrev mkD : FreeAlgebra K GenD →ₐ[K] UD α := RingQuot.mkAlgHom K (RelD α)

theorem mkD_smul (c : K) (x : FreeAlgebra K GenD) : mkD α (c • x) = c • mkD α x := map_smul _ _ _

theorem mkD_neg (x : FreeAlgebra K GenD) : mkD α (-x) = -mkD α x := map_neg _ _

theorem mkD_zero : mkD α (0 : FreeAlgebra K GenD) = 0 := map_zero _

theorem mkD_add (x y : FreeAlgebra K GenD) : mkD α (x + y) = mkD α x + mkD α y := map_add _ _ _

theorem mkD_ι (x : GenD) : mkD α (ιD K x) = genD α x := rfl

theorem mkD_sum (f : Fin 3 → FreeAlgebra K GenD) : mkD α (∑ k, f k) = ∑ k, mkD α (f k) :=
  map_sum _ _ _

theorem bD_eq (x y : GenD) : bD α x y = mkD α (brD K α x y) := rfl

variable (i j : Fin 3) (s t : Fin 3 → Bool)

theorem bD_H_H : bD α (.H i) (.H j) = 0 := mkD_zero α

theorem bD_H_E : bD α (.H i) (.E j) = if i = j then (2 : K) • genD α (.E j) else 0 := by
  rw [bD_eq]; simp only [brD]; split_ifs
  · exact mkD_smul α _ _
  · exact mkD_zero α

theorem bD_H_F : bD α (.H i) (.F j) = if i = j then (-2 : K) • genD α (.F j) else 0 := by
  rw [bD_eq]; simp only [brD]; split_ifs
  · exact mkD_smul α _ _
  · exact mkD_zero α

theorem bD_E_H : bD α (.E i) (.H j) = if i = j then (-2 : K) • genD α (.E i) else 0 := by
  rw [bD_eq]; simp only [brD]; split_ifs
  · exact mkD_smul α _ _
  · exact mkD_zero α

theorem bD_F_H : bD α (.F i) (.H j) = if i = j then (2 : K) • genD α (.F i) else 0 := by
  rw [bD_eq]; simp only [brD]; split_ifs
  · exact mkD_smul α _ _
  · exact mkD_zero α

theorem bD_E_F : bD α (.E i) (.F j) = if i = j then genD α (.H i) else 0 := by
  rw [bD_eq]; simp only [brD]; split_ifs
  · rfl
  · exact mkD_zero α

theorem bD_F_E : bD α (.F i) (.E j) = if i = j then -genD α (.H i) else 0 := by
  rw [bD_eq]; simp only [brD]; split_ifs
  · exact mkD_neg α _
  · exact mkD_zero α

theorem bD_E_E : bD α (.E i) (.E j) = 0 := mkD_zero α

theorem bD_F_F : bD α (.F i) (.F j) = 0 := mkD_zero α

theorem bD_H_V : bD α (.H i) (.V s) = sgnD K (s i) • genD α (.V s) := mkD_smul α _ _

theorem bD_E_V :
    bD α (.E i) (.V s) = if s i then 0 else genD α (.V (Function.update s i true)) := by
  rw [bD_eq]; simp only [brD]; split_ifs
  · exact mkD_zero α
  · rfl

theorem bD_F_V :
    bD α (.F i) (.V s) = if s i then genD α (.V (Function.update s i false)) else 0 := by
  rw [bD_eq]; simp only [brD]; split_ifs
  · rfl
  · exact mkD_zero α

theorem bD_V_H : bD α (.V s) (.H i) = -(sgnD K (s i) • genD α (.V s)) := by
  rw [bD_eq]; simp only [brD]; rw [mkD_neg, mkD_smul]; rfl

theorem bD_V_E :
    bD α (.V s) (.E i) = if s i then 0 else -genD α (.V (Function.update s i true)) := by
  rw [bD_eq]; simp only [brD]; split_ifs
  · exact mkD_zero α
  · exact mkD_neg α _

theorem bD_V_F :
    bD α (.V s) (.F i) = if s i then -genD α (.V (Function.update s i false)) else 0 := by
  rw [bD_eq]; simp only [brD]; split_ifs
  · exact mkD_neg α _
  · exact mkD_zero α

/-- The moment map in `UD α`. -/
abbrev momU (k : Fin 3) (a b : Bool) : UD α := mkD α (momD K k a b)

theorem momU_tt : momU α i true true = (2 : K) • genD α (.E i) := mkD_smul α _ _

theorem momU_ff : momU α i false false = (-2 : K) • genD α (.F i) := mkD_smul α _ _

theorem momU_tf : momU α i true false = -genD α (.H i) := mkD_neg α _

theorem momU_ft : momU α i false true = -genD α (.H i) := mkD_neg α _

theorem bD_V_V : bD α (.V s) (.V t) = ∑ k : Fin 3,
    (cD K α k * ∏ j ∈ Finset.univ.erase k, psiD K (s j) (t j)) • momU α k (s k) (t k) := by
  rw [bD_eq]; simp only [brD]; rw [mkD_sum]; simp only [mkD_smul]

end Brackets

/-! ### Primitive vectors and weights in a module -/

section Module

variable {M : Type v} [AddCommGroup M] [Module (UD α) M] [Module K M] [IsScalarTower K (UD α) M]

omit [Module K M] [IsScalarTower K (UD α) M] in
theorem genD_smul_smul (x y : UD α) (w : M) : x • y • w = (x * y) • w := (mul_smul x y w).symm

theorem genD_smul_comm_K (x : UD α) (c : K) (w : M) : x • c • w = c • x • w :=
  smul_algebra_smul_comm c x w

theorem hasWeightD_apply {lam : Fin 3 → K} {w : M} (h : HasWeightD α lam w) (i : Fin 3) :
    genD α (.H i) • w = lam i • w := by
  rw [h i, algebraMap_smul]

end Module

/-! ### The highest weight vector of the Verma module -/

section Verma

variable (lam : Fin 3 → K)

theorem smul_hwvD (x : UD α) : x • hwvD α lam = Submodule.Quotient.mk x := by
  unfold hwvD
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

theorem isPrimitiveD_hwvD : IsPrimitiveD α (hwvD α lam) := by
  intro g hg
  rw [smul_hwvD, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨g, hg, rfl⟩)

theorem hasWeightD_hwvD : HasWeightD α lam (hwvD α lam) := by
  intro i
  rw [smul_hwvD, smul_hwvD, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)

end Verma

end OddSingularVector
