/-
The Verma module of `gl(m|n)`, restricted to `Usl`, is the Verma module of `sl(m|n)` (`m ≠ n`).

* `TSl lam = I - ∑_k λ_k` acts by zero on `M(λ)` (`TSl_smul_verma`: it is central and kills `v_λ⁺`), so
  `contrSl lam x` and `x` act in the same way on `M(λ)` (`contrSl_smul_verma`).
* `slToVerma lam : VermaSl lam → Verma lam`, `[x] ↦ x v_λ⁺`, is `Usl`-linear (`hsl i j` acts on `v_λ⁺`
  by `λ_i - (-1)^{|i|+|j|} λ_j`). It is surjective because `x v_λ⁺ = contrSl lam x · v_λ⁺` with
  `contrSl lam x ∈ Usl` (`slToVerma_surj`), and injective because the contraction maps `vermaIdeal lam`
  into `vermaIdealSl lam` (`codContrSl_mem_ideal`: `E_{i,i} - λ_i` goes to
  `(m - n)⁻¹ ∑_j s_j (hsl i j - λ(hsl i j))`) and is the identity on `Usl` (`slToVerma_inj`).
* Weights: on `M(λ)`, `I` acts by `∑_k λ_k`; a vector with the `hsl`-weights of `μ`, `∑ μ = ∑ λ`, has
  the `gl(m|n)`-weight `μ` (`hasWeight_of_hsl_sl`). Primitivity and weights pass along `Usl`-linear
  maps (`isPrimitive_of_sl`, `hsl_smul_of_sl`, `isPrimitiveSl_of_gl`, `hasWeightSl_of_gl`).
* `vermaSlLift`: the universal property of `VermaSl`.
* `S_mem_UslAux`: `S lam p q ∈ Usl` for `p ≠ q` (consecutive positions of each chain differ).
-/
import OddSingularVector.Sl.Basic

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] {m n : ℕ}

/-! ### `T` acts by zero on `M(λ)` -/

theorem mk_eq_smul_hwv_sl (lam : Idx m n → K) (a : U K m n) :
    (Submodule.Quotient.mk a : Verma lam) = a • hwv lam := by
  unfold hwv
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

theorem TSl_smul_hwv (lam : Idx m n → K) : TSl lam • hwv lam = 0 := by
  unfold TSl idSl
  rw [sub_smul, Finset.sum_smul]
  simp only [E_diag_smul_hwv, algebraMap_smul]
  rw [← Finset.sum_smul, sub_self]

theorem TSl_smul_verma (lam : Idx m n → K) (v : Verma lam) : TSl lam • v = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [mk_eq_smul_hwv_sl, ← mul_smul, TSl_comm, mul_smul, TSl_smul_hwv, smul_zero]

theorem idSl_smul_verma (lam : Idx m n → K) (v : Verma lam) :
    idSl K m n • v = (∑ k, lam k) • v := by
  have h := TSl_smul_verma lam v
  rw [TSl, sub_smul, sub_eq_zero, algebraMap_smul] at h
  exact h

theorem contrSl_smul_verma (lam : Idx m n → K) (x : U K m n) (v : Verma lam) :
    contrSl lam x • v = x • v := by
  obtain ⟨a, ha⟩ := sub_contrSl lam x
  have h : (x - contrSl lam x) • v = 0 := by rw [ha, mul_smul, TSl_smul_verma, smul_zero]
  rw [sub_smul, sub_eq_zero] at h
  exact h.symm

/-! ### Weights -/

section Module

variable {M : Type v} [AddCommGroup M] [Module (U K m n) M] [Module K M]
  [IsScalarTower K (U K m n) M]

theorem hsl_smul_of_hasWeight_sl {mu : Idx m n → K} {w : M} (hw : HasWeight K mu w)
    (i j : Idx m n) : hsl K i j • w = (mu i - par K i j * mu j) • w := by
  rw [hasWeight_iff] at hw
  rw [hsl, sub_smul, smul_assoc, hw i, hw j, smul_smul, sub_smul]

/-- A vector on which `I` acts by `σ = ∑ μ` and each `hsl i j` acts by `μ_i - (-1)^{|i|+|j|} μ_j` has
weight `μ` (`m ≠ n`). -/
theorem hasWeight_of_hsl_sl (hD : (m : K) ≠ n) {mu : Idx m n → K} {w : M} {σ : K}
    (hI : idSl K m n • w = σ • w) (hσ : ∑ k, mu k = σ)
    (hh : ∀ i j : Idx m n, hsl K i j • w = (mu i - par K i j * mu j) • w) :
    HasWeight K mu w := by
  rw [hasWeight_iff]
  intro i
  have e : E K i i = (E K i i - cSl K m n i • idSl K m n) + cSl K m n i • idSl K m n := by abel
  have h1 : (∑ j : Idx m n, sgIdx K j • hsl K i j) • w
      = (∑ j : Idx m n, sgIdx K j * (mu i - par K i j * mu j)) • w := by
    rw [Finset.sum_smul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_assoc, hh, smul_smul]
  rw [e, add_smul, diag_sub_idSl hD, smul_assoc, h1, smul_smul, sum_sgIdx_hsl_sl hD, smul_assoc,
    hI, smul_smul, ← add_smul, hσ]
  congr 1
  ring

end Module

/-- The weight `λ - β` has the same sum as `λ`. -/
theorem sum_shift_sl (lam : Idx m n → K) (p q : Idx m n) :
    ∑ k, shift lam p q k = ∑ k, lam k := by
  simp [shift, Finset.sum_add_distrib, Finset.sum_sub_distrib]

section Transfer

variable {V : Type v} [AddCommGroup V] [Module (Usl K m n) V]
  {N : Type v} [AddCommGroup N] [Module (U K m n) N] [Module K N] [IsScalarTower K (U K m n) N]

omit [Module K N] [IsScalarTower K (U K m n) N] in
theorem isPrimitive_of_sl (e : V →ₗ[Usl K m n] N) {w : V} (hw : IsPrimitiveSl K m n w) :
    IsPrimitive K m n (e w) := by
  intro i j hij
  have h := hw i j ⟨E K i j, E_mem_Usl_sl (ne_of_lt hij)⟩ hij rfl
  calc E K i j • e w = (⟨E K i j, E_mem_Usl_sl (ne_of_lt hij)⟩ : Usl K m n) • e w := rfl
    _ = e ((⟨E K i j, E_mem_Usl_sl (ne_of_lt hij)⟩ : Usl K m n) • w) := (map_smul e _ w).symm
    _ = 0 := by rw [h, map_zero]

theorem algebraMap_smul_sl (c : K) (v : N) : algebraMap K (Usl K m n) c • v = c • v := by
  rw [Subalgebra.smul_def, Subalgebra.coe_algebraMap, algebraMap_smul]

theorem hsl_smul_of_sl (e : V →ₗ[Usl K m n] N) {mu : Idx m n → K} {w : V}
    (hw : HasWeightSl K mu w) (i j : Idx m n) :
    hsl K i j • e w = (mu i - par K i j * mu j) • e w := by
  have h := hw i j ⟨hsl K i j, hsl_mem_UslAux i j⟩ rfl
  calc hsl K i j • e w = (⟨hsl K i j, hsl_mem_UslAux i j⟩ : Usl K m n) • e w := rfl
    _ = e ((⟨hsl K i j, hsl_mem_UslAux i j⟩ : Usl K m n) • w) := (map_smul e _ w).symm
    _ = algebraMap K (Usl K m n) (mu i - par K i j * mu j) • e w := by rw [h, map_smul]
    _ = (mu i - par K i j * mu j) • e w := algebraMap_smul_sl _ _

omit [Module K N] [IsScalarTower K (U K m n) N] in
theorem isPrimitiveSl_of_gl (e : V →ₗ[Usl K m n] N) (he : Function.Injective e) {w : V}
    (hw : IsPrimitive K m n (e w)) : IsPrimitiveSl K m n w := by
  intro i j x hij hx
  apply he
  rw [map_smul, map_zero, Subalgebra.smul_def, hx]
  exact hw i j hij

theorem hasWeightSl_of_gl (e : V →ₗ[Usl K m n] N) (he : Function.Injective e) {mu : Idx m n → K}
    {w : V} (hw : HasWeight K mu (e w)) : HasWeightSl K mu w := by
  intro i j x hx
  apply he
  rw [map_smul, map_smul, Subalgebra.smul_def, hx, algebraMap_smul_sl]
  exact hsl_smul_of_hasWeight_sl hw i j

end Transfer

/-! ### The map `VermaSl lam → Verma lam` -/

/-- `VermaSl lam → Verma lam`, `[x] ↦ x v_λ⁺`. -/
noncomputable def slToVerma (lam : Idx m n → K) : VermaSl lam →ₗ[Usl K m n] Verma lam :=
  (vermaIdealSl lam).liftQ (LinearMap.toSpanSingleton (Usl K m n) (Verma lam) (hwv lam)) (by
    unfold vermaIdealSl
    rw [Submodule.span_le]
    rintro x (⟨i, j, hij, hx⟩ | ⟨i, j, hx⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
        Subalgebra.smul_def, hx]
      exact E_smul_hwv_of_lt lam hij
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
        Subalgebra.smul_def, hx, sub_smul, sub_eq_zero, algebraMap_smul]
      exact hsl_smul_of_hasWeight_sl (hasWeight_hwv lam) i j)

theorem slToVerma_mk (lam : Idx m n → K) (x : Usl K m n) :
    slToVerma lam (Submodule.Quotient.mk x) = (x : U K m n) • hwv lam := by
  unfold slToVerma
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, Subalgebra.smul_def]

theorem slToVerma_hwvSl (lam : Idx m n → K) : slToVerma lam (hwvSl lam) = hwv lam := by
  unfold hwvSl
  rw [slToVerma_mk, OneMemClass.coe_one, one_smul]

theorem slToVerma_surj (hD : (m : K) ≠ n) (lam : Idx m n → K) :
    Function.Surjective (slToVerma lam) := by
  intro v
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine ⟨Submodule.Quotient.mk ⟨contrSl lam a, contrSl_mem hD lam a⟩, ?_⟩
  rw [slToVerma_mk, mk_eq_smul_hwv_sl]
  exact contrSl_smul_verma lam a (hwv lam)

/-- The contraction, as an algebra map `U → Usl`. -/
noncomputable def codContrSl (hD : (m : K) ≠ n) (lam : Idx m n → K) : U K m n →ₐ[K] Usl K m n :=
  (contrSl lam).codRestrict (Usl K m n) (contrSl_mem hD lam)

theorem codContrSl_coe (hD : (m : K) ≠ n) (lam : Idx m n → K) (x : U K m n) :
    (codContrSl hD lam x : U K m n) = contrSl lam x := rfl

theorem contrSl_diag_gen (hD : (m : K) ≠ n) (lam : Idx m n → K) (i : Idx m n) :
    contrSl lam (E K i i - algebraMap K (U K m n) (lam i))
      = ∑ j : Idx m n, (((m : K) - n)⁻¹ * sgIdx K j) •
          (hsl K i j - algebraMap K (U K m n) (lam i - par K i j * lam j)) := by
  have h1 : ∀ j : Idx m n, (((m : K) - n)⁻¹ * sgIdx K j) •
      (hsl K i j - algebraMap K (U K m n) (lam i - par K i j * lam j))
        = ((m : K) - n)⁻¹ • (sgIdx K j • hsl K i j) - algebraMap K (U K m n)
            (((m : K) - n)⁻¹ * (sgIdx K j * (lam i - par K i j * lam j))) := fun j => by
    rw [smul_sub, mul_smul, Algebra.smul_def (((m : K) - n)⁻¹ * sgIdx K j), ← map_mul,
      mul_assoc ((m : K) - n)⁻¹]
  rw [map_sub, AlgHom.commutes, contrSl_E, genSl_diag, diag_sub_idSl hD,
    Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, ← Finset.smul_sum, ← map_sum,
    ← Finset.mul_sum, sum_sgIdx_hsl_sl hD lam i, map_sub]
  abel

/-- The generator `hsl i j - λ(hsl i j)` of `vermaIdealSl lam`. -/
def genIdealSl (lam : Idx m n → K) (i j : Idx m n) : Usl K m n :=
  ⟨hsl K i j - algebraMap K (U K m n) (lam i - par K i j * lam j),
    sub_mem (hsl_mem_UslAux i j) (Subalgebra.algebraMap_mem _ _)⟩

theorem genIdealSl_mem (lam : Idx m n → K) (i j : Idx m n) :
    genIdealSl lam i j ∈ vermaIdealSl lam :=
  Submodule.subset_span (Or.inr ⟨i, j, rfl⟩)

/-- The contraction maps `vermaIdeal lam` into `vermaIdealSl lam`. -/
theorem codContrSl_mem_ideal (hD : (m : K) ≠ n) (lam : Idx m n → K) {y : U K m n}
    (hy : y ∈ vermaIdeal lam) : codContrSl hD lam y ∈ vermaIdealSl lam := by
  unfold vermaIdeal at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩
    · exact Submodule.subset_span (Or.inl ⟨i, j, hij, contrSl_E_of_ne lam (ne_of_lt hij)⟩)
    · have key : codContrSl hD lam (E K i i - algebraMap K (U K m n) (lam i))
          = ∑ j : Idx m n, (((m : K) - n)⁻¹ * sgIdx K j) • genIdealSl lam i j := by
        apply Subtype.ext
        rw [codContrSl_coe, contrSl_diag_gen hD]
        simp [genIdealSl]
      rw [key]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_of_tower_mem _ _ (genIdealSl_mem lam i j)
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul]
    exact (vermaIdealSl lam).smul_mem _ hx

theorem slToVerma_inj (hD : (m : K) ≠ n) (lam : Idx m n → K) :
    Function.Injective (slToVerma lam) := by
  rw [← LinearMap.ker_eq_bot]
  unfold slToVerma
  apply Submodule.ker_liftQ_eq_bot
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Subalgebra.smul_def,
    ← mk_eq_smul_hwv_sl, Submodule.Quotient.mk_eq_zero] at hx
  have h := codContrSl_mem_ideal hD lam hx
  have e : codContrSl hD lam (x : U K m n) = x := Subtype.ext (contrSl_of_mem lam x.2)
  rwa [e] at h

/-- **`VermaSl lam ≅ Verma lam` as `Usl`-modules** (`m ≠ n`). -/
noncomputable def slVermaEquiv (hD : (m : K) ≠ n) (lam : Idx m n → K) :
    VermaSl lam ≃ₗ[Usl K m n] Verma lam :=
  LinearEquiv.ofBijective (slToVerma lam) ⟨slToVerma_inj hD lam, slToVerma_surj hD lam⟩

theorem slVermaEquiv_apply (hD : (m : K) ≠ n) (lam : Idx m n → K) (w : VermaSl lam) :
    slVermaEquiv hD lam w = slToVerma lam w := rfl

/-! ### The highest weight vector of `VermaSl` and the universal property -/

theorem mk_eq_smul_hwvSl (lam : Idx m n → K) (a : Usl K m n) :
    (Submodule.Quotient.mk a : VermaSl lam) = a • hwvSl lam := by
  unfold hwvSl
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

theorem isPrimitiveSl_hwvSl (lam : Idx m n → K) : IsPrimitiveSl K m n (hwvSl lam) := by
  intro i j x hij hx
  rw [← mk_eq_smul_hwvSl, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨i, j, hij, hx⟩)

theorem hasWeightSl_hwvSl (lam : Idx m n → K) : HasWeightSl K lam (hwvSl lam) := by
  intro i j x hx
  rw [← mk_eq_smul_hwvSl, ← mk_eq_smul_hwvSl, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  refine Submodule.subset_span (Or.inr ⟨i, j, ?_⟩)
  rw [Subalgebra.coe_sub, hx, Subalgebra.coe_algebraMap]

/-- The universal property of `VermaSl mu`. -/
noncomputable def vermaSlLift {W : Type v} [AddCommGroup W] [Module (Usl K m n) W]
    (mu : Idx m n → K) (v : W) (hv : IsPrimitiveSl K m n v) (hw : HasWeightSl K mu v) :
    VermaSl mu →ₗ[Usl K m n] W :=
  (vermaIdealSl mu).liftQ (LinearMap.toSpanSingleton (Usl K m n) W v) (by
    unfold vermaIdealSl
    rw [Submodule.span_le]
    rintro x (⟨i, j, hij, hx⟩ | ⟨i, j, hx⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hv i j x hij hx
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      have hy : ((x + algebraMap K (Usl K m n) (mu i - par K i j * mu j) : Usl K m n) : U K m n)
          = hsl K i j := by
        rw [Subalgebra.coe_add, hx, Subalgebra.coe_algebraMap, sub_add_cancel]
      have h := hw i j _ hy
      rw [add_smul] at h
      exact add_eq_right.mp h)

theorem vermaSlLift_hwvSl {W : Type v} [AddCommGroup W] [Module (Usl K m n) W]
    (mu : Idx m n → K) (v : W) (hv : IsPrimitiveSl K m n v) (hw : HasWeightSl K mu v) :
    vermaSlLift mu v hv hw (hwvSl mu) = v := by
  unfold vermaSlLift hwvSl
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-! ### `S ∈ Usl` -/

theorem HH_desc_mem_sl (c : Idx m n → K) (p : Idx m n) :
    ∀ (k : ℕ) (x : Idx m n), (p : ℕ) + k < x → HH c p (desc p k) x ∈ Usl K m n := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [desc, HH_nil]
    exact E_mem_Usl_sl (Fin.ne_of_val_ne (by omega))
  | succ k ih =>
    intro x hx
    have hr : (p : ℕ) + k + 1 < m + n := by have := x.isLt; omega
    have hrv : ((posOr p ((p : ℕ) + k + 1) : Idx m n) : ℕ) = (p : ℕ) + k + 1 := posOr_val hr
    simp only [desc, HH_cons]
    exact add_mem (Subalgebra.smul_mem _ (ih x (by omega)) _)
      (mul_mem (E_mem_Usl_sl (Fin.ne_of_val_ne (by omega))) (ih _ (by omega)))

/-- `S lam p q ∈ Usl` for `p ≠ q`. -/
theorem S_mem_UslAux (p q : Idx m n) (hpq : p ≠ q) (lam : Idx m n → K) :
    S lam p q ∈ Usl K m n := by
  rw [S_eq_HH]
  rcases lt_or_gt_of_ne hpq with h | h
  · rw [Fin.lt_def] at h
    rw [sort_Ioo p ((q : ℕ) - p - 1) q (by omega)]
    exact HH_desc_mem_sl _ p _ q (by omega)
  · have : Finset.Ioo p q = ∅ := Finset.Ioo_eq_empty (not_lt.mpr h.le)
    rw [this, Finset.sort_empty, HH_nil]
    exact E_mem_Usl_sl (Ne.symm hpq)

end OddSingularVector
