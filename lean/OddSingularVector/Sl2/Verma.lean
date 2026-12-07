/-
The Verma module of `gl(m|n)` for the second Borel subalgebra (the odd positions first,
`Defs/GLSecond.lean`), restricted to `Usl`, is the Verma module `VermaSl2` of `sl(m|n)` for the same
order (`Defs/SLSecond.lean`), `m ≠ n`. The contraction `contrSl lam : U → Usl` of `Sl/Basic.lean`
(it replaces the identity matrix by a scalar) does not depend on the Borel subalgebra, so the argument
of `Sl/Verma.lean` goes through with `place2` in place of the order of the positions.

* `TSl lam = I - ∑_k λ_k` acts by zero on `M_2(λ)` (`TSl_smul_verma2_Sl2`), so `contrSl lam x` and `x`
  act in the same way on `M_2(λ)` (`contrSl_smul_verma2_Sl2`).
* `toVermaSl2 lam : VermaSl2 lam → Verma2 lam`, `[x] ↦ x v_λ⁺`, is `Usl`-linear. It is surjective by the
  contraction (`toVermaSl2_surj`) and injective because the contraction maps `vermaIdeal2 lam` into
  `vermaIdealSl2 lam` (`codContrSl_mem_ideal_Sl2`) and is the identity on `Usl` (`toVermaSl2_inj`).
* Primitive vectors for `place2` pass along `Usl`-linear maps (`isPrimitive2_of_Sl2`,
  `isPrimitiveSl2_of_gl2`); the weights are handled by the lemmas of `Sl/Verma.lean`.
* `vermaSl2Lift`: the universal property of `VermaSl2`.
* `S2_mem_UslAux_Sl2`: `S2 lam p q ∈ Usl` for `p < m ≤ q`: each `E_J` is the product along a list
  `p, (even positions of J, decreasing), (odd positions of J, decreasing), q` without repetitions
  (`nodup_EJ2_list_Sl2`), so its consecutive entries differ (`chainProd_mem_Usl_Sl2`).
-/
import OddSingularVector.Sl.Verma
import OddSingularVector.GlSecond.Verma
import OddSingularVector.Defs.SLSecond

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] {m n : ℕ}

/-! ### `T` acts by zero on `M_2(λ)` -/

theorem E_diag_smul_hwv2_Sl2 (lam : Idx m n → K) (i : Idx m n) :
    E K i i • hwv2 lam = algebraMap K (U K m n) (lam i) • hwv2 lam :=
  hasWeight_hwv2_Gl2 lam i

theorem TSl_smul_hwv2_Sl2 (lam : Idx m n → K) : TSl lam • hwv2 lam = 0 := by
  unfold TSl idSl
  rw [sub_smul, Finset.sum_smul]
  simp only [E_diag_smul_hwv2_Sl2, algebraMap_smul]
  rw [← Finset.sum_smul, sub_self]

theorem TSl_smul_verma2_Sl2 (lam : Idx m n → K) (v : Verma2 lam) : TSl lam • v = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [← smul_hwv2_Gl2, ← mul_smul, TSl_comm, mul_smul, TSl_smul_hwv2_Sl2, smul_zero]

theorem idSl_smul_verma2_Sl2 (lam : Idx m n → K) (v : Verma2 lam) :
    idSl K m n • v = (∑ k, lam k) • v := by
  have h := TSl_smul_verma2_Sl2 lam v
  rw [TSl, sub_smul, sub_eq_zero, algebraMap_smul] at h
  exact h

theorem contrSl_smul_verma2_Sl2 (lam : Idx m n → K) (x : U K m n) (v : Verma2 lam) :
    contrSl lam x • v = x • v := by
  obtain ⟨a, ha⟩ := sub_contrSl lam x
  have h : (x - contrSl lam x) • v = 0 := by
    rw [ha, mul_smul, TSl_smul_verma2_Sl2, smul_zero]
  rw [sub_smul, sub_eq_zero] at h
  exact h.symm

/-! ### Primitive vectors for `place2` -/

theorem place2_ne_Sl2 {i j : Idx m n} (h : place2 i < place2 j) : i ≠ j := by
  rintro rfl
  exact lt_irrefl _ h

section Transfer

variable {V : Type v} [AddCommGroup V] [Module (Usl K m n) V]
  {N : Type v} [AddCommGroup N] [Module (U K m n) N]

theorem isPrimitive2_of_Sl2 (e : V →ₗ[Usl K m n] N) {w : V} (hw : IsPrimitiveSl2 K m n w) :
    IsPrimitive2 K m n (e w) := by
  intro i j hij
  have h := hw i j ⟨E K i j, E_mem_Usl_sl (place2_ne_Sl2 hij)⟩ hij rfl
  calc E K i j • e w = (⟨E K i j, E_mem_Usl_sl (place2_ne_Sl2 hij)⟩ : Usl K m n) • e w := rfl
    _ = e ((⟨E K i j, E_mem_Usl_sl (place2_ne_Sl2 hij)⟩ : Usl K m n) • w) := (map_smul e _ w).symm
    _ = 0 := by rw [h, map_zero]

theorem isPrimitiveSl2_of_gl2 (e : V →ₗ[Usl K m n] N) (he : Function.Injective e) {w : V}
    (hw : IsPrimitive2 K m n (e w)) : IsPrimitiveSl2 K m n w := by
  intro i j x hij hx
  apply he
  rw [map_smul, map_zero, Subalgebra.smul_def, hx]
  exact hw i j hij

end Transfer

/-! ### The map `VermaSl2 lam → Verma2 lam` -/

/-- `VermaSl2 lam → Verma2 lam`, `[x] ↦ x v_λ⁺`. -/
noncomputable def toVermaSl2 (lam : Idx m n → K) : VermaSl2 lam →ₗ[Usl K m n] Verma2 lam :=
  (vermaIdealSl2 lam).liftQ (LinearMap.toSpanSingleton (Usl K m n) (Verma2 lam) (hwv2 lam)) (by
    unfold vermaIdealSl2
    rw [Submodule.span_le]
    rintro x (⟨i, j, hij, hx⟩ | ⟨i, j, hx⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
        Subalgebra.smul_def, hx]
      exact isPrimitive2_hwv2_Gl2 lam i j hij
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
        Subalgebra.smul_def, hx, sub_smul, sub_eq_zero, algebraMap_smul]
      exact hsl_smul_of_hasWeight_sl (hasWeight_hwv2_Gl2 lam) i j)

theorem toVermaSl2_mk (lam : Idx m n → K) (x : Usl K m n) :
    toVermaSl2 lam (Submodule.Quotient.mk x) = (x : U K m n) • hwv2 lam := by
  unfold toVermaSl2
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, Subalgebra.smul_def]

theorem toVermaSl2_hwvSl2 (lam : Idx m n → K) : toVermaSl2 lam (hwvSl2 lam) = hwv2 lam := by
  unfold hwvSl2
  rw [toVermaSl2_mk, OneMemClass.coe_one, one_smul]

theorem toVermaSl2_surj (hD : (m : K) ≠ n) (lam : Idx m n → K) :
    Function.Surjective (toVermaSl2 lam) := by
  intro v
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine ⟨Submodule.Quotient.mk ⟨contrSl lam a, contrSl_mem hD lam a⟩, ?_⟩
  rw [toVermaSl2_mk, ← smul_hwv2_Gl2]
  exact contrSl_smul_verma2_Sl2 lam a (hwv2 lam)

theorem genIdealSl_mem_Sl2 (lam : Idx m n → K) (i j : Idx m n) :
    genIdealSl lam i j ∈ vermaIdealSl2 lam :=
  Submodule.subset_span (Or.inr ⟨i, j, rfl⟩)

/-- The contraction maps `vermaIdeal2 lam` into `vermaIdealSl2 lam`. -/
theorem codContrSl_mem_ideal_Sl2 (hD : (m : K) ≠ n) (lam : Idx m n → K) {y : U K m n}
    (hy : y ∈ vermaIdeal2 lam) : codContrSl hD lam y ∈ vermaIdealSl2 lam := by
  unfold vermaIdeal2 at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩
    · exact Submodule.subset_span
        (Or.inl ⟨i, j, hij, contrSl_E_of_ne lam (place2_ne_Sl2 hij)⟩)
    · have key : codContrSl hD lam (E K i i - algebraMap K (U K m n) (lam i))
          = ∑ j : Idx m n, (((m : K) - n)⁻¹ * sgIdx K j) • genIdealSl lam i j := by
        apply Subtype.ext
        rw [codContrSl_coe, contrSl_diag_gen hD]
        simp [genIdealSl]
      rw [key]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_of_tower_mem _ _ (genIdealSl_mem_Sl2 lam i j)
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul]
    exact (vermaIdealSl2 lam).smul_mem _ hx

theorem toVermaSl2_inj (hD : (m : K) ≠ n) (lam : Idx m n → K) :
    Function.Injective (toVermaSl2 lam) := by
  rw [← LinearMap.ker_eq_bot]
  unfold toVermaSl2
  apply Submodule.ker_liftQ_eq_bot
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Subalgebra.smul_def,
    smul_hwv2_Gl2, Submodule.Quotient.mk_eq_zero] at hx
  have h := codContrSl_mem_ideal_Sl2 hD lam hx
  have e : codContrSl hD lam (x : U K m n) = x := Subtype.ext (contrSl_of_mem lam x.2)
  rwa [e] at h

/-- **`VermaSl2 lam ≅ Verma2 lam` as `Usl`-modules** (`m ≠ n`). -/
noncomputable def vermaEquivSl2 (hD : (m : K) ≠ n) (lam : Idx m n → K) :
    VermaSl2 lam ≃ₗ[Usl K m n] Verma2 lam :=
  LinearEquiv.ofBijective (toVermaSl2 lam) ⟨toVermaSl2_inj hD lam, toVermaSl2_surj hD lam⟩

theorem vermaEquivSl2_apply (hD : (m : K) ≠ n) (lam : Idx m n → K) (w : VermaSl2 lam) :
    vermaEquivSl2 hD lam w = toVermaSl2 lam w := rfl

/-! ### The highest weight vector of `VermaSl2` and the universal property -/

theorem mk_eq_smul_hwvSl2 (lam : Idx m n → K) (a : Usl K m n) :
    (Submodule.Quotient.mk a : VermaSl2 lam) = a • hwvSl2 lam := by
  unfold hwvSl2
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

theorem isPrimitiveSl2_hwvSl2 (lam : Idx m n → K) : IsPrimitiveSl2 K m n (hwvSl2 lam) := by
  intro i j x hij hx
  rw [← mk_eq_smul_hwvSl2, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨i, j, hij, hx⟩)

theorem hasWeightSl_hwvSl2 (lam : Idx m n → K) : HasWeightSl K lam (hwvSl2 lam) := by
  intro i j x hx
  rw [← mk_eq_smul_hwvSl2, ← mk_eq_smul_hwvSl2, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  refine Submodule.subset_span (Or.inr ⟨i, j, ?_⟩)
  rw [Subalgebra.coe_sub, hx, Subalgebra.coe_algebraMap]

/-- The universal property of `VermaSl2 mu`. -/
noncomputable def vermaSl2Lift {W : Type v} [AddCommGroup W] [Module (Usl K m n) W]
    (mu : Idx m n → K) (v : W) (hv : IsPrimitiveSl2 K m n v) (hw : HasWeightSl K mu v) :
    VermaSl2 mu →ₗ[Usl K m n] W :=
  (vermaIdealSl2 mu).liftQ (LinearMap.toSpanSingleton (Usl K m n) W v) (by
    unfold vermaIdealSl2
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

theorem vermaSl2Lift_hwvSl2 {W : Type v} [AddCommGroup W] [Module (Usl K m n) W]
    (mu : Idx m n → K) (v : W) (hv : IsPrimitiveSl2 K m n v) (hw : HasWeightSl K mu v) :
    vermaSl2Lift mu v hv hw (hwvSl2 mu) = v := by
  unfold vermaSl2Lift hwvSl2
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-! ### `S2 ∈ Usl` -/

/-- A product along a list without repetitions lies in `Usl`. -/
theorem chainProd_mem_Usl_Sl2 (l : List (Idx m n)) (hl : l.Nodup) :
    chainProd K l ∈ Usl K m n := by
  induction l with
  | nil => exact one_mem _
  | cons a t ih =>
    cases t with
    | nil => exact one_mem _
    | cons b t =>
      rw [List.nodup_cons] at hl
      have hab : a ≠ b := by
        rintro rfl
        exact hl.1 (by simp)
      show E K a b * chainProd K (b :: t) ∈ Usl K m n
      exact mul_mem (E_mem_Usl_sl hab) (ih hl.2)

theorem nodup_EJ2_list_Sl2 {p q : Idx m n} (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    {J : Finset (Idx m n)} (hJ : J ⊆ Finset.Ioi q ∪ Finset.Iio p) :
    (p :: ((J.filter fun r : Idx m n => (r : ℕ) < m).sort (· ≥ ·)
      ++ ((J.filter fun r : Idx m n => m ≤ (r : ℕ)).sort (· ≥ ·) ++ [q]))).Nodup := by
  have hJ' : ∀ r ∈ J, q < r ∨ r < p := by
    intro r hr
    have h := hJ hr
    rw [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio] at h
    exact h
  rw [List.nodup_cons, List.nodup_append, List.nodup_append]
  refine ⟨?_, Finset.sort_nodup _ _, ⟨Finset.sort_nodup _ _, List.nodup_singleton _, ?_⟩, ?_⟩
  · intro hmem
    simp only [List.mem_append, Finset.mem_sort, Finset.mem_filter, List.mem_singleton] at hmem
    rcases hmem with ⟨hr, h1⟩ | ⟨hr, h1⟩ | h
    · rcases hJ' p hr with h | h
      · rw [Fin.lt_def] at h
        omega
      · exact lt_irrefl _ h
    · omega
    · have := congrArg Fin.val h
      omega
  · intro a ha b hb hab
    subst hab
    simp only [Finset.mem_sort, Finset.mem_filter, List.mem_singleton] at ha hb
    rw [hb] at ha
    rcases hJ' q ha.1 with h | h
    · exact lt_irrefl _ h
    · rw [Fin.lt_def] at h
      omega
  · intro a ha b hb hab
    subst hab
    simp only [Finset.mem_sort, Finset.mem_filter, List.mem_append, List.mem_singleton] at ha hb
    obtain ⟨_, ha2⟩ := ha
    rcases hb with ⟨_, h2⟩ | h
    · omega
    · rw [h] at ha2
      omega

/-- `S2 lam p q ∈ Usl` for `p < m ≤ q`. -/
theorem S2_mem_UslAux_Sl2 (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → K) : S2 lam p q ∈ Usl K m n := by
  unfold S2
  refine sum_mem fun J hJ => Subalgebra.smul_mem _ ?_ _
  rw [Finset.mem_powerset] at hJ
  unfold EJ2
  exact chainProd_mem_Usl_Sl2 _ (nodup_EJ2_list_Sl2 hp hq hJ)

end OddSingularVector
