/-
Proposition 9.3 of the paper for `sl(m|n)`, `m ≠ n` (`Challenge/Sl.lean`), from the results for
`gl(m|n)` through the isomorphism `slVermaEquiv : VermaSl lam ≅ Verma lam` of `Usl`-modules.

* `sl_singular_aux`: `S v_λ⁺` lies in the image of `Usl` (`S_mem_UslAux`), so it is `x • hwvSl lam`
  for `x = S`; non-zero, primitive and of weight `λ - β` by `S_smul_hwv_ne_zero'`,
  `isPrimitive_S_smul`, `hasWeight_S_smul`. A primitive vector of `sl`-weight `λ - β` of `VermaSl lam`
  goes to a primitive vector of `gl`-weight `λ - β` of `Verma lam` (`∑ (λ - β) = ∑ λ`, and `I` acts by
  `∑ λ` there), so it is a multiple of `S v_λ⁺` by `unique_of_primitive`.
* `sl_hom_aux`: the universal property `vermaSlLift`.
* `sl_off_aux`, `sl_hom_off_aux`: from `primitive_eq_zero_off`.
-/
import OddSingularVector.Sl.Verma

namespace OddSingularVector

universe u

variable {K : Type u} [Field K] {m n : ℕ}

theorem hasWeight_of_sl (hD : (m : K) ≠ n) (lam : Idx m n → K) (p q : Idx m n)
    {w : VermaSl lam} (hwt : HasWeightSl K (shift lam p q) w) :
    HasWeight K (shift lam p q) (slToVerma lam w) :=
  hasWeight_of_hsl_sl hD (idSl_smul_verma lam _) (sum_shift_sl lam p q)
    (hsl_smul_of_sl (slToVerma lam) hwt)

theorem sl_singular_aux [CharZero K] (hD : (m : K) ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (lam : Idx m n → K) (hlam : Atypical lam p q) :
    ∃ x : Usl K m n, (x : U K m n) = S lam p q ∧ x • hwvSl lam ≠ 0 ∧
      IsPrimitiveSl K m n (x • hwvSl lam) ∧ HasWeightSl K (shift lam p q) (x • hwvSl lam) ∧
      ∀ w : VermaSl lam, IsPrimitiveSl K m n w → HasWeightSl K (shift lam p q) w →
        ∃ c : K, w = algebraMap K (Usl K m n) c • (x • hwvSl lam) := by
  have hpq : p ≠ q := Fin.ne_of_val_ne (by omega)
  let x : Usl K m n := ⟨S lam p q, S_mem_UslAux p q hpq lam⟩
  have hex : slToVerma lam (x • hwvSl lam) = S lam p q • hwv lam := by
    rw [map_smul, slToVerma_hwvSl, Subalgebra.smul_def]
  refine ⟨x, rfl, ?_, ?_, ?_, ?_⟩
  · intro h
    apply S_smul_hwv_ne_zero' lam (lt_of_lt_of_le hp hq)
    rw [← hex, h, map_zero]
  · apply isPrimitiveSl_of_gl (slToVerma lam) (slToVerma_inj hD lam)
    rw [hex]
    exact isPrimitive_S_smul hp hq hlam (isPrimitive_hwv lam) (hasWeight_hwv lam)
  · apply hasWeightSl_of_gl (slToVerma lam) (slToVerma_inj hD lam)
    rw [hex]
    exact hasWeight_S_smul hp hq (hasWeight_hwv lam)
  · intro w hw hwt
    obtain ⟨c, hc⟩ := unique_of_primitive lam hp hq hlam (isPrimitive_of_sl (slToVerma lam) hw)
      (hasWeight_of_sl hD lam p q hwt)
    refine ⟨c, slToVerma_inj hD lam ?_⟩
    rw [hc, map_smul, hex, algebraMap_smul_sl]

theorem isPrimitiveSl_map_hwvSl {W : Type u} [AddCommGroup W] [Module (Usl K m n) W]
    (mu : Idx m n → K) (g : VermaSl mu →ₗ[Usl K m n] W) : IsPrimitiveSl K m n (g (hwvSl mu)) := by
  intro i j y hij hy
  rw [← map_smul, isPrimitiveSl_hwvSl mu i j y hij hy, map_zero]

theorem hasWeightSl_map_hwvSl {W : Type u} [AddCommGroup W] [Module (Usl K m n) W]
    (mu : Idx m n → K) (g : VermaSl mu →ₗ[Usl K m n] W) : HasWeightSl K mu (g (hwvSl mu)) := by
  intro i j y hy
  rw [← map_smul, hasWeightSl_hwvSl mu i j y hy, map_smul]

theorem sl_hom_aux [CharZero K] (hD : (m : K) ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (lam : Idx m n → K) (hlam : Atypical lam p q) :
    ∃ f : VermaSl (shift lam p q) →ₗ[Usl K m n] VermaSl lam, f ≠ 0 ∧
      ∀ g : VermaSl (shift lam p q) →ₗ[Usl K m n] VermaSl lam,
        ∃ c : K, ∀ x, g x = algebraMap K (Usl K m n) c • f x := by
  obtain ⟨x, -, hx0, hxP, hxW, huniq⟩ := sl_singular_aux hD p q hp hq lam hlam
  refine ⟨vermaSlLift (shift lam p q) (x • hwvSl lam) hxP hxW, ?_, ?_⟩
  · intro h
    apply hx0
    rw [← vermaSlLift_hwvSl (shift lam p q) _ hxP hxW, h, LinearMap.zero_apply]
  · intro g
    obtain ⟨c, hc⟩ := huniq _ (isPrimitiveSl_map_hwvSl _ g) (hasWeightSl_map_hwvSl _ g)
    refine ⟨c, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [mk_eq_smul_hwvSl, map_smul, map_smul, hc, vermaSlLift_hwvSl, ← mul_smul,
      ← Algebra.commutes, mul_smul]

theorem sl_off_aux [CharZero K] (hD : (m : K) ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (lam : Idx m n → K) (hlam : ¬ Atypical lam p q) (w : VermaSl lam)
    (hw : IsPrimitiveSl K m n w) (hwt : HasWeightSl K (shift lam p q) w) : w = 0 := by
  apply slToVerma_inj hD lam
  rw [map_zero]
  exact primitive_eq_zero_off lam hp hq hlam (isPrimitive_of_sl (slToVerma lam) hw)
    (hasWeight_of_sl hD lam p q hwt)

theorem sl_hom_off_aux [CharZero K] (hD : (m : K) ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (lam : Idx m n → K) (hlam : ¬ Atypical lam p q)
    (f : VermaSl (shift lam p q) →ₗ[Usl K m n] VermaSl lam) : f = 0 := by
  have hf : f (hwvSl (shift lam p q)) = 0 :=
    sl_off_aux hD p q hp hq lam hlam _ (isPrimitiveSl_map_hwvSl _ f) (hasWeightSl_map_hwvSl _ f)
  refine LinearMap.ext fun z => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [mk_eq_smul_hwvSl, map_smul, hf, smul_zero, LinearMap.zero_apply]

theorem sl_restriction_aux (hD : (m : K) ≠ n) (lam : Idx m n → K) :
    ∃ e : VermaSl lam ≃ₗ[Usl K m n] Verma lam, e (hwvSl lam) = hwv lam :=
  ⟨slVermaEquiv hD lam, slToVerma_hwvSl lam⟩

theorem hwvSl_ne_zero_aux (lam : Idx m n → K) : hwvSl lam ≠ 0 := by
  intro h
  apply hwv_ne_zero' lam
  rw [← slToVerma_hwvSl lam, h, map_zero]

end OddSingularVector
