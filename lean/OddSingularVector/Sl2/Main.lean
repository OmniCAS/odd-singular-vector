/-
Proposition 9.3 of the paper for `sl(m|n)`, `m ≠ n`, with the second Borel subalgebra (the odd positions
first; `Challenge/SlSecond.lean`), from the certified results for `gl(m|n)` with that Borel subalgebra
(`GlSecond/Main.lean`) through the isomorphism `vermaEquivSl2 : VermaSl2 lam ≅ Verma2 lam` of `Usl`-modules
(`Sl2/Verma.lean`). The same argument as `Sl/Main.lean`.

* `sl2_singular_aux`: `S2 v_λ⁺` lies in the image of `Usl` (`S2_mem_UslAux_Sl2`), so it is `x • hwvSl2 lam`
  for `x = S2`; non-zero, primitive and of weight `λ - β` by `ne_zero_Gl2`, `primitive_Gl2`, `weight_Gl2`.
  A primitive vector of `sl`-weight `λ - β` of `VermaSl2 lam` goes to a primitive vector of `gl`-weight
  `λ - β` of `Verma2 lam` (`∑ (λ - β) = ∑ λ`, and `I` acts by `∑ λ` there), so it is a multiple of
  `S2 v_λ⁺` by `unique_Gl2`.
* `sl2_hom_aux`: the universal property `vermaSl2Lift`.
* `sl2_off_aux`, `sl2_hom_off_aux`: from `off_Gl2`.
-/
import OddSingularVector.Sl2.Verma
import OddSingularVector.GlSecond.Main

namespace OddSingularVector

universe u

variable {K : Type u} [Field K] {m n : ℕ}

/-- The weight `λ - β` has the same sum as `λ`. -/
theorem sum_shift2_Sl2 (lam : Idx m n → K) (p q : Idx m n) :
    ∑ k, shift2 lam p q k = ∑ k, lam k := by
  simp [shift2, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem hasWeight_of_Sl2 (hD : (m : K) ≠ n) (lam : Idx m n → K) (p q : Idx m n)
    {w : VermaSl2 lam} (hwt : HasWeightSl K (shift2 lam p q) w) :
    HasWeight K (shift2 lam p q) (toVermaSl2 lam w) :=
  hasWeight_of_hsl_sl hD (idSl_smul_verma2_Sl2 lam _) (sum_shift2_Sl2 lam p q)
    (hsl_smul_of_sl (toVermaSl2 lam) hwt)

theorem sl2_singular_aux [CharZero K] (hD : (m : K) ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (lam : Idx m n → K) (hlam : Atypical2 lam p q) :
    ∃ x : Usl K m n, (x : U K m n) = S2 lam p q ∧ x • hwvSl2 lam ≠ 0 ∧
      IsPrimitiveSl2 K m n (x • hwvSl2 lam) ∧ HasWeightSl K (shift2 lam p q) (x • hwvSl2 lam) ∧
      ∀ w : VermaSl2 lam, IsPrimitiveSl2 K m n w → HasWeightSl K (shift2 lam p q) w →
        ∃ c : K, w = algebraMap K (Usl K m n) c • (x • hwvSl2 lam) := by
  let x : Usl K m n := ⟨S2 lam p q, S2_mem_UslAux_Sl2 p q hp hq lam⟩
  have hex : toVermaSl2 lam (x • hwvSl2 lam) = S2 lam p q • hwv2 lam := by
    rw [map_smul, toVermaSl2_hwvSl2, Subalgebra.smul_def]
  refine ⟨x, rfl, ?_, ?_, ?_, ?_⟩
  · intro h
    apply ne_zero_Gl2 hp hq lam
    rw [← hex, h, map_zero]
  · apply isPrimitiveSl2_of_gl2 (toVermaSl2 lam) (toVermaSl2_inj hD lam)
    rw [hex]
    exact primitive_Gl2 hp hq hlam
  · apply hasWeightSl_of_gl (toVermaSl2 lam) (toVermaSl2_inj hD lam)
    rw [hex]
    exact weight_Gl2 hp hq lam
  · intro w hw hwt
    obtain ⟨c, hc⟩ := unique_Gl2 hp hq hlam _ (isPrimitive2_of_Sl2 (toVermaSl2 lam) hw)
      (hasWeight_of_Sl2 hD lam p q hwt)
    refine ⟨c, toVermaSl2_inj hD lam ?_⟩
    rw [hc, map_smul, hex, algebraMap_smul_sl, algebraMap_smul]

theorem isPrimitiveSl2_map_hwvSl2 {W : Type u} [AddCommGroup W] [Module (Usl K m n) W]
    (mu : Idx m n → K) (g : VermaSl2 mu →ₗ[Usl K m n] W) :
    IsPrimitiveSl2 K m n (g (hwvSl2 mu)) := by
  intro i j y hij hy
  rw [← map_smul, isPrimitiveSl2_hwvSl2 mu i j y hij hy, map_zero]

theorem hasWeightSl_map_hwvSl2 {W : Type u} [AddCommGroup W] [Module (Usl K m n) W]
    (mu : Idx m n → K) (g : VermaSl2 mu →ₗ[Usl K m n] W) : HasWeightSl K mu (g (hwvSl2 mu)) := by
  intro i j y hy
  rw [← map_smul, hasWeightSl_hwvSl2 mu i j y hy, map_smul]

theorem sl2_hom_aux [CharZero K] (hD : (m : K) ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (lam : Idx m n → K) (hlam : Atypical2 lam p q) :
    ∃ f : VermaSl2 (shift2 lam p q) →ₗ[Usl K m n] VermaSl2 lam, f ≠ 0 ∧
      ∀ g : VermaSl2 (shift2 lam p q) →ₗ[Usl K m n] VermaSl2 lam,
        ∃ c : K, ∀ x, g x = algebraMap K (Usl K m n) c • f x := by
  obtain ⟨x, -, hx0, hxP, hxW, huniq⟩ := sl2_singular_aux hD p q hp hq lam hlam
  refine ⟨vermaSl2Lift (shift2 lam p q) (x • hwvSl2 lam) hxP hxW, ?_, ?_⟩
  · intro h
    apply hx0
    rw [← vermaSl2Lift_hwvSl2 (shift2 lam p q) _ hxP hxW, h, LinearMap.zero_apply]
  · intro g
    obtain ⟨c, hc⟩ := huniq _ (isPrimitiveSl2_map_hwvSl2 _ g) (hasWeightSl_map_hwvSl2 _ g)
    refine ⟨c, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [mk_eq_smul_hwvSl2, map_smul, map_smul, hc, vermaSl2Lift_hwvSl2, ← mul_smul,
      ← Algebra.commutes, mul_smul]

theorem sl2_off_aux [CharZero K] (hD : (m : K) ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (lam : Idx m n → K) (hlam : ¬ Atypical2 lam p q) (w : VermaSl2 lam)
    (hw : IsPrimitiveSl2 K m n w) (hwt : HasWeightSl K (shift2 lam p q) w) : w = 0 := by
  apply toVermaSl2_inj hD lam
  rw [map_zero]
  exact off_Gl2 hp hq hlam _ (isPrimitive2_of_Sl2 (toVermaSl2 lam) hw)
    (hasWeight_of_Sl2 hD lam p q hwt)

theorem sl2_hom_off_aux [CharZero K] (hD : (m : K) ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (lam : Idx m n → K) (hlam : ¬ Atypical2 lam p q)
    (f : VermaSl2 (shift2 lam p q) →ₗ[Usl K m n] VermaSl2 lam) : f = 0 := by
  have hf : f (hwvSl2 (shift2 lam p q)) = 0 :=
    sl2_off_aux hD p q hp hq lam hlam _ (isPrimitiveSl2_map_hwvSl2 _ f)
      (hasWeightSl_map_hwvSl2 _ f)
  refine LinearMap.ext fun z => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [mk_eq_smul_hwvSl2, map_smul, hf, smul_zero, LinearMap.zero_apply]

theorem sl2_restriction_aux (hD : (m : K) ≠ n) (lam : Idx m n → K) :
    ∃ e : VermaSl2 lam ≃ₗ[Usl K m n] Verma2 lam, e (hwvSl2 lam) = hwv2 lam :=
  ⟨vermaEquivSl2 hD lam, toVermaSl2_hwvSl2 lam⟩

theorem hwvSl2_ne_zero_aux (lam : Idx m n → K) : hwvSl2 lam ≠ 0 := by
  intro h
  apply hwv2_ne_zero_Gl2 lam
  rw [← toVermaSl2_hwvSl2 lam, h, map_zero]

end OddSingularVector
