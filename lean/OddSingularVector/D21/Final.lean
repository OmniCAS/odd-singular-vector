/-
The statements of `Challenge/D21.lean`, for any field of characteristic zero, given a family of
models `L : LowModelD α F` (`D21/Indep.lean`).

* `WD_ne_zero_of`: `W(λ) v_λ⁺ ≠ 0`;
* `inv_unique_of`: a vector of weight `λ - β` annihilated by `E 1` and `E 2` is a multiple of
  `W(λ) v_λ⁺` (for every `λ`);
* `off_of`: off the hyperplane a vector of weight `λ - β` annihilated by `n⁺` is zero;
* `homD_eq_of_span`, `hom_eq_zero_of_primitiveD`: homomorphisms of Verma modules.
-/
import OddSingularVector.D21.Indep

set_option linter.unusedSimpArgs false

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] [CharZero K] {α : K} {F : Type v} [AddCommGroup F] [Module K F]
  (L : LowModelD α F)

/-! ### More independence -/

theorem E2_F2_F1 {M : Type*} [AddCommGroup M] [Module (UD α) M] [Module K M]
    [IsScalarTower K (UD α) M] {lam : Fin 3 → K} {w : M} (hw : IsPrimitiveD α w)
    (hwt : HasWeightD α lam w) :
    genD α (.E 2) • genD α (.F 2) • genD α (.F 1) • w = lam 2 • genD α (.F 1) • w := by
  rw [smul_E_F, ite_pos' rfl, E_F_ne α (by decide : (2 : Fin 3) ≠ 1), hw (.E 2) trivial,
    smul_zero, smul_zero, zero_add, smul_H_F, ite_neg' (by decide), add_zero,
    hasWeightD_apply α hwt, genD_smul_comm_K]

theorem indep_F {lam : Fin 3 → K} {c : K} {i : Fin 3}
    (h : L.ρ lam (c • genD α (.F i)) L.f₀ = 0) : c = 0 := by
  have h' := low_transfer L ((isLowU_F L i).smul c) h (fun _ => 1)
  rw [smul_assoc] at h'
  have e := congrArg (fun X => genD α (.E i) • X) h'
  simp only [smul_zero] at e
  rw [genD_smul_comm_K, E_F_w α (isPrimitiveD_f₀ L _) (hasWeightD_f₀ L _), smul_smul,
    mul_one] at e
  exact smul_f₀_eq_zero L e

theorem indep_FF {lam : Fin 3 → K} {c : K}
    (h : L.ρ lam (c • (genD α (.F 2) * genD α (.F 1))) L.f₀ = 0) : c = 0 := by
  have h' := low_transfer L (((isLowU_F L 2).mul (isLowU_F L 1)).smul c) h (fun _ => 1)
  rw [smul_assoc, mul_smul] at h'
  have e := congrArg (fun X => genD α (.E 1) • genD α (.E 2) • X) h'
  simp only [smul_zero] at e
  rw [genD_smul_comm_K, genD_smul_comm_K, E2_F2_F1 (isPrimitiveD_f₀ L _) (hasWeightD_f₀ L _),
    genD_smul_comm_K, E_F_w α (isPrimitiveD_f₀ L _) (hasWeightD_f₀ L _), smul_smul, smul_smul,
    mul_one, mul_one] at e
  exact smul_f₀_eq_zero L e

theorem indep_one {lam : Fin 3 → K} {c : K} (h : L.ρ lam (c • (1 : UD α)) L.f₀ = 0) : c = 0 := by
  rw [map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply] at h
  exact smul_f₀_eq_zero L (lam := lam) h

theorem indep_quad {lam : Fin 3 → K} {c₁ c₂ c₃ c₄ : K}
    (h : L.ρ lam (c₁ • (genD α (.F 2) * genD α (.F 1) * genD α (.V ![false, true, true]))
      + c₂ • (genD α (.F 2) * genD α (.V ![false, false, true]))
      + c₃ • (genD α (.F 1) * genD α (.V ![false, true, false]))
      + c₄ • genD α (.V ![false, false, false])) L.f₀ = 0) : c₁ = 0 := by
  have hu : IsLowU L (c₁ • (genD α (.F 2) * genD α (.F 1) * genD α (.V ![false, true, true]))
      + c₂ • (genD α (.F 2) * genD α (.V ![false, false, true]))
      + c₃ • (genD α (.F 1) * genD α (.V ![false, true, false]))
      + c₄ • genD α (.V ![false, false, false])) :=
    (((((isLowU_F L 2).mul (isLowU_F L 1)).mul (isLowU_V L rfl)).smul c₁).add
      (((isLowU_F L 2).mul (isLowU_V L rfl)).smul c₂)).add
      (((isLowU_F L 1).mul (isLowU_V L rfl)).smul c₃) |>.add ((isLowU_V L rfl).smul c₄)
  have key : ∀ μ : K, c₁ * (μ + 1) + c₂ = 0 := by
    intro μ
    have hw := isPrimitiveD_f₀ L ![0, μ, 0]
    have hwt := hasWeightD_f₀ L ![0, μ, 0]
    have h' := low_transfer L hu h ![0, μ, 0]
    simp only [add_smul, smul_assoc, mul_smul] at h'
    have e := congrArg (fun X => genD α (.E 1) • X) h'
    simp only [smul_zero, smul_add] at e
    rw [genD_smul_comm_K, genD_smul_comm_K, genD_smul_comm_K, genD_smul_comm_K,
      E_F_ne α (by decide : (1 : Fin 3) ≠ 2), E_F_V_same α hw hwt (i := 1) rfl,
      E_F_ne α (by decide : (1 : Fin 3) ≠ 2), E_V_false α hw (i := 1) rfl,
      show Function.update ![false, false, true] 1 true = ![false, true, true] by decide,
      E_F_V_same α hw hwt (i := 1) rfl, E_V_false α hw (i := 1) rfl,
      show Function.update ![false, false, false] 1 true = ![false, true, false] by decide,
      genD_smul_comm_K] at e
    have e' : L.ρ ![0, μ, 0] ((c₁ * ((![0, μ, 0] : Fin 3 → K) 1 + 1) + c₂) •
        (genD α (.F 2) * genD α (.V ![false, true, true]))
        + (c₃ * ((![0, μ, 0] : Fin 3 → K) 1 + 1) + c₄) • genD α (.V ![false, true, false]))
        L.f₀ = 0 := by
      change ((c₁ * ((![0, μ, 0] : Fin 3 → K) 1 + 1) + c₂) •
          (genD α (.F 2) * genD α (.V ![false, true, true]))
        + (c₃ * ((![0, μ, 0] : Fin 3 → K) 1 + 1) + c₄) • genD α (.V ![false, true, false])) •
          toF L ![0, μ, 0] L.f₀ = 0
      rw [add_smul, smul_assoc, smul_assoc, mul_smul]
      revert e
      generalize genD α (.F 2) • genD α (.V ![false, true, true]) • toF L ![0, μ, 0] L.f₀ = A
      generalize genD α (.V ![false, true, false]) • toF L ![0, μ, 0] L.f₀ = B
      intro e
      linear_combination (norm := module) e
    have := (indep_pair2 L e').1
    simpa using this
  have k1 := key (-1)
  have k0 := key 0
  simp at k1 k0
  rw [k1, add_zero] at k0
  exact k0

/-! ### `W(λ) v_λ⁺` is never zero -/

include L

theorem WD_ne_zero_of {s : Fin 3 → Bool} (hs0 : s 0 = true) (lam : Fin 3 → K) :
    WD α lam s • hwvD α lam ≠ 0 := by
  intro h0
  have hw := isPrimitiveD_hwvD α lam
  have hwt := hasWeightD_hwvD α lam
  obtain ⟨b₁, b₂, rfl⟩ := exists_vec3 hs0
  cases b₁ <;> cases b₂
  · rw [W_ff] at h0
    have : ((1 : K) • genD α (.V ![false, true, true])) • hwvD α lam = 0 := by
      rw [one_smul]; exact h0
    exact one_ne_zero (indep_V L (rel_model L this))
  · rw [W_ft α hw hwt] at h0
    have : ((2 : K) • (genD α (.F 2) * genD α (.V ![false, true, true]))
        + (-(2 * (lam 2 + 1))) • genD α (.V ![false, true, false])) • hwvD α lam = 0 := by
      rw [add_smul, smul_assoc, smul_assoc, mul_smul, neg_smul, ← sub_eq_add_neg]; exact h0
    exact two_ne_zero (indep_pair2 L (rel_model L this)).1
  · rw [W_tf α hw hwt] at h0
    have : ((2 : K) • (genD α (.F 1) * genD α (.V ![false, true, true]))
        + (-(2 * (lam 1 + 1))) • genD α (.V ![false, false, true])) • hwvD α lam = 0 := by
      rw [add_smul, smul_assoc, smul_assoc, mul_smul, neg_smul, ← sub_eq_add_neg]; exact h0
    exact two_ne_zero (indep_pair1 L (rel_model L this)).1
  · rw [W_tt α hw hwt] at h0
    have : ((4 : K) • (genD α (.F 2) * genD α (.F 1) * genD α (.V ![false, true, true]))
        + (-(4 * (lam 1 + 1))) • (genD α (.F 2) * genD α (.V ![false, false, true]))
        + (-(4 * (lam 2 + 1))) • (genD α (.F 1) * genD α (.V ![false, true, false]))
        + (4 * (lam 1 + 1) * (lam 2 + 1)) • genD α (.V ![false, false, false])) • hwvD α lam
        = 0 := by
      rw [← h0]
      simp only [add_smul, smul_assoc, mul_smul, neg_smul]
      abel
    have := indep_quad L (rel_model L this)
    norm_num at this

/-! ### Uniqueness among the vectors annihilated by `E 1` and `E 2` -/

theorem inv_unique_of {s : Fin 3 → Bool} (hs0 : s 0 = true) {lam : Fin 3 → K}
    {w : VermaD α lam} (hwt : HasWeightD α (shiftD lam s) w) (hE1 : genD α (.E 1) • w = 0)
    (hE2 : genD α (.E 2) • w = 0) : ∃ c : K, w = c • (WD α lam s • hwvD α lam) := by
  have hv := isPrimitiveD_hwvD α lam
  have hvt := hasWeightD_hwvD α lam
  obtain ⟨b₁, b₂, rfl⟩ := exists_vec3 hs0
  cases b₁ <;> cases b₂
  · obtain ⟨c, rfl⟩ := weight_space_ff α lam hwt
    refine ⟨c, ?_⟩
    rw [W_ff]
    simp [uD]
  · obtain ⟨c, d, rfl⟩ := weight_space_ft α lam hwt
    simp only [uD, pow_one, pow_zero, one_smul] at hE2 ⊢
    rw [smul_add, genD_smul_comm_K, genD_smul_comm_K, E_F_V_same α hv hvt (i := 2) rfl,
      E2_V_ftf α hv, smul_smul, ← add_smul] at hE2
    have hd : c * (lam 2 + 1) + d = 0 :=
      indep_V L (rel_model L (by rw [smul_assoc]; exact hE2))
    refine ⟨c / 2, ?_⟩
    rw [W_ft α hv hvt]
    have e : d = -(c * (lam 2 + 1)) := by linear_combination hd
    rw [e]
    generalize genD α (.F 2) • genD α (.V ![false, true, true]) • hwvD α lam = A
    generalize genD α (.V ![false, true, false]) • hwvD α lam = B
    module
  · obtain ⟨c, d, rfl⟩ := weight_space_tf α lam hwt
    simp only [uD, pow_one, pow_zero, one_smul] at hE1 ⊢
    rw [smul_add, genD_smul_comm_K, genD_smul_comm_K, E_F_V_same α hv hvt (i := 1) rfl,
      E1_V_fft α hv, smul_smul, ← add_smul] at hE1
    have hd : c * (lam 1 + 1) + d = 0 :=
      indep_V L (rel_model L (by rw [smul_assoc]; exact hE1))
    refine ⟨c / 2, ?_⟩
    rw [W_tf α hv hvt]
    have e : d = -(c * (lam 1 + 1)) := by linear_combination hd
    rw [e]
    generalize genD α (.F 1) • genD α (.V ![false, true, true]) • hwvD α lam = A
    generalize genD α (.V ![false, false, true]) • hwvD α lam = B
    module
  · obtain ⟨c₁, c₂, c₃, c₄, rfl⟩ := weight_space_tt α lam hwt
    simp only [uD, pow_one, pow_zero, one_smul] at hE1 hE2 ⊢
    simp only [smul_add, genD_smul_comm_K] at hE1 hE2
    rw [E1_F1F2_V_ftt α hv hvt, E1_F2_V_fft α hv, E_F_V_same α hv hvt (i := 1) rfl,
      E1_V_fff α hv] at hE1
    rw [E2_F1F2_V_ftt α hv hvt, E_F_V_same α hv hvt (i := 2) rfl, E2_F1_V_ftf α hv,
      E2_V_fff α hv] at hE2
    have h1 : ((c₁ * (lam 1 + 1) + c₂) • (genD α (.F 2) * genD α (.V ![false, true, true]))
        + (c₃ * (lam 1 + 1) + c₄) • genD α (.V ![false, true, false])) • hwvD α lam = 0 := by
      rw [add_smul, smul_assoc, smul_assoc, mul_smul]
      revert hE1
      generalize genD α (.F 2) • genD α (.V ![false, true, true]) • hwvD α lam = A
      generalize genD α (.V ![false, true, false]) • hwvD α lam = B
      intro hE1
      linear_combination (norm := module) hE1
    have h2 : ((c₁ * (lam 2 + 1) + c₃) • (genD α (.F 1) * genD α (.V ![false, true, true]))
        + (c₂ * (lam 2 + 1) + c₄) • genD α (.V ![false, false, true])) • hwvD α lam = 0 := by
      rw [add_smul, smul_assoc, smul_assoc, mul_smul]
      revert hE2
      generalize genD α (.F 1) • genD α (.V ![false, true, true]) • hwvD α lam = A
      generalize genD α (.V ![false, false, true]) • hwvD α lam = B
      intro hE2
      linear_combination (norm := module) hE2
    obtain ⟨e1, e2⟩ := indep_pair2 L (rel_model L h1)
    obtain ⟨e3, -⟩ := indep_pair1 L (rel_model L h2)
    refine ⟨c₁ / 4, ?_⟩
    rw [W_tt α hv hvt, smul_comm_of_commute α (commute_F_F α 2 1)]
    have f2 : c₂ = -(c₁ * (lam 1 + 1)) := by linear_combination e1
    have f3 : c₃ = -(c₁ * (lam 2 + 1)) := by linear_combination e3
    have f4 : c₄ = c₁ * (lam 1 + 1) * (lam 2 + 1) := by linear_combination e2 - (lam 1 + 1) * e3
    rw [f2, f3, f4]
    generalize genD α (.F 2) • genD α (.F 1) • genD α (.V ![false, true, true]) • hwvD α lam = A
    generalize genD α (.F 2) • genD α (.V ![false, false, true]) • hwvD α lam = B
    generalize genD α (.F 1) • genD α (.V ![false, true, false]) • hwvD α lam = C
    generalize genD α (.V ![false, false, false]) • hwvD α lam = D
    module

/-! ### Off the hyperplane -/

theorem off_of {s : Fin 3 → Bool} (hs0 : s 0 = true) {lam : Fin 3 → K}
    (hat : ¬ AtypicalD α lam s) {w : VermaD α lam} (hw : IsPrimitiveD α w)
    (hwt : HasWeightD α (shiftD lam s) w) : w = 0 := by
  have hv := isPrimitiveD_hwvD α lam
  have hvt := hasWeightD_hwvD α lam
  obtain ⟨c, rfl⟩ := inv_unique_of L hs0 hwt (hw (.E 1) trivial) (hw (.E 2) trivial)
  have he := hw (.V ![true, false, false]) rfl
  rw [genD_smul_comm_K] at he
  rw [atypicalD_iff] at hat
  suffices hc : c = 0 by rw [hc, zero_smul]
  obtain ⟨b₁, b₂, rfl⟩ := exists_vec3 hs0
  cases b₁ <;> cases b₂
  · rw [estar_W_ff α hv hvt, smul_smul] at he
    have h1 : ((c * -atD α lam ![true, false, false]) • (1 : UD α)) • hwvD α lam = 0 := by
      rw [smul_assoc, one_smul]; exact he
    rcases mul_eq_zero.mp (indep_one L (rel_model L h1)) with h | h
    · exact h
    · exact absurd (neg_eq_zero.mp h) hat
  · rw [estar_W_ft α hv hvt, smul_smul] at he
    have h1 : ((c * -(2 * atD α lam ![true, false, true])) • genD α (.F 2)) • hwvD α lam = 0 := by
      rw [smul_assoc]; exact he
    rcases mul_eq_zero.mp (indep_F L (rel_model L h1)) with h | h
    · exact h
    · exfalso; apply hat; linear_combination -h / 2
  · rw [estar_W_tf α hv hvt, smul_smul] at he
    have h1 : ((c * -(2 * atD α lam ![true, true, false])) • genD α (.F 1)) • hwvD α lam = 0 := by
      rw [smul_assoc]; exact he
    rcases mul_eq_zero.mp (indep_F L (rel_model L h1)) with h | h
    · exact h
    · exfalso; apply hat; linear_combination -h / 2
  · rw [estar_W_tt α hv hvt, smul_smul] at he
    have h1 : ((c * -(4 * atD α lam ![true, true, true])) • (genD α (.F 2) * genD α (.F 1))) •
        hwvD α lam = 0 := by
      rw [smul_assoc, mul_smul (genD α (.F 2)) (genD α (.F 1))]; exact he
    rcases mul_eq_zero.mp (indep_FF L (rel_model L h1)) with h | h
    · exact h
    · exfalso; apply hat; linear_combination -h / 4

/-! ### Homomorphisms -/

omit L

/-- `Hom(M(μ), M(λ))` is one-dimensional when a non-zero primitive vector `y` of weight `μ` spans
the primitive vectors of weight `μ`. -/
theorem homD_eq_of_span (lam mu : Fin 3 → K) {y : VermaD α lam} (hyP : IsPrimitiveD α y)
    (hyW : HasWeightD α mu y) (hy0 : y ≠ 0)
    (hspan : ∀ w : VermaD α lam, IsPrimitiveD α w → HasWeightD α mu w → ∃ c : K, w = c • y) :
    ∃ f : VermaD α mu →ₗ[UD α] VermaD α lam, f ≠ 0 ∧
      ∀ g : VermaD α mu →ₗ[UD α] VermaD α lam, ∃ c : K, ∀ x, g x = algebraMap K (UD α) c • f x := by
  refine ⟨vermaLiftD mu y hyP hyW, ?_, ?_⟩
  · intro h
    have e := vermaLiftD_hwvD mu y hyP hyW
    rw [h, LinearMap.zero_apply] at e
    exact hy0 e.symm
  · intro g
    have hgP : IsPrimitiveD α (g (hwvD α mu)) := by
      intro x hx
      rw [← map_smul, isPrimitiveD_hwvD α mu x hx, map_zero]
    have hgW : HasWeightD α mu (g (hwvD α mu)) := by
      intro a
      rw [← map_smul, hasWeightD_hwvD α mu a, map_smul]
    obtain ⟨c, hc⟩ := hspan _ hgP hgW
    refine ⟨c, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← smul_hwvD, map_smul, map_smul, hc, vermaLiftD_hwvD, algebraMap_smul]
    exact (genD_smul_comm_K α a c y)

/-- A homomorphism `M(μ) → M(λ)` is zero when there is no non-zero primitive vector of weight `μ`. -/
theorem hom_eq_zero_of_primitiveD (lam mu : Fin 3 → K)
    (h : ∀ w : VermaD α lam, IsPrimitiveD α w → HasWeightD α mu w → w = 0)
    (f : VermaD α mu →ₗ[UD α] VermaD α lam) : f = 0 := by
  have hf : f (hwvD α mu) = 0 := by
    refine h _ ?_ ?_
    · intro x hx
      rw [← map_smul, isPrimitiveD_hwvD α mu x hx, map_zero]
    · intro a
      rw [← map_smul, hasWeightD_hwvD α mu a, map_smul]
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← smul_hwvD, map_smul, hf, smul_zero, LinearMap.zero_apply]

end OddSingularVector
