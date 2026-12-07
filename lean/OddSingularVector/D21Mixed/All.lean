/-
The complete classification for the Borel subalgebra of `D(2,1;α)` with three odd simple roots and the odd
positive root `β = ε_1+ε_2+ε_3` (`α ≠ 0, -1`): the vectors of weight `λ - β` of `M(λ)` annihilated by `n⁺`.

* If `h_k(λ) ≠ 0` and `h_k(λ - β) ≠ 0` for some `k`, the odd reflection at the simple root `k`
  (`D21Mixed/Reflect.lean`) gives `0` off the hyperplane `(λ + ρ, β) = 0` and a line on it.
* Otherwise `h_k(λ) ∈ {0, -2 c_k}` for every `k` (`good_or_Dm`). Every vector of weight `λ - β` is
  `∑_j x_j P_j v` (`D21Mixed/Span.lean`), and `n⁺` gives six linear equations on `x`
  (`D21Mixed/Plane.lean`): off the hyperplane `x` is a multiple of the relation, so the vector is `0`;
  on the hyperplane, `λ ∈ {0, β}` when no `k` works (`line_all_Dm`), and the solutions span a plane:
  `w_A, w_C` for `λ = 0` (`D21Mixed/Main.lean`) and `w'_1, w'_2` for `λ = β` (`D21Mixed/Beta.lean`).
* Homomorphisms `M(λ - β) → M(λ)` are determined by the image of the highest weight vector, which is
  annihilated by `n⁺` and has weight `λ - β`; conversely every such vector gives one.
-/
import OddSingularVector.D21Mixed.Beta

namespace OddSingularVector

universe u

variable {K : Type u} [Field K] {α : K}

section Homs

variable {mu lam : Fin 3 → K}

theorem hom_ext_Dm {f g : VermaDm α mu →ₗ[UD α] VermaDm α lam}
    (h : f (hwvDm α mu) = g (hwvDm α mu)) : f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← smul_hwvDm, map_smul, map_smul, h]

theorem hom_prim_Dm (f : VermaDm α mu →ₗ[UD α] VermaDm α lam) :
    IsPrimitiveDm α (f (hwvDm α mu)) := by
  intro g hg
  rw [← map_smul, isPrimitiveDm_hwvDm α mu g hg, map_zero]

theorem hom_wt_Dm (f : VermaDm α mu →ₗ[UD α] VermaDm α lam) :
    HasWeightD α mu (f (hwvDm α mu)) := by
  intro i
  rw [← map_smul, hasWeightD_hwvDm α mu i, map_smul]

theorem hom_pt1_Dm (g f : VermaDm α mu →ₗ[UD α] VermaDm α lam) (c : K)
    (h : g (hwvDm α mu) = algebraMap K (UD α) c • f (hwvDm α mu)) (x : VermaDm α mu) :
    g x = algebraMap K (UD α) c • f x := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← smul_hwvDm, map_smul, map_smul, h]
  simp only [algebraMap_smul, genD_smul_comm_K]

theorem hom_pt2_Dm (h f g : VermaDm α mu →ₗ[UD α] VermaDm α lam) (a b : K)
    (e : h (hwvDm α mu)
      = algebraMap K (UD α) a • f (hwvDm α mu) + algebraMap K (UD α) b • g (hwvDm α mu))
    (x : VermaDm α mu) :
    h x = algebraMap K (UD α) a • f x + algebraMap K (UD α) b • g x := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← smul_hwvDm, map_smul, map_smul, map_smul, e]
  simp only [smul_add, algebraMap_smul, genD_smul_comm_K]

end Homs

theorem good_or_Dm (lam : Fin 3 → K) :
    (∃ k, hDm α k lam ≠ 0 ∧ hDm α k (shiftD lam (fun _ => true)) ≠ 0) ∨
      ∀ k, hDm α k lam = 0 ∨ hDm α k lam = -2 * cD K α k := by
  by_cases h : ∃ k, hDm α k lam ≠ 0 ∧ hDm α k (shiftD lam (fun _ => true)) ≠ 0
  · exact Or.inl h
  · right
    intro k
    push_neg at h
    by_cases h0 : hDm α k lam = 0
    · exact Or.inl h0
    · right
      have e := h k h0
      rw [hDm_shift] at e
      linear_combination e

variable [CharZero K] (hα0 : α ≠ 0) (hα1 : α ≠ -1)
include hα0 hα1

/-- **Off the hyperplane, `0` is the only vector of weight `λ - β` annihilated by `n⁺`.** -/
theorem off_all_Dm (lam : Fin 3 → K) (hlam : ¬ AtypicalDm α lam (fun _ => true))
    (w : VermaDm α lam) (hw : IsPrimitiveDm α w)
    (hwt : HasWeightD α (shiftD lam (fun _ => true)) w) : w = 0 := by
  rcases good_or_Dm lam with ⟨k, h1, h2⟩ | hk
  · exact off_refl_Dm α hα0 hα1 k lam hlam h1 h2 w hw hwt
  · obtain ⟨x, rfl⟩ := span_weight_Dm hα0 hα1 lam w hwt
    obtain ⟨h01, h02, h10, h12, h20, h21⟩ := eqs_Dm hα0 hα1 lam x hw
    refine off_LA_Dm α hα0 hα1 _ _ _ x _ (hk 0) (hk 1) (hk 2) ?_ h01 h02 h10 h12 h20 h21
    rw [sum_hDm]
    rwa [atypDm_sum] at hlam

/-- **On the hyperplane, away from `0` and `β`: a line.** -/
theorem line_all_Dm (lam : Fin 3 → K) (hlam : AtypicalDm α lam (fun _ => true))
    (h0 : lam ≠ fun _ => 0) (h1 : lam ≠ fun _ => 1) :
    ∃ w₀ : VermaDm α lam, w₀ ≠ 0 ∧ IsPrimitiveDm α w₀ ∧
      HasWeightD α (shiftD lam (fun _ => true)) w₀ ∧
      ∀ w : VermaDm α lam, IsPrimitiveDm α w → HasWeightD α (shiftD lam (fun _ => true)) w →
        ∃ c : K, w = algebraMap K (UD α) c • w₀ := by
  rcases good_or_Dm lam with ⟨k, hk1, hk2⟩ | hk
  · exact line_refl_Dm α hα0 hα1 k lam hlam hk1 hk2
  · exfalso
    have hc : ∀ k, lam k = 0 ∨ lam k = 1 := by
      intro k
      have hck := cD_ne_Dm hα0 hα1 k
      rcases hk k with e | e <;> rw [hDm_atyp α hlam k] at e
      · left
        have e' : cD K α k * lam k = 0 := by linear_combination (-1 / 2 : K) * e
        exact (mul_eq_zero.mp e').resolve_left hck
      · right
        have e' : cD K α k * (lam k - 1) = 0 := by linear_combination (-1 / 2 : K) * e
        exact sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left hck)
    have hs := (atypDm_sum α lam).mp hlam
    simp only [Fin.sum_univ_three, cD, Matrix.cons_val] at hs
    have h1α : (1 + α) ≠ 0 := fun e => hα1 (by linear_combination e)
    rcases hc 0 with a0 | a0 <;> rcases hc 1 with a1 | a1 <;> rcases hc 2 with a2 | a2 <;>
      rw [a0, a1, a2] at hs
    · exact h0 (funext fun j => by
        fin_cases j <;> first | exact a0 | exact a1 | exact a2)
    · exact hα0 (by linear_combination hs)
    · exact absurd (by linear_combination hs : (1 : K) = 0) one_ne_zero
    · exact h1α (by linear_combination hs)
    · exact h1α (by linear_combination -hs)
    · exact absurd (by linear_combination -hs : (1 : K) = 0) one_ne_zero
    · exact hα0 (by linear_combination -hs)
    · exact h1 (funext fun j => by
        fin_cases j <;> first | exact a0 | exact a1 | exact a2)

/-- **`λ = 0`: a plane, spanned by `w_A` and `w_C`.** -/
theorem plane0_Dm :
    ∃ w₁ w₂ : VermaDm α (fun _ => (0 : K)), IsPrimitiveDm α w₁ ∧ IsPrimitiveDm α w₂ ∧
      HasWeightD α (shiftD (fun _ => (0 : K)) (fun _ => true)) w₁ ∧
      HasWeightD α (shiftD (fun _ => (0 : K)) (fun _ => true)) w₂ ∧
      (∀ a b : K, algebraMap K (UD α) a • w₁ + algebraMap K (UD α) b • w₂ = 0 → a = 0 ∧ b = 0) ∧
      ∀ w : VermaDm α (fun _ => (0 : K)), IsPrimitiveDm α w →
        HasWeightD α (shiftD (fun _ => (0 : K)) (fun _ => true)) w →
        ∃ a b : K, w = algebraMap K (UD α) a • w₁ + algebraMap K (UD α) b • w₂ := by
  refine ⟨_, _, isPrimitiveDm_wA hα0 hα1, isPrimitiveDm_wC hα0 hα1, hasWeightD_wA α,
    hasWeightD_wC α, indep_Dm hα0 hα1, fun w hw hwt => ?_⟩
  obtain ⟨x, rfl⟩ := span_weight_Dm hα0 hα1 _ w hwt
  refine ⟨α⁻¹ * (x 3 + x 1), α⁻¹ * (α * x 0 + x 1), ?_⟩
  rw [span0_Dm hα0 hα1 x hw, algebraMap_smul, algebraMap_smul]

/-- **`λ = β`: a plane, spanned by `w'_1` and `w'_2`.** -/
theorem planeB_Dm :
    ∃ w₁ w₂ : VermaDm α (fun _ => (1 : K)), IsPrimitiveDm α w₁ ∧ IsPrimitiveDm α w₂ ∧
      HasWeightD α (shiftD (fun _ => (1 : K)) (fun _ => true)) w₁ ∧
      HasWeightD α (shiftD (fun _ => (1 : K)) (fun _ => true)) w₂ ∧
      (∀ a b : K, algebraMap K (UD α) a • w₁ + algebraMap K (UD α) b • w₂ = 0 → a = 0 ∧ b = 0) ∧
      ∀ w : VermaDm α (fun _ => (1 : K)), IsPrimitiveDm α w →
        HasWeightD α (shiftD (fun _ => (1 : K)) (fun _ => true)) w →
        ∃ a b : K, w = algebraMap K (UD α) a • w₁ + algebraMap K (UD α) b • w₂ := by
  refine ⟨_, _, isPrimitiveDm_u1_Dm hα0 hα1, isPrimitiveDm_u2_Dm hα0 hα1,
    hasWeightD_XvDm α (hasWeightD_hwvDm α _) _, hasWeightD_XvDm α (hasWeightD_hwvDm α _) _,
    fun a b h => indepB_Dm hα0 hα1 a b (by rwa [algebraMap_smul, algebraMap_smul] at h),
    fun w hw hwt => ?_⟩
  obtain ⟨x, rfl⟩ := span_weight_Dm hα0 hα1 _ w hwt
  refine ⟨(-α * (α + 1))⁻¹ * ((α + 1) * (α * x 0 - x 3)),
    (-α * (α + 1))⁻¹ * (α * (α * x 0 + x 0 + x 4)), ?_⟩
  rw [spanB_Dm hα0 hα1 x hw, algebraMap_smul, algebraMap_smul]

theorem plane_all_Dm (lam : Fin 3 → K) (hlam : lam = (fun _ => 0) ∨ lam = (fun _ => 1)) :
    ∃ w₁ w₂ : VermaDm α lam, IsPrimitiveDm α w₁ ∧ IsPrimitiveDm α w₂ ∧
      HasWeightD α (shiftD lam (fun _ => true)) w₁ ∧
      HasWeightD α (shiftD lam (fun _ => true)) w₂ ∧
      (∀ a b : K, algebraMap K (UD α) a • w₁ + algebraMap K (UD α) b • w₂ = 0 → a = 0 ∧ b = 0) ∧
      ∀ w : VermaDm α lam, IsPrimitiveDm α w → HasWeightD α (shiftD lam (fun _ => true)) w →
        ∃ a b : K, w = algebraMap K (UD α) a • w₁ + algebraMap K (UD α) b • w₂ := by
  rcases hlam with rfl | rfl
  · exact plane0_Dm hα0 hα1
  · exact planeB_Dm hα0 hα1

/-- **Off the hyperplane, no nonzero homomorphism `M(λ - β) → M(λ)`.** -/
theorem hom_off_all_Dm (lam : Fin 3 → K) (hlam : ¬ AtypicalDm α lam (fun _ => true))
    (f : VermaDm α (shiftD lam (fun _ => true)) →ₗ[UD α] VermaDm α lam) : f = 0 :=
  hom_ext_Dm ((off_all_Dm hα0 hα1 lam hlam _ (hom_prim_Dm f) (hom_wt_Dm f)).trans
    (LinearMap.zero_apply _).symm)

theorem hom_line_all_Dm (lam : Fin 3 → K) (hlam : AtypicalDm α lam (fun _ => true))
    (h0 : lam ≠ fun _ => 0) (h1 : lam ≠ fun _ => 1) :
    ∃ f : VermaDm α (shiftD lam (fun _ => true)) →ₗ[UD α] VermaDm α lam, f ≠ 0 ∧
      ∀ g : VermaDm α (shiftD lam (fun _ => true)) →ₗ[UD α] VermaDm α lam,
        ∃ c : K, ∀ x, g x = algebraMap K (UD α) c • f x := by
  obtain ⟨w₀, hne, hP, hW, hall⟩ := line_all_Dm hα0 hα1 lam hlam h0 h1
  refine ⟨vermaDmLift α _ w₀ hP hW, fun e => hne ?_, fun g => ?_⟩
  · have e' := LinearMap.congr_fun e (hwvDm α _)
    rwa [vermaDmLift_hwvDm, LinearMap.zero_apply] at e'
  · obtain ⟨c, hc⟩ := hall _ (hom_prim_Dm g) (hom_wt_Dm g)
    refine ⟨c, hom_pt1_Dm g _ c ?_⟩
    rw [vermaDmLift_hwvDm, hc]

theorem hom_plane_all_Dm (lam : Fin 3 → K) (hlam : lam = (fun _ => 0) ∨ lam = (fun _ => 1)) :
    ∃ f g : VermaDm α (shiftD lam (fun _ => true)) →ₗ[UD α] VermaDm α lam,
      (∀ a b : K, (∀ x, algebraMap K (UD α) a • f x + algebraMap K (UD α) b • g x = 0) →
        a = 0 ∧ b = 0) ∧
      ∀ h : VermaDm α (shiftD lam (fun _ => true)) →ₗ[UD α] VermaDm α lam,
        ∃ a b : K, ∀ x, h x = algebraMap K (UD α) a • f x + algebraMap K (UD α) b • g x := by
  obtain ⟨w₁, w₂, hP1, hP2, hW1, hW2, hind, hall⟩ := plane_all_Dm hα0 hα1 lam hlam
  refine ⟨vermaDmLift α _ w₁ hP1 hW1, vermaDmLift α _ w₂ hP2 hW2, fun a b e => ?_, fun h => ?_⟩
  · have e' := e (hwvDm α _)
    rw [vermaDmLift_hwvDm, vermaDmLift_hwvDm] at e'
    exact hind a b e'
  · obtain ⟨a, b, hab⟩ := hall _ (hom_prim_Dm h) (hom_wt_Dm h)
    refine ⟨a, b, hom_pt2_Dm h _ _ a b ?_⟩
    rw [vermaDmLift_hwvDm, vermaDmLift_hwvDm, hab]

end OddSingularVector
