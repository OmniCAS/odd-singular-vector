/-
The counterexample for the Borel subalgebra of `D(2,1;α)` with three odd simple roots
(`Challenge/D21Mixed.lean`): for `β = ε_1+ε_2+ε_3` and `λ = 0`, `M(0)` has two linearly independent vectors
of weight `-β` annihilated by `n⁺`, `w_A = u_A v` and `w_C = u_C v` (`D21Mixed/Calc.lean`), for every field
of characteristic zero and every `α ≠ 0, -1`.

* The Verma module `VermaDm` (`Defs/D21Mixed.lean`): its highest weight vector and its universal property
  (`vermaDmLift`).
* `w_A`, `w_C` are annihilated by `n⁺` (`e_A`, `e_B`, `e_C` kill them, and `c_i ≠ 0`) and have weight `-β`.
* The odd reflection `θ : M(0) → F_μ`, `v ↦ e_A f₀` (`thetaDm`), into the Fock model `F_μ` of
  `D21/Model.lean` with the highest weight `μ = -α_A = (1, -1, -1)` for the Borel subalgebra of
  `Defs/D21.lean`: `θ(w_A) = u_A e_A f₀ = 0` and `θ(w_C) = 2 c_1 c_2 ℓ f₀`. The lowering element `ℓ` acts
  on the models in the same way for all highest weights, and `E_0 ℓ f₀ = c_0 f₀ ≠ 0` for the highest
  weight `(1, 0, 0)`; so `ℓ f₀ ≠ 0` in `F_μ` and `θ(w_C) ≠ 0` (`thetaDm_wC_ne_zero`).
* `w_A ≠ 0`: the isomorphism `UD α ≅ UD α'`, `α' = -(1+α)`, of `D21/BorelIso.lean` that exchanges the copies
  `0` and `2` of `sl(2)` (`isoDataDk_two`) preserves the Borel subalgebra and its Verma ideal at `λ = 0`
  (`phi_mem_vermaIdealDm`) and sends `u_A` to `-u_C` for `α'` (`phi_uA_Dm`); and `w_C ≠ 0` for `α'`.
* Independence: `a w_A + b w_C = 0` gives `b θ(w_C) = 0`, so `b = 0`, then `a w_A = 0`, so `a = 0`.
-/
import OddSingularVector.D21Mixed.Calc
import OddSingularVector.D21.BorelMain

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] (α : K)

/-! ### The Verma module -/

section Verma

variable (lam : Fin 3 → K)

theorem smul_hwvDm (x : UD α) : x • hwvDm α lam = Submodule.Quotient.mk x := by
  unfold hwvDm
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

theorem isPrimitiveDm_hwvDm : IsPrimitiveDm α (hwvDm α lam) := by
  intro g hg
  rw [smul_hwvDm, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨g, hg, rfl⟩)

theorem hasWeightD_hwvDm : HasWeightD α lam (hwvDm α lam) := by
  intro i
  rw [smul_hwvDm, smul_hwvDm, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)

/-- The homomorphism from `VermaDm α μ` determined by a vector of weight `μ` annihilated by `n⁺`. -/
noncomputable def vermaDmLift {W : Type v} [AddCommGroup W] [Module (UD α) W]
    (mu : Fin 3 → K) (y : W) (hy : IsPrimitiveDm α y) (hw : HasWeightD α mu y) :
    VermaDm α mu →ₗ[UD α] W :=
  (vermaIdealDm α mu).liftQ (LinearMap.toSpanSingleton (UD α) W y) (by
    unfold vermaIdealDm
    rw [Submodule.span_le]
    rintro x (⟨g, hg, rfl⟩ | ⟨a, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hy g hg
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
        sub_eq_zero]
      exact hw a)

theorem vermaDmLift_hwvDm {W : Type v} [AddCommGroup W] [Module (UD α) W]
    (mu : Fin 3 → K) (y : W) (hy : IsPrimitiveDm α y) (hw : HasWeightD α mu y) :
    vermaDmLift α mu y hy hw (hwvDm α mu) = y := by
  unfold vermaDmLift hwvDm
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

end Verma

/-! ### The two vectors -/

section Vectors

variable [CharZero K] {α}

omit [CharZero K] in
theorem cD0_ne_Dm (hα1 : α ≠ -1) : cD K α 0 ≠ 0 := by
  simp only [cD, Matrix.cons_val_zero]
  intro h
  apply hα1
  linear_combination -h

theorem cD1_ne_Dm : cD K α 1 ≠ 0 := by
  simp [cD]

omit [CharZero K] in
theorem cD2_ne_Dm (hα0 : α ≠ 0) : cD K α 2 ≠ 0 := by
  simpa [cD] using hα0

theorem isPrimitiveDm_wA (hα0 : α ≠ 0) (hα1 : α ≠ -1) :
    IsPrimitiveDm α (uA_Dm α • hwvDm α (fun _ => (0 : K))) :=
  primDm_of_simple α (cD0_ne_Dm hα1) cD1_ne_Dm
    (cD2_ne_Dm hα0)
    (eA_uA_Dm α (isPrimitiveDm_hwvDm α _) (hasWeightD_hwvDm α _))
    (eB_uA_Dm α (isPrimitiveDm_hwvDm α _) (hasWeightD_hwvDm α _))
    (eC_uA_Dm α (isPrimitiveDm_hwvDm α _) (hasWeightD_hwvDm α _))

theorem isPrimitiveDm_wC (hα0 : α ≠ 0) (hα1 : α ≠ -1) :
    IsPrimitiveDm α (uC_Dm α • hwvDm α (fun _ => (0 : K))) :=
  primDm_of_simple α (cD0_ne_Dm hα1) cD1_ne_Dm
    (cD2_ne_Dm hα0)
    (eA_uC_Dm α (isPrimitiveDm_hwvDm α _) (hasWeightD_hwvDm α _))
    (eB_uC_Dm α (isPrimitiveDm_hwvDm α _) (hasWeightD_hwvDm α _))
    (eC_uC_Dm α (isPrimitiveDm_hwvDm α _) (hasWeightD_hwvDm α _))

variable (α)

omit [CharZero K] in
theorem hasWeightD_wA :
    HasWeightD α (shiftD (fun _ => (0 : K)) (fun _ => true))
      (uA_Dm α • hwvDm α (fun _ => (0 : K))) :=
  hasWeightD_uA_Dm α (hasWeightD_hwvDm α _)

omit [CharZero K] in
theorem hasWeightD_wC :
    HasWeightD α (shiftD (fun _ => (0 : K)) (fun _ => true))
      (uC_Dm α • hwvDm α (fun _ => (0 : K))) :=
  hasWeightD_uC_Dm α (hasWeightD_hwvDm α _)

/-! ### The odd reflection into the Fock model -/

/-- The vector `e_A f₀` of the Fock model with the highest weight `(1, -1, -1)`. -/
noncomputable def yDm : ModF (fockModelD α) (![1, -1, -1] : Fin 3 → K) :=
  genD α (.V ![false, true, true]) • toF (fockModelD α) ![1, -1, -1] (fockModelD α).f₀

/-- `θ : M(0) → F_μ`, `v ↦ e_A f₀`. -/
noncomputable def thetaDm :
    VermaDm α (fun _ => (0 : K)) →ₗ[UD α] ModF (fockModelD α) (![1, -1, -1] : Fin 3 → K) :=
  vermaDmLift α (fun _ => (0 : K)) (yDm α)
    (isPrimitiveDm_eA_Dm α (isPrimitiveD_f₀ (fockModelD α) _))
    (hasWeightD_eA_Dm α (hasWeightD_f₀ (fockModelD α) _))

theorem thetaDm_hwvDm : thetaDm α (hwvDm α (fun _ => (0 : K))) = yDm α :=
  vermaDmLift_hwvDm α _ _ _ _

theorem thetaDm_smul (x : UD α) : thetaDm α (x • hwvDm α (fun _ => (0 : K))) = x • yDm α := by
  rw [map_smul, thetaDm_hwvDm]

theorem thetaDm_wA : thetaDm α (uA_Dm α • hwvDm α (fun _ => (0 : K))) = 0 := by
  rw [thetaDm_smul, yDm]
  exact uA_eA_Dm α (isPrimitiveD_f₀ (fockModelD α) _) (hasWeightD_f₀ (fockModelD α) _)

theorem isLowU_lowDm : IsLowU (fockModelD α) (lowDm α) := by
  unfold lowDm
  have hV : ∀ t : Fin 3 → Bool, t 0 = false → IsLowU (fockModelD α) (genD α (.V t)) :=
    fun _ ht => isLowU_V (fockModelD α) ht
  have hF : ∀ i : Fin 3, IsLowU (fockModelD α) (genD α (.F i)) := fun i => isLowU_F (fockModelD α) i
  exact (((((hV _ rfl).mul (hV _ rfl)).mul (hF 1)).add
    (((hV _ rfl).mul (hV _ rfl)).mul (hF 2))).add ((hF 0).smul _)).add ((hV _ rfl).mul (hV _ rfl))

/-- `ℓ f₀ ≠ 0` in the model with the highest weight `(1, -1, -1)`. -/
theorem lowDm_ne_zero (hα1 : α ≠ -1) :
    lowDm α • toF (fockModelD α) (![1, -1, -1] : Fin 3 → K) (fockModelD α).f₀ ≠ 0 := by
  intro h
  rw [smul_toF] at h
  have h' : (fockModelD α).ρ ![1, -1, -1] (lowDm α) (fockModelD α).f₀ = 0 := h
  have ht := low_transfer (fockModelD α) (isLowU_lowDm α) h' ![1, 0, 0]
  have e := congrArg (fun X => genD α (.E 0) • X) ht
  simp only [smul_zero] at e
  rw [E0_low_Dm α (isPrimitiveD_f₀ (fockModelD α) _) (hasWeightD_f₀ (fockModelD α) _)] at e
  have hs := smul_f₀_eq_zero (fockModelD α) e
  simp only [cD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hs
  apply hα1
  linear_combination -hs

variable {α}

theorem thetaDm_wC_ne_zero (hα0 : α ≠ 0) (hα1 : α ≠ -1) :
    thetaDm α (uC_Dm α • hwvDm α (fun _ => (0 : K))) ≠ 0 := by
  rw [thetaDm_smul, yDm,
    uC_eA_Dm α (isPrimitiveD_f₀ (fockModelD α) _) (hasWeightD_f₀ (fockModelD α) _)]
  intro h
  apply lowDm_ne_zero α hα1
  refine eq_zero_of_smul_Dm ?_ h
  exact mul_ne_zero (mul_ne_zero two_ne_zero cD1_ne_Dm) (cD2_ne_Dm hα0)

theorem wC_ne_zero (hα0 : α ≠ 0) (hα1 : α ≠ -1) :
    uC_Dm α • hwvDm α (fun _ => (0 : K)) ≠ 0 := by
  intro h
  apply thetaDm_wC_ne_zero hα0 hα1
  rw [h, map_zero]

/-! ### `w_A ≠ 0`, by exchanging the copies `0` and `2` -/

theorem isPosDm_swap02 {g : GenD} (hg : IsPosDm g) :
    IsPosDm (permGDk (Equiv.swap (0 : Fin 3) 2) g) := by
  cases g with
  | E i => trivial
  | F i => exact hg
  | H i => exact hg
  | V s =>
    have e0 : (s ∘ ⇑(Equiv.swap (0 : Fin 3) 2).symm) 0 = s 2 := by simp
    have e1 : (s ∘ ⇑(Equiv.swap (0 : Fin 3) 2).symm) 1 = s 1 := by
      simp [swap_zero_two_one_Dk]
    have e2 : (s ∘ ⇑(Equiv.swap (0 : Fin 3) 2).symm) 2 = s 0 := by simp
    have hg' : (s 0 = true ∧ s 1 = true) ∨ (s 0 = true ∧ s 2 = true) ∨ (s 1 = true ∧ s 2 = true) :=
      hg
    show ((s ∘ ⇑(Equiv.swap (0 : Fin 3) 2).symm) 0 = true
        ∧ (s ∘ ⇑(Equiv.swap (0 : Fin 3) 2).symm) 1 = true)
      ∨ ((s ∘ ⇑(Equiv.swap (0 : Fin 3) 2).symm) 0 = true
        ∧ (s ∘ ⇑(Equiv.swap (0 : Fin 3) 2).symm) 2 = true)
      ∨ ((s ∘ ⇑(Equiv.swap (0 : Fin 3) 2).symm) 1 = true
        ∧ (s ∘ ⇑(Equiv.swap (0 : Fin 3) 2).symm) 2 = true)
    rw [e0, e1, e2]
    tauto

omit [CharZero K] in
variable (α) in
/-- The exchange of the copies `0` and `2` maps the Verma ideal of `λ = 0` into that for `α'`. -/
theorem phi_mem_vermaIdealDm {y : UD α} (hy : y ∈ vermaIdealDm α (fun _ => (0 : K))) :
    phiDk (isoDataDk_two α) y ∈ vermaIdealDm (-(1 + α)) (fun _ => (0 : K)) := by
  unfold vermaIdealDm at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨g, hg, rfl⟩ | ⟨i, rfl⟩
    · rw [phiDk_genD]
      exact Submodule.smul_of_tower_mem _ _
        (Submodule.subset_span (Or.inl ⟨_, isPosDm_swap02 hg, rfl⟩))
    · rw [map_sub, phiDk_genD, AlgHom.commutes]
      simp only [chiDk, permGDk, one_smul]
      exact Submodule.subset_span (Or.inr ⟨_, rfl⟩)
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul]
    exact (vermaIdealDm _ _).smul_mem _ hx

theorem comp_swap02_A_Dm : (![true, false, false] ∘ ⇑(Equiv.swap (0 : Fin 3) 2).symm) = ![false, false, true] := by decide
theorem comp_swap02_B_Dm : (![false, true, false] ∘ ⇑(Equiv.swap (0 : Fin 3) 2).symm) = ![false, true, false] := by decide
theorem comp_swap02_C_Dm : (![false, false, true] ∘ ⇑(Equiv.swap (0 : Fin 3) 2).symm) = ![true, false, false] := by decide

omit [CharZero K] in
variable (α) in
/-- `φ(u_A) = -u_C` for `α' = -(1+α)`. -/
theorem phi_uA_Dm : phiDk (isoDataDk_two α) (uA_Dm α) = -uC_Dm (-(1 + α)) := by
  have hV : ∀ s : Fin 3 → Bool, phiDk (isoDataDk_two α) (genD α (.V s))
      = genD (-(1 + α)) (.V (s ∘ ⇑(Equiv.swap (0 : Fin 3) 2).symm)) := by
    intro s
    rw [phiDk_genD]
    simp [chiDk, tauDk, permGDk, isoDataDk_two]
  simp only [uA_Dm, uC_Dm, map_sub, map_smul, map_mul, hV, comp_swap02_A_Dm, comp_swap02_B_Dm,
    comp_swap02_C_Dm]
  simp only [cD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  module

theorem wA_ne_zero (hα0 : α ≠ 0) (hα1 : α ≠ -1) :
    uA_Dm α • hwvDm α (fun _ => (0 : K)) ≠ 0 := by
  intro h
  rw [smul_hwvDm, Submodule.Quotient.mk_eq_zero] at h
  have h' := phi_mem_vermaIdealDm α h
  rw [phi_uA_Dm, neg_mem_iff] at h'
  apply wC_ne_zero (α := -(1 + α))
    (by intro e; apply hα1; linear_combination -e) (by intro e; apply hα0; linear_combination -e)
  rw [smul_hwvDm, Submodule.Quotient.mk_eq_zero]
  exact h'

/-! ### The statements -/

theorem indep_Dm (hα0 : α ≠ 0) (hα1 : α ≠ -1) (a b : K)
    (h : algebraMap K (UD α) a • (uA_Dm α • hwvDm α (fun _ => (0 : K)))
      + algebraMap K (UD α) b • (uC_Dm α • hwvDm α (fun _ => (0 : K))) = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    have e := congrArg (thetaDm α) h
    rw [map_add, map_zero, map_smul (thetaDm α) (algebraMap K (UD α) a),
      map_smul (thetaDm α) (algebraMap K (UD α) b), thetaDm_wA, smul_zero, zero_add,
      algebraMap_smul] at e
    by_contra hb
    exact thetaDm_wC_ne_zero hα0 hα1 (eq_zero_of_smul_Dm hb e)
  subst hb
  rw [map_zero, zero_smul, add_zero, algebraMap_smul] at h
  refine ⟨?_, rfl⟩
  by_contra ha
  exact wA_ne_zero hα0 hα1 (eq_zero_of_smul_Dm ha h)

theorem two_singular_Dm (hα0 : α ≠ 0) (hα1 : α ≠ -1) :
    ∃ w₁ w₂ : VermaDm α (fun _ => (0 : K)),
      IsPrimitiveDm α w₁ ∧ IsPrimitiveDm α w₂ ∧
      HasWeightD α (shiftD (fun _ => (0 : K)) (fun _ => true)) w₁ ∧
      HasWeightD α (shiftD (fun _ => (0 : K)) (fun _ => true)) w₂ ∧
      ∀ a b : K, algebraMap K (UD α) a • w₁ + algebraMap K (UD α) b • w₂ = 0 → a = 0 ∧ b = 0 :=
  ⟨_, _, isPrimitiveDm_wA hα0 hα1, isPrimitiveDm_wC hα0 hα1, hasWeightD_wA α, hasWeightD_wC α,
    indep_Dm hα0 hα1⟩

theorem two_hom_Dm (hα0 : α ≠ 0) (hα1 : α ≠ -1) :
    ∃ f g : VermaDm α (shiftD (fun _ => (0 : K)) (fun _ => true)) →ₗ[UD α]
        VermaDm α (fun _ => (0 : K)),
      ∀ a b : K, (∀ x, algebraMap K (UD α) a • f x + algebraMap K (UD α) b • g x = 0) →
        a = 0 ∧ b = 0 := by
  refine ⟨vermaDmLift α _ _ (isPrimitiveDm_wA hα0 hα1) (hasWeightD_wA α),
    vermaDmLift α _ _ (isPrimitiveDm_wC hα0 hα1) (hasWeightD_wC α), fun a b h => ?_⟩
  have e := h (hwvDm α _)
  rw [vermaDmLift_hwvDm, vermaDmLift_hwvDm] at e
  exact indep_Dm hα0 hα1 a b e

end Vectors

end OddSingularVector
