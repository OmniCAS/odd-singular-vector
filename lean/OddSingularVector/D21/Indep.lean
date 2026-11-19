/-
Independence in the weight spaces `λ - β`, from a family of models.

A `LowModelD α F` is a family of representations `ρ λ` of `UD α` on one space `F`, with a vector
`f₀ ≠ 0` annihilated by the positive generators and of weight `λ` for `ρ λ`, such that the lowering
generators (`F i`, `V t` with `t 0 = false`) act independently of `λ`. The Fock model of
`D21/Model.lean` is one.

Then a relation `u v_λ⁺ = 0` in `M(λ)`, `u` a combination of products of lowering generators,
holds as `ρ λ' u f₀ = 0` for every `λ'`; applying raising operators for suitable `λ'` gives the
independence statements `indep_*`. They give that `W(λ) v_λ⁺ ≠ 0`, and that a vector of weight
`λ - β` annihilated by `E 1` and `E 2` is a multiple of `W(λ) v_λ⁺`.
-/
import OddSingularVector.D21.Inv

set_option linter.unusedSimpArgs false

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] (α : K)

/-- A family of models of the Verma modules with `λ`-independent lowering operators. -/
structure LowModelD (F : Type v) [AddCommGroup F] [Module K F] where
  /-- the representation for the highest weight `λ` -/
  ρ : (Fin 3 → K) → UD α →ₐ[K] Module.End K F
  /-- the highest weight vector -/
  f₀ : F
  ne : f₀ ≠ 0
  pos : ∀ (lam : Fin 3 → K) (x : GenD), IsPosD x → ρ lam (genD α x) f₀ = 0
  wt : ∀ (lam : Fin 3 → K) (i : Fin 3), ρ lam (genD α (.H i)) f₀ = lam i • f₀
  lowF : ∀ (lam lam' : Fin 3 → K) (i : Fin 3), ρ lam (genD α (.F i)) = ρ lam' (genD α (.F i))
  lowV : ∀ (lam lam' : Fin 3 → K) (t : Fin 3 → Bool), t 0 = false →
    ρ lam (genD α (.V t)) = ρ lam' (genD α (.V t))

variable {α} {F : Type v} [AddCommGroup F] [Module K F] (L : LowModelD α F)

/-! ### The model as a module -/

/-- The space `F` with the action `ρ λ`. -/
@[nolint unusedArguments]
def ModF (_L : LowModelD α F) (_lam : Fin 3 → K) : Type v := F

instance (lam : Fin 3 → K) : AddCommGroup (ModF L lam) := inferInstanceAs (AddCommGroup F)

instance (lam : Fin 3 → K) : Module K (ModF L lam) := inferInstanceAs (Module K F)

instance (lam : Fin 3 → K) : Module (UD α) (ModF L lam) :=
  Module.compHom F (L.ρ lam).toRingHom

/-- The vector `f` of `F`, in `ModF L λ`. -/
def toF (L : LowModelD α F) (lam : Fin 3 → K) (f : F) : ModF L lam := f

theorem smul_toF (lam : Fin 3 → K) (x : UD α) (f : F) :
    x • toF L lam f = toF L lam (L.ρ lam x f) := rfl

theorem toF_injective (lam : Fin 3 → K) : Function.Injective (toF L lam) := fun _ _ h => h

theorem toF_smulK (lam : Fin 3 → K) (c : K) (f : F) : c • toF L lam f = toF L lam (c • f) := rfl

theorem toF_add (lam : Fin 3 → K) (f g : F) : toF L lam f + toF L lam g = toF L lam (f + g) := rfl

theorem toF_zero (lam : Fin 3 → K) : toF L lam 0 = 0 := rfl

instance (lam : Fin 3 → K) : IsScalarTower K (UD α) (ModF L lam) := by
  refine ⟨fun c x f => ?_⟩
  change L.ρ lam (c • x) (id f : F) = (c • L.ρ lam x (id f : F) : F)
  rw [map_smul]
  rfl

theorem isPrimitiveD_f₀ (lam : Fin 3 → K) : IsPrimitiveD α (toF L lam L.f₀) :=
  fun x hx => L.pos lam x hx

theorem hasWeightD_f₀ (lam : Fin 3 → K) : HasWeightD α lam (toF L lam L.f₀) := by
  intro i
  rw [algebraMap_smul]
  exact L.wt lam i

/-! ### From the Verma module to the model -/

/-- The homomorphism from the Verma module determined by a vector of weight `μ` annihilated by the
positive generators. -/
noncomputable def vermaLiftD {W : Type v} [AddCommGroup W] [Module (UD α) W]
    (mu : Fin 3 → K) (y : W) (hy : IsPrimitiveD α y) (hw : HasWeightD α mu y) :
    VermaD α mu →ₗ[UD α] W :=
  (vermaIdealD α mu).liftQ (LinearMap.toSpanSingleton (UD α) W y) (by
    unfold vermaIdealD
    rw [Submodule.span_le]
    rintro x (⟨g, hg, rfl⟩ | ⟨a, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hy g hg
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
        sub_eq_zero]
      exact hw a)

theorem vermaLiftD_hwvD {W : Type v} [AddCommGroup W] [Module (UD α) W]
    (mu : Fin 3 → K) (y : W) (hy : IsPrimitiveD α y) (hw : HasWeightD α mu y) :
    vermaLiftD mu y hy hw (hwvD α mu) = y := by
  unfold vermaLiftD hwvD
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-- A relation in the Verma module holds in the model. -/
theorem rel_model {lam : Fin 3 → K} {u : UD α} (h : u • hwvD α lam = 0) :
    L.ρ lam u L.f₀ = 0 := by
  have e := congrArg (vermaLiftD (W := ModF L lam) lam (toF L lam L.f₀) (isPrimitiveD_f₀ L lam)
    (hasWeightD_f₀ L lam)) h
  rw [map_smul, vermaLiftD_hwvD, map_zero, smul_toF] at e
  exact e

/-! ### Combinations of lowering monomials -/

/-- `u` acts in the same way for all `λ`. -/
def IsLowU (u : UD α) : Prop := ∀ lam lam' : Fin 3 → K, L.ρ lam u = L.ρ lam' u

theorem IsLowU.mul {L : LowModelD α F} {u u' : UD α} (h : IsLowU L u) (h' : IsLowU L u') : IsLowU L (u * u') :=
  fun lam lam' => by rw [map_mul, map_mul, h lam lam', h' lam lam']

theorem IsLowU.add {L : LowModelD α F} {u u' : UD α} (h : IsLowU L u) (h' : IsLowU L u') : IsLowU L (u + u') :=
  fun lam lam' => by rw [map_add, map_add, h lam lam', h' lam lam']

theorem IsLowU.sub {L : LowModelD α F} {u u' : UD α} (h : IsLowU L u) (h' : IsLowU L u') : IsLowU L (u - u') :=
  fun lam lam' => by rw [map_sub, map_sub, h lam lam', h' lam lam']

theorem IsLowU.smul {L : LowModelD α F} {u : UD α} (h : IsLowU L u) (c : K) : IsLowU L (c • u) :=
  fun lam lam' => by rw [map_smul, map_smul, h lam lam']

theorem isLowU_F (i : Fin 3) : IsLowU L (genD α (.F i)) := fun lam lam' => L.lowF lam lam' i

theorem isLowU_V {t : Fin 3 → Bool} (ht : t 0 = false) : IsLowU L (genD α (.V t)) :=
  fun lam lam' => L.lowV lam lam' t ht

/-- Transport of a relation to another highest weight. -/
theorem low_transfer {u : UD α} (hu : IsLowU L u) {lam : Fin 3 → K} (h : L.ρ lam u L.f₀ = 0)
    (lam' : Fin 3 → K) : u • toF L lam' L.f₀ = 0 := by
  rw [smul_toF, ← hu lam lam', h]
  rfl

theorem f₀_ne (lam : Fin 3 → K) : toF L lam L.f₀ ≠ 0 := L.ne

/-! ### The independence statements -/

variable [CharZero K]

theorem smul_f₀_eq_zero {lam : Fin 3 → K} {c : K} (h : c • toF L lam L.f₀ = 0) : c = 0 :=
  (smul_eq_zero.mp h).resolve_right (f₀_ne L lam)

/-- `V(-,+,+) f₀` is not zero. -/
theorem indep_V {lam : Fin 3 → K} {c : K}
    (h : L.ρ lam (c • genD α (.V ![false, true, true])) L.f₀ = 0) : c = 0 := by
  have h' := low_transfer L ((isLowU_V L rfl).smul c) h ![0, 1, 0]
  rw [smul_assoc] at h'
  have e := congrArg (fun X => genD α (.V ![true, false, false]) • X) h'
  simp only [smul_zero] at e
  rw [genD_smul_comm_K, estar_V_tt α (isPrimitiveD_f₀ L _) (hasWeightD_f₀ L _)] at e
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_zero, mul_one, neg_zero, zero_add, add_zero, cD, smul_smul] at e
  have := smul_f₀_eq_zero L e
  simpa using this

/-- `F_1 V(-,+,+) f₀` and `V(-,-,+) f₀` are linearly independent. -/
theorem indep_pair1 {lam : Fin 3 → K} {a b : K}
    (h : L.ρ lam (a • (genD α (.F 1) * genD α (.V ![false, true, true]))
      + b • genD α (.V ![false, false, true])) L.f₀ = 0) : a = 0 ∧ b = 0 := by
  have hu : IsLowU L (a • (genD α (.F 1) * genD α (.V ![false, true, true]))
      + b • genD α (.V ![false, false, true])) :=
    (((isLowU_F L 1).mul (isLowU_V L rfl)).smul a).add ((isLowU_V L rfl).smul b)
  have key : ∀ μ : K, (a * (μ + 1) + b) = 0 := by
    intro μ
    have h' := low_transfer L hu h ![0, μ, 0]
    rw [add_smul, smul_assoc, smul_assoc, mul_smul] at h'
    have e := congrArg (fun X => genD α (.E 1) • X) h'
    simp only [smul_zero, smul_add] at e
    rw [genD_smul_comm_K, genD_smul_comm_K,
      E_F_V_same α (isPrimitiveD_f₀ L _) (hasWeightD_f₀ L _) (i := 1) rfl,
      E_V_false α (isPrimitiveD_f₀ L _) (i := 1) rfl,
      show Function.update ![false, false, true] 1 true = ![false, true, true] by decide,
      smul_smul, ← add_smul] at e
    have e2 := indep_V L (lam := ![0, μ, 0]) (c := a * ((![0, μ, 0] : Fin 3 → K) 1 + 1) + b)
      (by rw [map_smul, LinearMap.smul_apply]; exact e)
    simpa using e2
  have k1 := key (-1)
  have k0 := key 0
  simp at k1 k0
  refine ⟨?_, k1⟩
  rw [k1, add_zero] at k0
  exact k0

/-- `F_2 V(-,+,+) f₀` and `V(-,+,-) f₀` are linearly independent. -/
theorem indep_pair2 {lam : Fin 3 → K} {a b : K}
    (h : L.ρ lam (a • (genD α (.F 2) * genD α (.V ![false, true, true]))
      + b • genD α (.V ![false, true, false])) L.f₀ = 0) : a = 0 ∧ b = 0 := by
  have hu : IsLowU L (a • (genD α (.F 2) * genD α (.V ![false, true, true]))
      + b • genD α (.V ![false, true, false])) :=
    (((isLowU_F L 2).mul (isLowU_V L rfl)).smul a).add ((isLowU_V L rfl).smul b)
  have key : ∀ μ : K, (a * (μ + 1) + b) = 0 := by
    intro μ
    have h' := low_transfer L hu h ![0, 0, μ]
    rw [add_smul, smul_assoc, smul_assoc, mul_smul] at h'
    have e := congrArg (fun X => genD α (.E 2) • X) h'
    simp only [smul_zero, smul_add] at e
    rw [genD_smul_comm_K, genD_smul_comm_K,
      E_F_V_same α (isPrimitiveD_f₀ L _) (hasWeightD_f₀ L _) (i := 2) rfl,
      E_V_false α (isPrimitiveD_f₀ L _) (i := 2) rfl,
      show Function.update ![false, true, false] 2 true = ![false, true, true] by decide,
      smul_smul, ← add_smul] at e
    have e2 := indep_V L (lam := ![0, 0, μ]) (c := a * ((![0, 0, μ] : Fin 3 → K) 2 + 1) + b)
      (by rw [map_smul, LinearMap.smul_apply]; exact e)
    simpa using e2
  have k1 := key (-1)
  have k0 := key 0
  simp at k1 k0
  refine ⟨?_, k1⟩
  rw [k1, add_zero] at k0
  exact k0

end OddSingularVector
