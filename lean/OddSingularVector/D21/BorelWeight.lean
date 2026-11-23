/-
The Verma modules `M_k(λ)` of the Borel subalgebra `k` of `D(2,1;α)` (`Defs/D21Borel.lean`): the
highest weight vector, the weight of `W_k(λ) v_λ⁺`, and homomorphisms of Verma modules.

* `WDk_weight`: `W_k(λ) w` has weight `λ - β` for every `w` of weight `λ`, every `k`, `s` and `α`:
  the factors `facD` commute with all `H j` (`commute_H_facDk_all`; the Casimir element of a copy
  commutes with its `H`), and `V(-s)` shifts the weight by `-β`. This does not use the Borel
  subalgebra.
* `vermaLiftDk`, `homVermaDk_eq_of_span`, `homVermaDk_eq_zero`: as `vermaLiftD`, `homD_eq_of_span`,
  `hom_eq_zero_of_primitiveD` (`D21/Indep.lean`, `D21/Final.lean`), for the Borel subalgebra `k`.
-/
import OddSingularVector.D21.Main
import OddSingularVector.Defs.D21Borel

namespace OddSingularVector

universe u v

variable {K : Type u} [Field K] (α : K)

/-! ### The highest weight vector -/

section Verma

variable (k : Fin 3) (lam : Fin 3 → K)

theorem smul_hwvDk (x : UD α) : x • hwvDk α k lam = Submodule.Quotient.mk x := by
  unfold hwvDk
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

theorem isPrimitiveDk_hwvDk : IsPrimitiveDk α k (hwvDk α k lam) := by
  intro g hg
  rw [smul_hwvDk, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨g, hg, rfl⟩)

theorem hasWeightD_hwvDk : HasWeightD α lam (hwvDk α k lam) := by
  intro i
  rw [smul_hwvDk, smul_hwvDk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)

end Verma

/-! ### The weight of `W_k(λ) w` -/

section Weight

theorem commute_H_casDk_self (i : Fin 3) : Commute (genD α (.H i)) (casD α i) := by
  have hE : genD α (.H i) * genD α (.E i)
      = genD α (.E i) * genD α (.H i) + (2 : K) • genD α (.E i) := by
    rw [genD_mul_even α rfl, bD_H_E, ite_pos' rfl]
  have hF : genD α (.H i) * genD α (.F i)
      = genD α (.F i) * genD α (.H i) + (-2 : K) • genD α (.F i) := by
    rw [genD_mul_even α rfl, bD_H_F, ite_pos' rfl]
  have h1 : Commute (genD α (.H i)) (genD α (.E i) * genD α (.F i)) := by
    show genD α (.H i) * (genD α (.E i) * genD α (.F i))
      = genD α (.E i) * genD α (.F i) * genD α (.H i)
    rw [← mul_assoc, hE, add_mul, mul_assoc (genD α (.E i)) (genD α (.H i)) (genD α (.F i)), hF,
      mul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc, add_assoc, ← add_smul]
    norm_num
  have h2 : Commute (genD α (.H i)) (genD α (.F i) * genD α (.E i)) := by
    show genD α (.H i) * (genD α (.F i) * genD α (.E i))
      = genD α (.F i) * genD α (.E i) * genD α (.H i)
    rw [← mul_assoc, hF, add_mul, mul_assoc (genD α (.F i)) (genD α (.H i)) (genD α (.E i)), hE,
      mul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc, add_assoc, ← add_smul]
    norm_num
  have h3 : Commute (genD α (.H i)) (genD α (.H i) * genD α (.H i)) :=
    (Commute.refl _).mul_right (Commute.refl _)
  unfold casD
  exact (h1.add_right h2).add_right (h3.smul_right _)

theorem commute_H_facDk_all (lam : Fin 3 → K) (s : Fin 3 → Bool) (i j : Fin 3) :
    Commute (genD α (.H j)) (facD α lam s i) := by
  by_cases h : i = j
  · subst h
    unfold facD
    split_ifs
    · exact (commute_H_casDk_self α i).sub_right (Algebra.commute_algebraMap_right _ _)
    · exact Commute.one_right _
  · exact commute_H_facD α lam s h

theorem hasWeightDk_smul_of_commute {M : Type v} [AddCommGroup M] [Module (UD α) M] {u : UD α}
    (hu : ∀ i, Commute (genD α (.H i)) u) {mu : Fin 3 → K} {X : M} (hX : HasWeightD α mu X) :
    HasWeightD α mu (u • X) := by
  intro i
  rw [smul_comm_of_commute α (hu i), hX i,
    smul_comm_of_commute α (Algebra.commute_algebraMap_right (mu i) u)]

/-- **`W_k(λ) w` has weight `λ - β`**, for every `k`, `s` and `α`. -/
theorem WDk_weight {M : Type v} [AddCommGroup M] [Module (UD α) M] [Module K M]
    [IsScalarTower K (UD α) M] (k : Fin 3) {lam : Fin 3 → K} {w : M} (hwt : HasWeightD α lam w)
    (s : Fin 3 → Bool) : HasWeightD α (shiftD lam s) (WDk α k lam s • w) := by
  unfold WDk
  rw [mul_smul, mul_smul]
  refine hasWeightDk_smul_of_commute α (commute_H_facDk_all α lam s _)
    (hasWeightDk_smul_of_commute α (commute_H_facDk_all α lam s _) ?_)
  refine (hasWeightD_V α hwt (fun i => !s i)).congr' α ?_
  funext i
  cases h : s i <;> simp [shiftD, sgnD, h, sub_eq_add_neg]

end Weight

/-! ### Homomorphisms of Verma modules -/

section Hom

variable {α} {k : Fin 3}

/-- The homomorphism from the Verma module determined by a vector of weight `μ` annihilated by the
positive generators of the Borel subalgebra `k`. -/
noncomputable def vermaLiftDk {W : Type v} [AddCommGroup W] [Module (UD α) W]
    (mu : Fin 3 → K) (y : W) (hy : IsPrimitiveDk α k y) (hw : HasWeightD α mu y) :
    VermaDk α k mu →ₗ[UD α] W :=
  (vermaIdealDk α k mu).liftQ (LinearMap.toSpanSingleton (UD α) W y) (by
    unfold vermaIdealDk
    rw [Submodule.span_le]
    rintro x (⟨g, hg, rfl⟩ | ⟨a, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hy g hg
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
        sub_eq_zero]
      exact hw a)

theorem vermaLiftDk_hwvDk {W : Type v} [AddCommGroup W] [Module (UD α) W]
    (mu : Fin 3 → K) (y : W) (hy : IsPrimitiveDk α k y) (hw : HasWeightD α mu y) :
    vermaLiftDk mu y hy hw (hwvDk α k mu) = y := by
  unfold vermaLiftDk hwvDk
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-- `Hom(M_k(μ), M_k(λ))` is one-dimensional when a non-zero primitive vector `y` of weight `μ`
spans the primitive vectors of weight `μ`. -/
theorem homVermaDk_eq_of_span (lam mu : Fin 3 → K) {y : VermaDk α k lam}
    (hyP : IsPrimitiveDk α k y) (hyW : HasWeightD α mu y) (hy0 : y ≠ 0)
    (hspan : ∀ w : VermaDk α k lam, IsPrimitiveDk α k w → HasWeightD α mu w →
      ∃ c : K, w = algebraMap K (UD α) c • y) :
    ∃ f : VermaDk α k mu →ₗ[UD α] VermaDk α k lam, f ≠ 0 ∧
      ∀ g : VermaDk α k mu →ₗ[UD α] VermaDk α k lam,
        ∃ c : K, ∀ x, g x = algebraMap K (UD α) c • f x := by
  refine ⟨vermaLiftDk mu y hyP hyW, ?_, ?_⟩
  · intro h
    have e := vermaLiftDk_hwvDk mu y hyP hyW
    rw [h, LinearMap.zero_apply] at e
    exact hy0 e.symm
  · intro g
    have hgP : IsPrimitiveDk α k (g (hwvDk α k mu)) := by
      intro x hx
      rw [← map_smul, isPrimitiveDk_hwvDk α k mu x hx, map_zero]
    have hgW : HasWeightD α mu (g (hwvDk α k mu)) := by
      intro a
      rw [← map_smul, hasWeightD_hwvDk α k mu a, map_smul]
    obtain ⟨c, hc⟩ := hspan _ hgP hgW
    refine ⟨c, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← smul_hwvDk, map_smul, map_smul, hc, vermaLiftDk_hwvDk]
    exact smul_comm_of_commute α (Algebra.commute_algebraMap_right c a) y

/-- A homomorphism `M_k(μ) → M_k(λ)` is zero when there is no non-zero primitive vector of
weight `μ`. -/
theorem homVermaDk_eq_zero (lam mu : Fin 3 → K)
    (h : ∀ w : VermaDk α k lam, IsPrimitiveDk α k w → HasWeightD α mu w → w = 0)
    (f : VermaDk α k mu →ₗ[UD α] VermaDk α k lam) : f = 0 := by
  have hf : f (hwvDk α k mu) = 0 := by
    refine h _ ?_ ?_
    · intro x hx
      rw [← map_smul, isPrimitiveDk_hwvDk α k mu x hx, map_zero]
    · intro a
      rw [← map_smul, hasWeightD_hwvDk α k mu a, map_smul]
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← smul_hwvDk, map_smul, hf, smul_zero, LinearMap.zero_apply]

end Hom

end OddSingularVector
