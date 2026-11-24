/-
The isomorphism `U(gl(m|n)) ≅ U(gl(n|m))` of Proposition 9.2 (the second Borel subalgebra of
`gl(m|n)`, `Defs/GLSecond.lean`).

The bijection `σ = finAddFlip : Idx m n ≃ Idx n m` of the positions sends `i < m` to `n + i` and
`i ≥ m` to `i - m` (`val_finAddFlip_Gl2`); so `place2 i = σ i` (`place2_eq_Gl2`), `σ` is an
involution (`finAddFlip_finAddFlip_Gl2`), and `i < m ↔ ¬ σ i < n` (`finAddFlip_lt_Gl2`). Hence the
sign of the relations is unchanged (`sgn_finAddFlip_Gl2`: "exactly one of `i, j` is `< m`" is
"exactly one of `σ i, σ j` is `< n`"), and `E_{i,j} ↦ E_{σ i, σ j}` respects the defining relations of
`U(gl(m|n))`. It gives `phiGl2 K m n : U K m n →ₐ[K] U K n m`; `phiGl2 K n m` is its inverse
(`phiGl2_comp`), and `phiEquivGl2` is the isomorphism.
-/
import OddSingularVector.Defs.GLSecond
import OddSingularVector.Basic
import Mathlib.Logic.Equiv.Fin.Basic

namespace OddSingularVector

universe u

variable {K : Type u} [Field K] {m n : ℕ}

/-! ### The bijection of the positions -/

theorem val_finAddFlip_Gl2 (i : Fin (m + n)) :
    ((finAddFlip i : Fin (n + m)) : ℕ) = if (i : ℕ) < m then n + (i : ℕ) else (i : ℕ) - m := by
  obtain ⟨k, hk⟩ := i
  split_ifs with h
  · rw [finAddFlip_apply_mk_left h]
  · rw [finAddFlip_apply_mk_right (not_lt.mp h) hk]

theorem finAddFlip_finAddFlip_Gl2 (i : Fin (m + n)) :
    (finAddFlip (finAddFlip i : Fin (n + m)) : Fin (m + n)) = i := by
  apply Fin.ext
  have hi := i.isLt
  rw [val_finAddFlip_Gl2, val_finAddFlip_Gl2]
  split_ifs <;> omega

theorem finAddFlip_lt_Gl2 (i : Fin (m + n)) :
    ((finAddFlip i : Fin (n + m)) : ℕ) < n ↔ ¬ (i : ℕ) < m := by
  have hi := i.isLt
  rw [val_finAddFlip_Gl2]
  split_ifs <;> omega

theorem place2_eq_Gl2 (i : Idx m n) : place2 i = ((finAddFlip i : Idx n m) : ℕ) := by
  unfold place2
  rw [val_finAddFlip_Gl2]

theorem sgn_finAddFlip_Gl2 (i j k l : Idx m n) :
    sgn K (finAddFlip i : Idx n m) (finAddFlip j) (finAddFlip k) (finAddFlip l) = sgn K i j k l := by
  unfold sgn
  simp only [finAddFlip_lt_Gl2, not_iff_not]

/-! ### The algebra homomorphism -/

/-- The defining relation of `U(gl(m|n))`, as an equation in `U K m n`. -/
theorem E_rel_Gl2 (a b c d : Idx m n) :
    E K a b * E K c d - sgn K a b c d • (E K c d * E K a b)
      = (if b = c then E K a d else 0) - sgn K a b c d • (if d = a then E K c b else 0) := by
  have h := RingQuot.mkAlgHom_rel K (Rel.bracket (K := K) a b c d)
  simp only [map_sub, map_mul, map_smul, apply_ite (RingQuot.mkAlgHom K (Rel K m n)),
    map_zero] at h
  exact h

variable (K m n) in
/-- `E_{i,j} ↦ E_{σ i, σ j}` on the free algebra. -/
noncomputable def freeLiftGl2 : FreeAlgebra K (Idx m n × Idx m n) →ₐ[K] U K n m :=
  FreeAlgebra.lift K fun x => E K (finAddFlip x.1) (finAddFlip x.2)

theorem freeLiftGl2_ι (i j : Idx m n) :
    freeLiftGl2 K m n (FreeAlgebra.ι K (i, j)) = E K (finAddFlip i) (finAddFlip j) := by
  unfold freeLiftGl2
  rw [FreeAlgebra.lift_ι_apply]

theorem freeLiftGl2_ite (c : Prop) [Decidable c] (x : FreeAlgebra K (Idx m n × Idx m n)) :
    freeLiftGl2 K m n (if c then x else 0) = if c then freeLiftGl2 K m n x else 0 := by
  split_ifs <;> simp

theorem freeLiftGl2_rel :
    ∀ ⦃x y : FreeAlgebra K (Idx m n × Idx m n)⦄, Rel K m n x y →
      freeLiftGl2 K m n x = freeLiftGl2 K m n y := by
  rintro _ _ ⟨i, j, k, l⟩
  simp only [map_sub, map_mul, map_smul, freeLiftGl2_ite, freeLiftGl2_ι]
  rw [← sgn_finAddFlip_Gl2 (K := K) i j k l, E_rel_Gl2]
  simp only [finAddFlip.injective.eq_iff]

variable (K m n) in
/-- **The algebra homomorphism `U(gl(m|n)) → U(gl(n|m))`, `E_{i,j} ↦ E_{σ i, σ j}`.** -/
noncomputable def phiGl2 : U K m n →ₐ[K] U K n m :=
  RingQuot.liftAlgHom K ⟨freeLiftGl2 K m n, freeLiftGl2_rel⟩

theorem phiGl2_E (i j : Idx m n) :
    phiGl2 K m n (E K i j) = E K (finAddFlip i) (finAddFlip j) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K _ freeLiftGl2_rel (FreeAlgebra.ι K (i, j))).trans
    (freeLiftGl2_ι i j)

theorem phiGl2_comp : (phiGl2 K n m).comp (phiGl2 K m n) = AlgHom.id K (U K m n) := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext x
  obtain ⟨i, j⟩ := x
  change phiGl2 K n m (phiGl2 K m n (E K i j)) = E K i j
  rw [phiGl2_E, phiGl2_E, finAddFlip_finAddFlip_Gl2, finAddFlip_finAddFlip_Gl2]

theorem phiGl2_phiGl2 (x : U K m n) : phiGl2 K n m (phiGl2 K m n x) = x :=
  AlgHom.congr_fun phiGl2_comp x

variable (K m n) in
/-- **The isomorphism `U(gl(m|n)) ≃ U(gl(n|m))`.** -/
noncomputable def phiEquivGl2 : U K m n ≃ₐ[K] U K n m :=
  AlgEquiv.ofAlgHom (phiGl2 K m n) (phiGl2 K n m) phiGl2_comp phiGl2_comp

theorem phiEquivGl2_apply (x : U K m n) : phiEquivGl2 K m n x = phiGl2 K m n x := rfl

end OddSingularVector
