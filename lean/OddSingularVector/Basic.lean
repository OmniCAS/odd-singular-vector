/-
Basic facts about `U(gl(m|n))` and its modules: the commutation relations in the form used in the
proofs, the highest weight vector of a Verma module, weights of `E_{a,b} w`.
-/
import OddSingularVector.Defs.GL
import OddSingularVector.Util
import Mathlib.Tactic

namespace OddSingularVector

universe u v

variable {K : Type u} [Field K] {m n : ℕ}

/-! ### The relations -/

/-- The defining relation: `E_{i,j} E_{k,l} = ± E_{k,l} E_{i,j} + δ_{j,k} E_{i,l} ∓ δ_{l,i} E_{k,j}`. -/
theorem E_mul_E (i j k l : Idx m n) :
    E K i j * E K k l = sgn K i j k l • (E K k l * E K i j)
      + (if j = k then E K i l else 0) - sgn K i j k l • (if l = i then E K k j else 0) := by
  have h := RingQuot.mkAlgHom_rel K (Rel.bracket (K := K) i j k l)
  simp only [map_sub, map_mul, map_smul, apply_ite (RingQuot.mkAlgHom K (Rel K m n)), map_zero] at h
  have h' : E K i j * E K k l - sgn K i j k l • (E K k l * E K i j)
      = (if j = k then E K i l else 0) - sgn K i j k l • (if l = i then E K k j else 0) := h
  rw [sub_eq_iff_eq_add] at h'
  rw [h']
  abel

theorem sgn_eq_one_or (i j k l : Idx m n) : sgn K i j k l = 1 ∨ sgn K i j k l = -1 := by
  unfold sgn
  split_ifs <;> simp

section Module

variable {M : Type v} [AddCommGroup M] [Module (U K m n) M] [Module K M]
  [IsScalarTower K (U K m n) M]

/-- The relation, acting on a vector. -/
theorem E_smul_E_smul (i j k l : Idx m n) (w : M) :
    E K i j • E K k l • w = sgn K i j k l • (E K k l • E K i j • w)
      + (if j = k then E K i l • w else 0) - sgn K i j k l • (if l = i then E K k j • w else 0) := by
  rw [← mul_smul, E_mul_E, sub_smul, add_smul, smul_assoc, mul_smul, smul_assoc]
  congr 1
  · congr 1
    split_ifs <;> simp
  · congr 1
    split_ifs <;> simp

/-- Scalars of `K` commute with the action of `U`. -/
theorem smul_comm' (a : K) (x : U K m n) (w : M) : x • a • w = a • x • w := by
  rw [← algebraMap_smul (U K m n) a w, ← mul_smul, ← Algebra.commutes, mul_smul,
    algebraMap_smul]

theorem hasWeight_iff (mu : Idx m n → K) (w : M) :
    HasWeight K mu w ↔ ∀ i : Idx m n, E K i i • w = mu i • w := by
  unfold HasWeight
  simp only [algebraMap_smul]

/-- If `w` has weight `μ` then `E_{a,b} w` has weight `μ + ε_a - ε_b`. -/
theorem HasWeight.E_smul {mu : Idx m n → K} {w : M} (hw : HasWeight K mu w) (a b : Idx m n)
    (hab : a ≠ b) :
    HasWeight K (fun i => mu i + (if i = a then 1 else 0) - (if i = b then 1 else 0))
      (E K a b • w) := by
  rw [hasWeight_iff] at hw ⊢
  intro i
  rw [E_smul_E_smul, hw i, smul_comm']
  have hs : sgn K i i a b = 1 := by
    unfold sgn
    simp
  rw [hs, one_smul, one_smul]
  by_cases hia : i = a
  · subst hia
    have hib : ¬ b = i := fun h => hab h.symm
    have hib' : ¬ i = b := hab
    simp [hib, hib', add_smul]
  · by_cases hib : i = b
    · subst hib
      have : ¬ a = i := fun h => hia h.symm
      simp [hia, sub_smul]
    · have h1 : ¬ b = i := fun h => hib h.symm
      simp [hia, hib, h1]

end Module

/-! ### The highest weight vector of a Verma module -/

theorem E_smul_hwv_of_lt (lam : Idx m n → K) {i j : Idx m n} (h : i < j) :
    E K i j • hwv lam = 0 := by
  unfold hwv
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one]
  exact Submodule.subset_span (Or.inl ⟨i, j, h, rfl⟩)

theorem E_diag_smul_hwv (lam : Idx m n → K) (i : Idx m n) :
    E K i i • hwv lam = algebraMap K (U K m n) (lam i) • hwv lam := by
  unfold hwv
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one, smul_eq_mul,
    mul_one]
  exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)

theorem isPrimitive_hwv (lam : Idx m n → K) : IsPrimitive K m n (hwv lam) :=
  fun _ _ h => E_smul_hwv_of_lt lam h

theorem hasWeight_hwv (lam : Idx m n → K) : HasWeight K lam (hwv lam) :=
  fun i => E_diag_smul_hwv lam i

end OddSingularVector
