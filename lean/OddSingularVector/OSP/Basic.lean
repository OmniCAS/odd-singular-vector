/-
The enveloping algebra of `osp`: relations among the generators.

A relation of `UO` comes from an identity between matrices (`gen_bracket`). Three families are
used later:

* `gen_T_T`: the `T a b` satisfy the relations of `gl(N|M)`;
* `gen_P_T`: the bracket of `P c d` with `T a b` is a combination of generators `P`;
* `gen_Rp_T`: the bracket of `Rp c` with `T a b` is a multiple of a generator `Rp`.
-/
import OddSingularVector.Defs.OSP
import OddSingularVector.Basic

namespace OddSingularVector

universe u v

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### From matrices to the enveloping algebra -/

theorem mk_linearCombination (odd : Bool) (c : Gen N M →₀ K) :
    RingQuot.mkAlgHom K (RelO K odd N M) (Finsupp.linearCombination K (FreeAlgebra.ι K) c)
      = Finsupp.linearCombination K (gen K odd) c :=
  Finsupp.apply_linearCombination K (RingQuot.mkAlgHom K (RelO K odd N M)).toLinearMap
    (FreeAlgebra.ι K) c

/-- An identity between matrices gives a relation in the enveloping algebra. -/
theorem gen_bracket (odd : Bool) (x y : Gen N M) (c : Gen N M →₀ K)
    (h : mat K odd x * mat K odd y - sgO K x y • (mat K odd y * mat K odd x)
      = Finsupp.linearCombination K (mat K odd) c) :
    gen K odd x * gen K odd y - sgO K x y • (gen K odd y * gen K odd x)
      = Finsupp.linearCombination K (gen K odd) c := by
  have e := RingQuot.mkAlgHom_rel K (RelO.bracket (K := K) (odd := odd) x y c h)
  rw [mk_linearCombination] at e
  simp only [map_sub, map_mul, map_smul] at e
  exact e

/-- A linear relation between matrices gives a linear relation in the enveloping algebra. -/
theorem gen_lin (odd : Bool) (c : Gen N M →₀ K)
    (h : Finsupp.linearCombination K (mat K odd) c = 0) :
    Finsupp.linearCombination K (gen K odd) c = 0 := by
  have e := RingQuot.mkAlgHom_rel K (RelO.lin (K := K) (odd := odd) c h)
  rw [mk_linearCombination, map_zero] at e
  exact e

/-! ### Products of matrix units -/

theorem single_mul_single' (i j k l : IdxO N M) :
    Matrix.single i j (1 : K) * Matrix.single k l 1
      = if j = k then Matrix.single i l 1 else 0 := by
  split_ifs with h
  · subst h
    rw [Matrix.single_mul_single_same, mul_one]
  · exact Matrix.single_mul_single_of_ne (c := (1 : K)) i j k h 1

/-! ### The relations of `gl(N|M)` among the generators `T` -/

theorem mat_T_T (odd : Bool) (a b c d : Idx N M) :
    mat K odd (.T a b) * mat K odd (.T c d)
        - sgO K (.T a b) (.T c d) • (mat K odd (.T c d) * mat K odd (.T a b))
      = (if b = c then mat K odd (.T a d) else 0)
        - sgO K (.T a b) (.T c d) • (if d = a then mat K odd (.T c b) else 0) := by
  simp only [mat, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, single_mul_single',
    Option.some.injEq, Prod.mk.injEq, true_and, false_and, reduceCtorEq, ite_false, smul_zero,
    add_zero, zero_add]
  by_cases hbc : b = c <;> by_cases hda : d = a
  · subst hbc
    subst hda
    by_cases ha : (d : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;>
      simp [sigT, sgO, gpar, ← not_lt, ha, hb] <;> abel
  · subst hbc
    have hda' : ¬ a = d := fun e => hda e.symm
    by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> by_cases hd : (d : ℕ) < N <;>
      simp [sigT, sgO, gpar, ← not_lt, ha, hb, hd, hda, hda'] <;> abel
  · subst hda
    have hbc' : ¬ c = b := fun e => hbc e.symm
    by_cases ha : (d : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> by_cases hc : (c : ℕ) < N <;>
      simp [sigT, sgO, gpar, ← not_lt, ha, hb, hc, hbc, hbc'] <;> abel
  · have hda' : ¬ a = d := fun e => hda e.symm
    have hbc' : ¬ c = b := fun e => hbc e.symm
    simp [hbc, hda, hda', hbc']

/-- The sign of two generators `T` is the sign of `gl(N|M)`. -/
theorem sgO_T_T (a b c d : Idx N M) : sgO K (.T a b) (.T c d) = sgn K a b c d := by
  unfold sgO gpar sgn
  by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> by_cases hc : (c : ℕ) < N <;>
    by_cases hd : (d : ℕ) < N <;> simp [ha, hb, hc, hd]

theorem gen_T_T (odd : Bool) (a b c d : Idx N M) :
    gen K odd (.T a b) * gen K odd (.T c d)
        - sgn K a b c d • (gen K odd (.T c d) * gen K odd (.T a b))
      = (if b = c then gen K odd (.T a d) else 0)
        - sgn K a b c d • (if d = a then gen K odd (.T c b) else 0) := by
  have h := gen_bracket (K := K) odd (.T a b) (.T c d)
    ((if b = c then Finsupp.single (Gen.T a d) (1 : K) else 0)
      - sgO K (.T a b) (.T c d) • (if d = a then Finsupp.single (Gen.T c b) (1 : K) else 0))
    (by
      rw [mat_T_T]
      simp only [map_sub, map_smul, apply_ite (Finsupp.linearCombination K (mat K odd)),
        Finsupp.linearCombination_single, one_smul, map_zero])
  rw [sgO_T_T] at h
  rw [h]
  simp only [map_sub, map_smul, apply_ite (Finsupp.linearCombination K (gen K odd)),
    Finsupp.linearCombination_single, one_smul, map_zero]

/-! ### Brackets of the positive root vectors `P`, `Rp` with the generators `T` -/

theorem mat_P_T (odd : Bool) (a b c d : Idx N M) :
    mat K odd (.P c d) * mat K odd (.T a b)
        - sgO K (.P c d) (.T a b) • (mat K odd (.T a b) * mat K odd (.P c d))
      = (if b = d then sigT K a b • mat K odd (.P c a) else 0)
        + (if b = c then (sigT K a b * tauP K c d) • mat K odd (.P d a) else 0) := by
  simp only [mat, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, single_mul_single',
    Option.some.injEq, Prod.mk.injEq, true_and, false_and, reduceCtorEq, ite_false, smul_zero,
    add_zero, zero_add]
  by_cases hbd : b = d <;> by_cases hbc : b = c
  · subst hbd
    subst hbc
    by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;>
      simp [sigT, tauP, sgO, gpar, ← not_lt, ha, hb] <;> module
  · subst hbd
    have hbc' : ¬ c = b := fun e => hbc e.symm
    by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> by_cases hc : (c : ℕ) < N <;>
      simp [sigT, tauP, sgO, gpar, ← not_lt, ha, hb, hc, hbc, hbc'] <;> module
  · subst hbc
    have hbd' : ¬ d = b := fun e => hbd e.symm
    by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> by_cases hd : (d : ℕ) < N <;>
      simp [sigT, tauP, sgO, gpar, ← not_lt, ha, hb, hd, hbd, hbd'] <;> module
  · have hbd' : ¬ d = b := fun e => hbd e.symm
    have hbc' : ¬ c = b := fun e => hbc e.symm
    simp [hbc, hbd, hbd', hbc']

theorem gen_P_T (odd : Bool) (a b c d : Idx N M) :
    gen K odd (.P c d) * gen K odd (.T a b)
        - sgO K (.P c d) (.T a b) • (gen K odd (.T a b) * gen K odd (.P c d))
      = (if b = d then sigT K a b • gen K odd (.P c a) else 0)
        + (if b = c then (sigT K a b * tauP K c d) • gen K odd (.P d a) else 0) := by
  have h := gen_bracket (K := K) odd (.P c d) (.T a b)
    ((if b = d then Finsupp.single (Gen.P c a) (sigT K a b) else 0)
      + (if b = c then Finsupp.single (Gen.P d a) (sigT K a b * tauP K c d) else 0))
    (by
      rw [mat_P_T]
      simp only [map_add, apply_ite (Finsupp.linearCombination K (mat K odd)),
        Finsupp.linearCombination_single, map_zero])
  rw [h]
  simp only [map_add, apply_ite (Finsupp.linearCombination K (gen K odd)),
    Finsupp.linearCombination_single, map_zero]

theorem mat_Rp_T (odd : Bool) (a b c : Idx N M) :
    mat K odd (.Rp c) * mat K odd (.T a b)
        - sgO K (.Rp c) (.T a b) • (mat K odd (.T a b) * mat K odd (.Rp c))
      = if b = c then (-sgO K (.Rp c) (.T a b)) • mat K odd (.Rp a) else 0 := by
  cases odd
  · simp [mat]
  · simp only [mat, ite_true, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, single_mul_single',
      Option.some.injEq, Prod.mk.injEq, true_and, false_and, reduceCtorEq, ite_false, smul_zero,
      add_zero, zero_add]
    by_cases hbc : b = c
    · subst hbc
      by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;>
        simp [sigT, rhoP, sgO, gpar, ← not_lt, ha, hb] <;> module
    · have hbc' : ¬ c = b := fun e => hbc e.symm
      simp [hbc, hbc']

theorem gen_Rp_T (odd : Bool) (a b c : Idx N M) :
    gen K odd (.Rp c) * gen K odd (.T a b)
        - sgO K (.Rp c) (.T a b) • (gen K odd (.T a b) * gen K odd (.Rp c))
      = if b = c then (-sgO K (.Rp c) (.T a b)) • gen K odd (.Rp a) else 0 := by
  have h := gen_bracket (K := K) odd (.Rp c) (.T a b)
    (if b = c then Finsupp.single (Gen.Rp a) (-sgO K (.Rp c) (.T a b)) else 0)
    (by
      rw [mat_Rp_T]
      simp only [apply_ite (Finsupp.linearCombination K (mat K odd)),
        Finsupp.linearCombination_single, map_zero])
  rw [h]
  simp only [apply_ite (Finsupp.linearCombination K (gen K odd)),
    Finsupp.linearCombination_single, map_zero]

end OddSingularVector
