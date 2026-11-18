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

/-! ### The other brackets used to straighten monomials -/

set_option linter.unusedSimpArgs false

/-- Decide the signs: unfold the sign functions, use the given facts, and compare. -/
macro "osp_signs" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [-Matrix.smul_single, sigT, tauP, tauQ, rhoP, sgO, gpar, ← not_lt, $hs,*] <;>
    module))

/-- Expand the products of the matrices of generators. -/
macro "osp_expand" : tactic =>
  `(tactic| simp only [mat, ite_true, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, single_mul_single', Option.some.injEq, Prod.mk.injEq, true_and, false_and,
    reduceCtorEq, ite_false, smul_zero, add_zero, zero_add, sub_zero, zero_sub])

theorem mat_T_Q (odd : Bool) (a b c d : Idx N M) :
    mat K odd (.T a b) * mat K odd (.Q c d)
        - sgO K (.T a b) (.Q c d) • (mat K odd (.Q c d) * mat K odd (.T a b))
      = (if a = c then sigT K a b • mat K odd (.Q b d) else 0)
        + (if a = d then (sigT K a b * tauQ K c d) • mat K odd (.Q b c) else 0) := by
  osp_expand
  by_cases hac : a = c <;> by_cases had : a = d
  · subst hac
    subst had
    by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> osp_signs [ha, hb]
  · subst hac
    have had' : ¬ d = a := fun e => had e.symm
    by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> by_cases hd : (d : ℕ) < N <;>
      osp_signs [ha, hb, hd, had, had']
  · subst had
    have hac' : ¬ c = a := fun e => hac e.symm
    by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> by_cases hc : (c : ℕ) < N <;>
      osp_signs [ha, hb, hc, hac, hac']
  · have had' : ¬ d = a := fun e => had e.symm
    have hac' : ¬ c = a := fun e => hac e.symm
    simp [hac, had, had', hac']

theorem mat_Tdiag_Q (odd : Bool) (c a b : Idx N M) :
    mat K odd (.T c c) * mat K odd (.Q a b) - mat K odd (.Q a b) * mat K odd (.T c c)
      = (-((if c = a then (1 : K) else 0) + (if c = b then 1 else 0))) • mat K odd (.Q a b) := by
  osp_expand
  by_cases hca : c = a <;> by_cases hcb : c = b
  · subst hca
    subst hcb
    by_cases hc : (c : ℕ) < N <;> osp_signs [hc]
  · subst hca
    have hcb' : ¬ b = c := fun e => hcb e.symm
    by_cases hc : (c : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> osp_signs [hc, hb, hcb, hcb']
  · subst hcb
    have hca' : ¬ a = c := fun e => hca e.symm
    by_cases hc : (c : ℕ) < N <;> by_cases ha : (a : ℕ) < N <;> osp_signs [hc, ha, hca, hca']
  · have hcb' : ¬ b = c := fun e => hcb e.symm
    have hca' : ¬ a = c := fun e => hca e.symm
    simp [hca, hcb, hca', hcb']

theorem mat_T_Rm (odd : Bool) (a b c : Idx N M) :
    mat K odd (.T a b) * mat K odd (.Rm c)
        - sgO K (.T a b) (.Rm c) • (mat K odd (.Rm c) * mat K odd (.T a b))
      = if a = c then sigT K a b • mat K odd (.Rm b) else 0 := by
  cases odd
  · simp [mat]
  · osp_expand
    by_cases hac : a = c
    · subst hac
      by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> osp_signs [ha, hb]
    · have hac' : ¬ c = a := fun e => hac e.symm
      simp [hac, hac']

theorem mat_P_Rm (odd : Bool) (a b c : Idx N M) :
    mat K odd (.P a b) * mat K odd (.Rm c)
        - sgO K (.P a b) (.Rm c) • (mat K odd (.Rm c) * mat K odd (.P a b))
      = (if b = c then mat K odd (.Rp a) else 0)
        + (if a = c then tauP K a b • mat K odd (.Rp b) else 0) := by
  cases odd
  · simp [mat]
  · osp_expand
    by_cases hbc : b = c <;> by_cases hac : a = c
    · subst hbc
      subst hac
      by_cases ha : (a : ℕ) < N <;> osp_signs [ha]
    · subst hbc
      have hac' : ¬ b = a := fun e => hac e.symm
      by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> osp_signs [ha, hb, hac, hac']
    · subst hac
      have hbc' : ¬ a = b := fun e => hbc e.symm
      by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> osp_signs [ha, hb, hbc, hbc']
    · have hbc' : ¬ c = b := fun e => hbc e.symm
      have hac' : ¬ c = a := fun e => hac e.symm
      simp [hbc, hac, hbc', hac']

theorem mat_Rp_Q (odd : Bool) (e c d : Idx N M) :
    mat K odd (.Rp e) * mat K odd (.Q c d)
        - sgO K (.Rp e) (.Q c d) • (mat K odd (.Q c d) * mat K odd (.Rp e))
      = (if e = c then (-rhoP K e) • mat K odd (.Rm d) else 0)
        + (if e = d then (-sgO K (.Rp e) (.Q c d)) • mat K odd (.Rm c) else 0) := by
  cases odd
  · simp [mat]
  · osp_expand
    by_cases hec : e = c <;> by_cases hed : e = d
    · subst hec
      subst hed
      by_cases he : (e : ℕ) < N <;> osp_signs [he]
    · subst hec
      have hed' : ¬ d = e := fun h => hed h.symm
      by_cases he : (e : ℕ) < N <;> by_cases hd : (d : ℕ) < N <;> osp_signs [he, hd, hed, hed']
    · subst hed
      have hec' : ¬ c = e := fun h => hec h.symm
      by_cases he : (e : ℕ) < N <;> by_cases hc : (c : ℕ) < N <;> osp_signs [he, hc, hec, hec']
    · have hed' : ¬ d = e := fun h => hed h.symm
      have hec' : ¬ c = e := fun h => hec h.symm
      simp [hec, hed, hed', hec']

theorem mat_Rp_Rm (e c : Idx N M) :
    mat K true (.Rp e) * mat K true (.Rm c)
        - sgO K (.Rp e) (.Rm c) • (mat K true (.Rm c) * mat K true (.Rp e))
      = (-1 : K) • mat K true (.T e c) := by
  osp_expand
  by_cases hec : e = c
  · subst hec
    by_cases he : (e : ℕ) < N <;> osp_signs [he]
  · have hec' : ¬ c = e := fun h => hec h.symm
    by_cases he : (e : ℕ) < N <;> by_cases hc : (c : ℕ) < N <;> osp_signs [he, hc, hec, hec']

theorem mat_P_Q (odd : Bool) (a b c d : Idx N M) :
    mat K odd (.P a b) * mat K odd (.Q c d)
        - sgO K (.P a b) (.Q c d) • (mat K odd (.Q c d) * mat K odd (.P a b))
      = (if b = c then mat K odd (.T a d) else 0)
        + (if b = d then tauQ K c d • mat K odd (.T a c) else 0)
        + (if a = c then tauP K a b • mat K odd (.T b d) else 0)
        + (if a = d then (tauP K a b * tauQ K c d) • mat K odd (.T b c) else 0) := by
  osp_expand
  by_cases hbc : b = c
  · subst hbc
    by_cases hbd : b = d
    · subst hbd
      by_cases hab : a = b
      · subst hab
        by_cases ha : (a : ℕ) < N <;> osp_signs [ha]
      · have hab' : ¬ b = a := fun e => hab e.symm
        by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> osp_signs [ha, hb, hab, hab']
    · have hbd' : ¬ d = b := fun e => hbd e.symm
      by_cases hab : a = b
      · subst hab
        by_cases ha : (a : ℕ) < N <;> by_cases hd : (d : ℕ) < N <;> osp_signs [ha, hd, hbd, hbd']
      · have hab' : ¬ b = a := fun e => hab e.symm
        by_cases had : a = d
        · subst had
          by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;>
            osp_signs [ha, hb, hab, hab']
        · have had' : ¬ d = a := fun e => had e.symm
          by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> by_cases hd : (d : ℕ) < N <;>
            osp_signs [ha, hb, hd, hab, hab', hbd, hbd', had, had']
  · have hbc' : ¬ c = b := fun e => hbc e.symm
    by_cases hbd : b = d
    · subst hbd
      by_cases hac : a = c
      · subst hac
        by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> osp_signs [ha, hb, hbc, hbc']
      · have hac' : ¬ c = a := fun e => hac e.symm
        by_cases hab : a = b
        · subst hab
          by_cases ha : (a : ℕ) < N <;> by_cases hc : (c : ℕ) < N <;>
            osp_signs [ha, hc, hbc, hbc', hac, hac']
        · have hab' : ¬ b = a := fun e => hab e.symm
          by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> by_cases hc : (c : ℕ) < N <;>
            osp_signs [ha, hb, hc, hbc, hbc', hac, hac', hab, hab']
    · have hbd' : ¬ d = b := fun e => hbd e.symm
      by_cases hac : a = c
      · subst hac
        by_cases had : a = d
        · subst had
          by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;>
            osp_signs [ha, hb, hbc, hbc']
        · have had' : ¬ d = a := fun e => had e.symm
          by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> by_cases hd : (d : ℕ) < N <;>
            osp_signs [ha, hb, hd, hbc, hbc', hbd, hbd', had, had']
      · have hac' : ¬ c = a := fun e => hac e.symm
        by_cases had : a = d
        · subst had
          by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> by_cases hc : (c : ℕ) < N <;>
            osp_signs [ha, hb, hc, hbc, hbc', hbd, hbd', hac, hac']
        · have had' : ¬ d = a := fun e => had e.symm
          simp [hbc, hbc', hbd, hbd', hac, hac', had, had']

/-! ### The corresponding relations of the enveloping algebra -/

/-- A generator `T c c` is even. -/
theorem sgO_Tdiag (c : Idx N M) (x : Gen N M) : sgO K (.T c c) x = 1 := by
  simp [sgO, gpar]

theorem gen_T_Q (odd : Bool) (a b c d : Idx N M) :
    gen K odd (.T a b) * gen K odd (.Q c d)
        - sgO K (.T a b) (.Q c d) • (gen K odd (.Q c d) * gen K odd (.T a b))
      = (if a = c then sigT K a b • gen K odd (.Q b d) else 0)
        + (if a = d then (sigT K a b * tauQ K c d) • gen K odd (.Q b c) else 0) := by
  have h := gen_bracket (K := K) odd (.T a b) (.Q c d)
    ((if a = c then Finsupp.single (Gen.Q b d) (sigT K a b) else 0)
      + (if a = d then Finsupp.single (Gen.Q b c) (sigT K a b * tauQ K c d) else 0))
    (by
      rw [mat_T_Q]
      simp only [map_add, apply_ite (Finsupp.linearCombination K (mat K odd)),
        Finsupp.linearCombination_single, map_zero])
  rw [h]
  simp only [map_add, apply_ite (Finsupp.linearCombination K (gen K odd)),
    Finsupp.linearCombination_single, map_zero]

theorem gen_Tdiag_Q (odd : Bool) (c a b : Idx N M) :
    gen K odd (.T c c) * gen K odd (.Q a b)
      = gen K odd (.Q a b) * gen K odd (.T c c)
        - ((if c = a then (1 : K) else 0) + (if c = b then 1 else 0)) • gen K odd (.Q a b) := by
  have h := gen_bracket (K := K) odd (.T c c) (.Q a b)
    (Finsupp.single (Gen.Q a b) (-((if c = a then (1 : K) else 0) + (if c = b then 1 else 0))))
    (by
      rw [sgO_Tdiag, one_smul, mat_Tdiag_Q, Finsupp.linearCombination_single])
  rw [sgO_Tdiag, one_smul, Finsupp.linearCombination_single, neg_smul] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  abel

theorem gen_T_Rm (odd : Bool) (a b c : Idx N M) :
    gen K odd (.T a b) * gen K odd (.Rm c)
        - sgO K (.T a b) (.Rm c) • (gen K odd (.Rm c) * gen K odd (.T a b))
      = if a = c then sigT K a b • gen K odd (.Rm b) else 0 := by
  have h := gen_bracket (K := K) odd (.T a b) (.Rm c)
    (if a = c then Finsupp.single (Gen.Rm b) (sigT K a b) else 0)
    (by
      rw [mat_T_Rm]
      simp only [apply_ite (Finsupp.linearCombination K (mat K odd)),
        Finsupp.linearCombination_single, map_zero])
  rw [h]
  simp only [apply_ite (Finsupp.linearCombination K (gen K odd)),
    Finsupp.linearCombination_single, map_zero]

theorem gen_P_Q (odd : Bool) (a b c d : Idx N M) :
    gen K odd (.P a b) * gen K odd (.Q c d)
        - sgO K (.P a b) (.Q c d) • (gen K odd (.Q c d) * gen K odd (.P a b))
      = (if b = c then gen K odd (.T a d) else 0)
        + (if b = d then tauQ K c d • gen K odd (.T a c) else 0)
        + (if a = c then tauP K a b • gen K odd (.T b d) else 0)
        + (if a = d then (tauP K a b * tauQ K c d) • gen K odd (.T b c) else 0) := by
  have h := gen_bracket (K := K) odd (.P a b) (.Q c d)
    ((if b = c then Finsupp.single (Gen.T a d) (1 : K) else 0)
      + (if b = d then Finsupp.single (Gen.T a c) (tauQ K c d) else 0)
      + (if a = c then Finsupp.single (Gen.T b d) (tauP K a b) else 0)
      + (if a = d then Finsupp.single (Gen.T b c) (tauP K a b * tauQ K c d) else 0))
    (by
      rw [mat_P_Q]
      simp only [map_add, apply_ite (Finsupp.linearCombination K (mat K odd)),
        Finsupp.linearCombination_single, map_zero, one_smul])
  rw [h]
  simp only [map_add, apply_ite (Finsupp.linearCombination K (gen K odd)),
    Finsupp.linearCombination_single, map_zero, one_smul]

theorem gen_P_Rm (odd : Bool) (a b c : Idx N M) :
    gen K odd (.P a b) * gen K odd (.Rm c)
        - sgO K (.P a b) (.Rm c) • (gen K odd (.Rm c) * gen K odd (.P a b))
      = (if b = c then gen K odd (.Rp a) else 0)
        + (if a = c then tauP K a b • gen K odd (.Rp b) else 0) := by
  have h := gen_bracket (K := K) odd (.P a b) (.Rm c)
    ((if b = c then Finsupp.single (Gen.Rp a) (1 : K) else 0)
      + (if a = c then Finsupp.single (Gen.Rp b) (tauP K a b) else 0))
    (by
      rw [mat_P_Rm]
      simp only [map_add, apply_ite (Finsupp.linearCombination K (mat K odd)),
        Finsupp.linearCombination_single, map_zero, one_smul])
  rw [h]
  simp only [map_add, apply_ite (Finsupp.linearCombination K (gen K odd)),
    Finsupp.linearCombination_single, map_zero, one_smul]

theorem gen_Rp_Q (odd : Bool) (e c d : Idx N M) :
    gen K odd (.Rp e) * gen K odd (.Q c d)
        - sgO K (.Rp e) (.Q c d) • (gen K odd (.Q c d) * gen K odd (.Rp e))
      = (if e = c then (-rhoP K e) • gen K odd (.Rm d) else 0)
        + (if e = d then (-sgO K (.Rp e) (.Q c d)) • gen K odd (.Rm c) else 0) := by
  have h := gen_bracket (K := K) odd (.Rp e) (.Q c d)
    ((if e = c then Finsupp.single (Gen.Rm d) (-rhoP K e) else 0)
      + (if e = d then Finsupp.single (Gen.Rm c) (-sgO K (.Rp e) (.Q c d)) else 0))
    (by
      rw [mat_Rp_Q]
      simp only [map_add, apply_ite (Finsupp.linearCombination K (mat K odd)),
        Finsupp.linearCombination_single, map_zero])
  rw [h]
  simp only [map_add, apply_ite (Finsupp.linearCombination K (gen K odd)),
    Finsupp.linearCombination_single, map_zero]

/-- For `osp(2M|2N)` the generators `Rp` are zero. -/
theorem gen_Rp_false (a : Idx N M) : gen K false (.Rp a) = 0 := by
  have h := gen_lin (K := K) false (Finsupp.single (Gen.Rp a) (1 : K))
    (by rw [Finsupp.linearCombination_single, one_smul]; rfl)
  rwa [Finsupp.linearCombination_single, one_smul] at h

/-- For `osp(2M|2N)` the generators `Rm` are zero. -/
theorem gen_Rm_false (a : Idx N M) : gen K false (.Rm a) = 0 := by
  have h := gen_lin (K := K) false (Finsupp.single (Gen.Rm a) (1 : K))
    (by rw [Finsupp.linearCombination_single, one_smul]; rfl)
  rwa [Finsupp.linearCombination_single, one_smul] at h

theorem gen_Rp_Rm (odd : Bool) (e c : Idx N M) :
    gen K odd (.Rp e) * gen K odd (.Rm c)
        - sgO K (.Rp e) (.Rm c) • (gen K odd (.Rm c) * gen K odd (.Rp e))
      = if odd then (-1 : K) • gen K odd (.T e c) else 0 := by
  cases odd
  · rw [gen_Rp_false, zero_mul, mul_zero, smul_zero, sub_zero]
    rfl
  · have h := gen_bracket (K := K) true (.Rp e) (.Rm c) (Finsupp.single (Gen.T e c) (-1 : K))
      (by rw [mat_Rp_Rm, Finsupp.linearCombination_single])
    rw [h, Finsupp.linearCombination_single]
    rfl

/-! ### Induction on the enveloping algebra -/

/-- Induction on `U(osp)`: it is generated by the generators. -/
@[elab_as_elim]
theorem UO_induction {odd : Bool} {P : UO K odd N M → Prop}
    (h0 : ∀ c : K, P (algebraMap K (UO K odd N M) c)) (h1 : ∀ g : Gen N M, P (gen K odd g))
    (hmul : ∀ x y, P x → P y → P (x * y)) (hadd : ∀ x y, P x → P y → P (x + y))
    (x : UO K odd N M) : P x := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective K (RelO K odd N M) x
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]
    exact h0 c
  | grade1 g => exact h1 g
  | mul a b ha hb =>
    rw [map_mul]
    exact hmul _ _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact hadd _ _ ha hb

end OddSingularVector
