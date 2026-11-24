/-
`sl(m|n)` inside `U(gl(m|n))` (`Defs/SL.lean`): the contraction `U → Usl` that replaces the identity
matrix by a scalar. No PBW theorem is used.

* `hsl_eq_sl`: `hsl i j = E_{i,j} E_{j,i} - (-1)^{|E_{i,j}||E_{j,i}|} E_{j,i} E_{i,j}`, so
  `hsl i j ∈ Usl` (`hsl_mem_UslAux`; for `i = j` it is `0`).
* `idSl`: the identity matrix `I = ∑_k E_{k,k}`; it is central (`idSl_comm`). `TSl lam = I - ∑_k λ_k`.
* `cSl i = s_i / (m - n)` with `s_i = (-1)^{|i|}` (`sgIdx`); `∑_j s_j = m - n` (`sum_sgIdx_sl`), and
  `E_{i,i} - cSl i • I = (m - n)⁻¹ • ∑_j s_j • hsl i j` (`diag_sub_idSl`).
* `contrSl lam : U →ₐ U`: `E_{i,j} ↦ E_{i,j}` for `i ≠ j` and `E_{i,i} ↦ E_{i,i} - cSl i • TSl lam`. It
  respects the relations (`genSl_rel`): the generators move by central elements that vanish on odd
  generators, and the extra term `δ_{j,k} δ_{l,i} (cSl i - sgn · cSl j)` is zero.
* For `m ≠ n`: `contrSl lam` takes values in `Usl` (`contrSl_mem`), is the identity on `Usl`
  (`contrSl_of_mem`), and `x - contrSl lam x ∈ U · TSl lam` (`sub_contrSl`).
-/
import OddSingularVector.Defs.SL
import OddSingularVector.GlOffHyperplane

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] {m n : ℕ}

/-! ### Signs -/

theorem sgIdx_mul_par_sl (i j : Idx m n) : sgIdx K j * par K i j = sgIdx K i := by
  unfold sgIdx par
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m <;> simp [hi, hj]

theorem par_eq_sgn_sl (i j : Idx m n) : par K i j = sgn K i j j i := by
  unfold par sgn
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m <;> simp [hi, hj]

theorem sum_sgIdx_sl : ∑ j : Idx m n, sgIdx K j = (m : K) - n := by
  rw [Fin.sum_univ_add]
  have h1 : ∀ i : Fin m, sgIdx K (Fin.castAdd n i : Idx m n) = 1 := fun i => by
    simp [sgIdx, i.isLt]
  have h2 : ∀ i : Fin n, sgIdx K (Fin.natAdd m i : Idx m n) = -1 := fun i => by
    simp [sgIdx]
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    mul_neg]
  ring

/-! ### The elements `hsl i j` lie in `Usl` -/

theorem hsl_eq_sl (i j : Idx m n) :
    hsl K i j = E K i j * E K j i - sgn K i j j i • (E K j i * E K i j) := by
  have h := E_mul_E (K := K) i j j i
  rw [ite_eq_left rfl, ite_eq_left rfl] at h
  rw [hsl, par_eq_sgn_sl, h]
  abel

theorem hsl_self_sl (i : Idx m n) : hsl K i i = 0 := by
  simp [hsl, par]

theorem E_mem_Usl_sl {i j : Idx m n} (hij : i ≠ j) : E K i j ∈ Usl K m n :=
  Algebra.subset_adjoin ⟨i, j, hij, rfl⟩

theorem hsl_mem_UslAux (i j : Idx m n) : hsl K i j ∈ Usl K m n := by
  by_cases hij : i = j
  · subst hij
    rw [hsl_self_sl]
    exact zero_mem _
  · rw [hsl_eq_sl]
    exact sub_mem (mul_mem (E_mem_Usl_sl hij) (E_mem_Usl_sl (Ne.symm hij)))
      (Subalgebra.smul_mem _ (mul_mem (E_mem_Usl_sl (Ne.symm hij)) (E_mem_Usl_sl hij)) _)

/-! ### The identity matrix is central -/

variable (K m n) in
/-- The identity matrix `I = ∑_k E_{k,k}`. -/
def idSl : U K m n := ∑ k : Idx m n, E K k k

theorem idSl_comm_E (k l : Idx m n) : idSl K m n * E K k l = E K k l * idSl K m n := by
  have hs : ∀ i : Idx m n, sgn K i i k l = 1 := fun i => by
    unfold sgn
    simp
  have h : ∀ i : Idx m n, E K i i * E K k l
      = E K k l * E K i i + (if i = k then E K i l else 0) - (if l = i then E K k i else 0) := by
    intro i
    rw [E_mul_E, hs, one_smul, one_smul]
  unfold idSl
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq]
  simp

/-- `I` is central. -/
theorem idSl_comm (x : U K m n) : idSl K m n * x = x * idSl K m n := by
  induction x using U_induction with
  | h0 c => rw [Algebra.commutes]
  | h1 i j => exact idSl_comm_E i j
  | hmul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  | hadd x y hx hy => rw [mul_add, add_mul, hx, hy]

/-- `T = I - (∑_k λ_k) · 1`; it acts by zero on `M(λ)`. -/
def TSl (lam : Idx m n → K) : U K m n := idSl K m n - algebraMap K (U K m n) (∑ k, lam k)

theorem TSl_comm (lam : Idx m n → K) (x : U K m n) : TSl lam * x = x * TSl lam := by
  unfold TSl
  rw [sub_mul, mul_sub, idSl_comm, Algebra.commutes]

/-! ### The diagonal matrices modulo `I` -/

variable (K m n) in
/-- `s_i / (m - n)`. -/
def cSl (i : Idx m n) : K := sgIdx K i / ((m : K) - n)

/-- `∑_j s_j (μ_i - (-1)^{|i|+|j|} μ_j) = (m - n) μ_i - s_i ∑_j μ_j`, divided by `m - n`. -/
theorem sum_sgIdx_hsl_sl (hD : (m : K) ≠ n) (mu : Idx m n → K) (i : Idx m n) :
    ((m : K) - n)⁻¹ * ∑ j : Idx m n, sgIdx K j * (mu i - par K i j * mu j)
      = mu i - cSl K m n i * ∑ j, mu j := by
  have hD' : (m : K) - n ≠ 0 := sub_ne_zero.mpr hD
  have e : ∀ j : Idx m n, sgIdx K j * (mu i - par K i j * mu j)
      = sgIdx K j * mu i - sgIdx K i * mu j := fun j => by
    rw [mul_sub, ← mul_assoc, sgIdx_mul_par_sl]
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_sgIdx_sl, cSl]
  field_simp

/-- `E_{i,i} - cSl i • I = (m - n)⁻¹ • ∑_j s_j • hsl i j`. -/
theorem diag_sub_idSl (hD : (m : K) ≠ n) (i : Idx m n) :
    E K i i - cSl K m n i • idSl K m n
      = ((m : K) - n)⁻¹ • ∑ j : Idx m n, sgIdx K j • hsl K i j := by
  have hD' : (m : K) - n ≠ 0 := sub_ne_zero.mpr hD
  have e : ∀ j : Idx m n, sgIdx K j • hsl K i j = sgIdx K j • E K i i - sgIdx K i • E K j j :=
    fun j => by rw [hsl, smul_sub, smul_smul, sgIdx_mul_par_sl]
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, ← Finset.sum_smul,
    ← Finset.smul_sum, sum_sgIdx_sl, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hD', one_smul,
    cSl, idSl, div_eq_inv_mul]

/-! ### The contraction -/

variable (K) in
/-- The coefficient of `T` in the image of `E_{i,j}`: `cSl i` on the diagonal, `0` off it. -/
def coefSl (i j : Idx m n) : K := if i = j then cSl K m n i else 0

/-- The image of the generator `E_{i,j}`. -/
def genSl (lam : Idx m n → K) (i j : Idx m n) : U K m n := E K i j - coefSl K i j • TSl lam

theorem coef_one_sub_sgn_sl (i j k l : Idx m n) : (1 - sgn K i j k l) * coefSl K i j = 0 := by
  unfold coefSl sgn
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

theorem coef_one_sub_sgn_sl' (i j k l : Idx m n) : (1 - sgn K i j k l) * coefSl K k l = 0 := by
  unfold coefSl sgn
  by_cases hkl : k = l
  · subst hkl
    simp
  · simp [hkl]

theorem coef_rel_sl (i j k l : Idx m n) :
    (if j = k then coefSl K i l else 0) = sgn K i j k l * (if l = i then coefSl K k j else 0) := by
  by_cases hjk : j = k
  · subst hjk
    by_cases hli : l = i
    · subst hli
      simp only [ite_true, coefSl]
      rw [← par_eq_sgn_sl, cSl, cSl, ← sgIdx_mul_par_sl l j]
      field_simp
    · have : ¬ l = i := hli
      simp [this, coefSl, Ne.symm hli]
  · have : ¬ k = j := fun h => hjk h.symm
    simp [hjk, coefSl, this]

theorem expand_sl (A B T : U K m n) (a b s : K) (hA : T * A = A * T) (hB : T * B = B * T) :
    (A - a • T) * (B - b • T) - s • ((B - b • T) * (A - a • T))
      = (A * B - s • (B * A)) - ((1 - s) * b) • (A * T) - ((1 - s) * a) • (B * T)
        + ((1 - s) * (a * b)) • (T * T) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, hA, hB]
  module

theorem genSl_rel (lam : Idx m n → K) (i j k l : Idx m n) :
    genSl lam i j * genSl lam k l - sgn K i j k l • (genSl lam k l * genSl lam i j)
      = (if j = k then genSl lam i l else 0)
        - sgn K i j k l • (if l = i then genSl lam k j else 0) := by
  unfold genSl
  rw [expand_sl _ _ _ _ _ _ (TSl_comm lam _) (TSl_comm lam _), coef_one_sub_sgn_sl i j k l,
    coef_one_sub_sgn_sl' i j k l, ← mul_assoc, coef_one_sub_sgn_sl i j k l, zero_mul, zero_smul,
    zero_smul, zero_smul, sub_zero, sub_zero, add_zero, E_mul_E]
  have e1 : (if j = k then E K i l - coefSl K i l • TSl lam else 0)
      = (if j = k then E K i l else 0) - (if j = k then coefSl K i l else 0) • TSl lam := by
    split_ifs <;> simp
  have e2 : (if l = i then E K k j - coefSl K k j • TSl lam else 0)
      = (if l = i then E K k j else 0) - (if l = i then coefSl K k j else 0) • TSl lam := by
    split_ifs <;> simp
  rw [e1, e2, coef_rel_sl i j k l, smul_sub, mul_smul]
  abel

theorem genSl_lift_rel (lam : Idx m n → K) :
    ∀ ⦃x y : FreeAlgebra K (Idx m n × Idx m n)⦄, Rel K m n x y →
      FreeAlgebra.lift K (fun ij : Idx m n × Idx m n => genSl lam ij.1 ij.2) x
        = FreeAlgebra.lift K (fun ij : Idx m n × Idx m n => genSl lam ij.1 ij.2) y := by
  intro x y hxy
  cases hxy with
  | bracket i j k l =>
    simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift K (fun ij : Idx m n × Idx m n => genSl lam ij.1 ij.2)), map_zero]
    exact genSl_rel lam i j k l

/-- The contraction `U → U`: `E_{i,j} ↦ E_{i,j} - δ_{i,j} cSl i • (I - ∑_k λ_k)`. -/
noncomputable def contrSl (lam : Idx m n → K) : U K m n →ₐ[K] U K m n :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (fun ij : Idx m n × Idx m n => genSl lam ij.1 ij.2), genSl_lift_rel lam⟩

theorem contrSl_E (lam : Idx m n → K) (i j : Idx m n) : contrSl lam (E K i j) = genSl lam i j :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K
    (FreeAlgebra.lift K (fun ij : Idx m n × Idx m n => genSl lam ij.1 ij.2)) (genSl_lift_rel lam)
    (FreeAlgebra.ι K (i, j))).trans (FreeAlgebra.lift_ι_apply _ _)

theorem contrSl_E_of_ne (lam : Idx m n → K) {i j : Idx m n} (hij : i ≠ j) :
    contrSl lam (E K i j) = E K i j := by
  rw [contrSl_E, genSl, coefSl, ite_eq_right hij, zero_smul, sub_zero]

theorem genSl_diag (lam : Idx m n → K) (i : Idx m n) :
    genSl lam i i = (E K i i - cSl K m n i • idSl K m n)
      + algebraMap K (U K m n) (cSl K m n i * ∑ k, lam k) := by
  rw [genSl, coefSl, ite_eq_left rfl, TSl, smul_sub, map_mul, ← Algebra.smul_def]
  abel

theorem genSl_mem (hD : (m : K) ≠ n) (lam : Idx m n → K) (i j : Idx m n) :
    genSl lam i j ∈ Usl K m n := by
  by_cases hij : i = j
  · subst hij
    rw [genSl_diag, diag_sub_idSl hD]
    exact add_mem (Subalgebra.smul_mem _
      (sum_mem fun j _ => Subalgebra.smul_mem _ (hsl_mem_UslAux i j) _) _)
      (Subalgebra.algebraMap_mem _ _)
  · rw [genSl, coefSl, ite_eq_right hij, zero_smul, sub_zero]
    exact E_mem_Usl_sl hij

/-- The contraction takes values in `Usl`. -/
theorem contrSl_mem (hD : (m : K) ≠ n) (lam : Idx m n → K) (x : U K m n) :
    contrSl lam x ∈ Usl K m n := by
  induction x using U_induction with
  | h0 c =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | h1 i j =>
    rw [contrSl_E]
    exact genSl_mem hD lam i j
  | hmul x y hx hy =>
    rw [map_mul]
    exact mul_mem hx hy
  | hadd x y hx hy =>
    rw [map_add]
    exact add_mem hx hy

/-- The contraction is the identity on `Usl`. -/
theorem contrSl_of_mem (lam : Idx m n → K) {x : U K m n} (hx : x ∈ Usl K m n) :
    contrSl lam x = x := by
  have h : Usl K m n ≤ AlgHom.equalizer (contrSl lam) (AlgHom.id K (U K m n)) := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, j, hij, rfl⟩
    rw [SetLike.mem_coe, AlgHom.mem_equalizer, AlgHom.id_apply, contrSl_E_of_ne lam hij]
  exact h hx

/-- `x - contrSl lam x` is a left multiple of `T`. -/
theorem sub_contrSl (lam : Idx m n → K) (x : U K m n) :
    ∃ a : U K m n, x - contrSl lam x = a * TSl lam := by
  induction x using U_induction with
  | h0 c => exact ⟨0, by rw [AlgHom.commutes, sub_self, zero_mul]⟩
  | h1 i j =>
    refine ⟨algebraMap K _ (coefSl K i j), ?_⟩
    rw [contrSl_E, genSl, sub_sub_cancel, Algebra.smul_def]
  | hmul x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a * y + contrSl lam x * b, ?_⟩
    have e : x * y - contrSl lam (x * y)
        = (x - contrSl lam x) * y + contrSl lam x * (y - contrSl lam y) := by
      rw [map_mul]
      noncomm_ring
    rw [e, ha, hb, add_mul, mul_assoc, TSl_comm]
    simp only [mul_assoc]
  | hadd x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rw [map_add, add_mul, ← ha, ← hb]
    abel

end OddSingularVector
