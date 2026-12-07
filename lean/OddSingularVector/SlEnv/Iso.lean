/-
For `m ≠ n`, `phiSlEnv : UslEnv → U(gl(m|n))` (`SlEnv/Basic.lean`) is injective with image `Usl`, so
`UslEnv ≅ Usl` (`usl_env_iso_aux`). No PBW theorem is used: the left inverse is built by hand.

* `projSlEnv hD : gl(m|n) → sl(m|n)`, `π A = A - (str A / (m - n)) · 1` (`str 1 = m - n ≠ 0`); it is the
  identity on `sl(m|n)` (`projSlEnv_of_mem`), and `π E_{i,j} = E_{i,j} - coefSl i j · 1`
  (`projSlEnv_single_coe`, with `coefSl i j = δ_{i,j} s_i / (m - n)` of `Sl/Basic.lean`), homogeneous of the
  parity of `E_{i,j}` (`isHomog_proj_SlEnv`).
* `psiSlEnv hD : U(gl(m|n)) → UslEnv`, `E_{i,j} ↦ ιSl (π E_{i,j})`. It respects the relations of
  `U(gl(m|n))` (`genEnvSl_rel`): by `RelSl`, `ιSl x ιSl y - (-1)^{ab} ιSl y ιSl x = ιSl [x, y]` for
  `x = π E_{i,j}`, `y = π E_{k,l}`, and `[π E_{i,j}, π E_{k,l}] = [E_{i,j}, E_{k,l}]
  = δ_{j,k} π E_{i,l} - (-1)^{ab} δ_{l,i} π E_{k,j}` (`proj_bracket_SlEnv`; the scalar parts cancel by
  `coef_one_sub_sgn_sl`, `coef_rel_sl`).
* `psi_phi_SlEnv`: `ψ ∘ φ = id`, since `ψ (matU x) = ιSl (π x) = ιSl x` for `x ∈ sl(m|n)`.
* `range_phi_SlEnv`: the image of `φ` is `Usl`: `matU x ∈ Usl` for `x ∈ sl(m|n)` (`matU_mem_Usl_SlEnv`,
  by the contraction `contrSl 0` of `Sl/Basic.lean`, which fixes `matU x` when `str x = 0`), and
  `E_{i,j} = φ (ιSl E_{i,j})` for `i ≠ j`.
-/
import OddSingularVector.SlEnv.Basic

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {m n : ℕ}

/-! ### The projection `gl(m|n) → sl(m|n)` -/

theorem str_proj_SlEnv (hD : (m : K) ≠ n) (A : Matrix (Idx m n) (Idx m n) K) :
    supertrace K m n (A - (supertrace K m n A / ((m : K) - n)) • (1 : Matrix (Idx m n) (Idx m n) K))
      = 0 := by
  have hD' : (m : K) - n ≠ 0 := sub_ne_zero.mpr hD
  rw [supertrace_sub_SlEnv, supertrace_smul_SlEnv, supertrace_one_SlEnv, div_mul_cancel₀ _ hD',
    sub_self]

/-- `π A = A - (str A / (m - n)) · 1`. -/
noncomputable def projSlEnv (hD : (m : K) ≠ n) :
    Matrix (Idx m n) (Idx m n) K →ₗ[K] slMat K m n where
  toFun A := ⟨A - (supertrace K m n A / ((m : K) - n)) • (1 : Matrix (Idx m n) (Idx m n) K),
    str_proj_SlEnv hD A⟩
  map_add' A B := by
    apply Subtype.ext
    simp only [Submodule.coe_add, supertrace_add_SlEnv, add_div, add_smul]
    abel
  map_smul' c A := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, supertrace_smul_SlEnv, RingHom.id_apply, smul_sub, smul_smul,
      mul_div_assoc]

theorem projSlEnv_coe (hD : (m : K) ≠ n) (A : Matrix (Idx m n) (Idx m n) K) :
    ((projSlEnv hD A : slMat K m n) : Matrix (Idx m n) (Idx m n) K)
      = A - (supertrace K m n A / ((m : K) - n)) • (1 : Matrix (Idx m n) (Idx m n) K) := rfl

theorem projSlEnv_of_mem (hD : (m : K) ≠ n) (x : slMat K m n) :
    projSlEnv hD (x : Matrix (Idx m n) (Idx m n) K) = x := by
  apply Subtype.ext
  rw [projSlEnv_coe, show supertrace K m n (x : Matrix (Idx m n) (Idx m n) K) = 0 from x.2,
    zero_div, zero_smul, sub_zero]

theorem projSlEnv_single_coe (hD : (m : K) ≠ n) (i j : Idx m n) :
    ((projSlEnv hD (Matrix.single i j 1) : slMat K m n) : Matrix (Idx m n) (Idx m n) K)
      = Matrix.single i j 1 - coefSl K i j • (1 : Matrix (Idx m n) (Idx m n) K) := by
  rw [projSlEnv_coe, supertrace_single_SlEnv]
  congr 2
  unfold coefSl cSl
  split_ifs <;> simp

/-- The parity of `E_{i,j}`: `true` when exactly one of `i`, `j` is `< m`. -/
def bparSlEnv (i j : Idx m n) : Bool := decide (¬((i : ℕ) < m ↔ (j : ℕ) < m))

theorem sgnPar_bpar_SlEnv (i j k l : Idx m n) :
    sgnPar K (bparSlEnv i j) (bparSlEnv k l) = sgn K i j k l := by
  unfold sgnPar sgn
  by_cases h : ¬((i : ℕ) < m ↔ (j : ℕ) < m) ∧ ¬((k : ℕ) < m ↔ (l : ℕ) < m)
  · rw [if_pos h, if_pos]
    simp only [bparSlEnv, Bool.and_eq_true, decide_eq_true_eq]
    exact h
  · rw [if_neg h, if_neg]
    simp only [bparSlEnv, Bool.and_eq_true, decide_eq_true_eq]
    exact h

theorem isHomog_proj_SlEnv (hD : (m : K) ≠ n) (i j : Idx m n) :
    IsHomog K m n (bparSlEnv i j)
      ((projSlEnv hD (Matrix.single i j 1) : slMat K m n) : Matrix (Idx m n) (Idx m n) K) := by
  intro a b hab
  rw [projSlEnv_single_coe] at hab
  rw [bparSlEnv, decide_eq_true_eq]
  by_cases hij : i = j
  · subst hij
    have hab' : a = b := by
      by_contra h
      apply hab
      have h0 : Matrix.single i i (1 : K) a b = 0 :=
        Matrix.single_apply_of_ne _ _ _ _ _ (fun h' => h (h'.1.symm.trans h'.2))
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, sub_zero, h0]
    subst hab'
    exact ⟨fun h => absurd Iff.rfl h, fun h => absurd Iff.rfl h⟩
  · have hab' : a = i ∧ b = j := by
      by_contra h
      apply hab
      have h0 : Matrix.single i j (1 : K) a b = 0 :=
        Matrix.single_apply_of_ne _ _ _ _ _ (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)
      rw [Matrix.sub_apply, coefSl, if_neg hij, zero_smul, Matrix.zero_apply, sub_zero, h0]
    obtain ⟨rfl, rfl⟩ := hab'
    exact Iff.rfl

/-! ### The bracket of `π E_{i,j}` and `π E_{k,l}` -/

theorem expand_mat_SlEnv (A B : Matrix (Idx m n) (Idx m n) K) (a b s : K) :
    (A - a • (1 : Matrix (Idx m n) (Idx m n) K)) * (B - b • 1)
        - s • ((B - b • 1) * (A - a • 1))
      = (A * B - s • (B * A)) - ((1 - s) * b) • A - ((1 - s) * a) • B
        + ((1 - s) * (a * b)) • (1 : Matrix (Idx m n) (Idx m n) K) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub, smul_smul]
  module

theorem single_mul_single_SlEnv (i j k l : Idx m n) :
    Matrix.single i j (1 : K) * Matrix.single k l 1
      = if j = k then Matrix.single i l 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl, Matrix.single_mul_single_same, mul_one]
  · rw [if_neg hjk, Matrix.single_mul_single_of_ne (h := hjk)]

theorem proj_bracket_SlEnv (hD : (m : K) ≠ n) (i j k l : Idx m n) :
    (((if j = k then projSlEnv hD (Matrix.single i l 1) else 0)
        - sgn K i j k l • (if l = i then projSlEnv hD (Matrix.single k j 1) else 0) : slMat K m n)
        : Matrix (Idx m n) (Idx m n) K)
      = ((projSlEnv hD (Matrix.single i j 1) : slMat K m n) : Matrix (Idx m n) (Idx m n) K)
          * ((projSlEnv hD (Matrix.single k l 1) : slMat K m n) : Matrix (Idx m n) (Idx m n) K)
        - sgnPar K (bparSlEnv i j) (bparSlEnv k l)
          • (((projSlEnv hD (Matrix.single k l 1) : slMat K m n) : Matrix (Idx m n) (Idx m n) K)
            * ((projSlEnv hD (Matrix.single i j 1) : slMat K m n)
              : Matrix (Idx m n) (Idx m n) K)) := by
  rw [sgnPar_bpar_SlEnv, projSlEnv_single_coe hD i j, projSlEnv_single_coe hD k l,
    expand_mat_SlEnv, coef_one_sub_sgn_sl i j k l, coef_one_sub_sgn_sl' i j k l, ← mul_assoc,
    coef_one_sub_sgn_sl i j k l, zero_mul, zero_smul, zero_smul, zero_smul, sub_zero, sub_zero,
    add_zero, single_mul_single_SlEnv, single_mul_single_SlEnv, Submodule.coe_sub,
    Submodule.coe_smul]
  have e1 : ((if j = k then projSlEnv hD (Matrix.single i l 1) else 0 : slMat K m n)
      : Matrix (Idx m n) (Idx m n) K)
      = (if j = k then Matrix.single i l 1 else 0)
        - (if j = k then coefSl K i l else 0) • (1 : Matrix (Idx m n) (Idx m n) K) := by
    split_ifs
    · exact projSlEnv_single_coe hD i l
    · simp
  have e2 : ((if l = i then projSlEnv hD (Matrix.single k j 1) else 0 : slMat K m n)
      : Matrix (Idx m n) (Idx m n) K)
      = (if l = i then Matrix.single k j 1 else 0)
        - (if l = i then coefSl K k j else 0) • (1 : Matrix (Idx m n) (Idx m n) K) := by
    split_ifs
    · exact projSlEnv_single_coe hD k j
    · simp
  rw [e1, e2, coef_rel_sl i j k l, smul_sub, mul_smul]
  abel

/-! ### The algebra map `U → UslEnv` -/

variable (K m n) in
/-- The quotient map `T(sl(m|n)) → UslEnv`. -/
noncomputable def mkSlEnv : TensorAlgebra K (slMat K m n) →ₐ[K] UslEnv K m n :=
  RingQuot.mkAlgHom K (RelSl K m n)

variable (K m n) in
/-- `ιSl` as a linear map. -/
noncomputable def ιSlL_SlEnv : slMat K m n →ₗ[K] UslEnv K m n :=
  (mkSlEnv K m n).toLinearMap ∘ₗ TensorAlgebra.ι K

theorem ιSlL_SlEnv_apply (x : slMat K m n) : ιSlL_SlEnv K m n x = ιSl K m n x := rfl

/-- The image `ιSl (π E_{i,j})` of the generator `E_{i,j}`. -/
noncomputable def genEnvSl (hD : (m : K) ≠ n) (i j : Idx m n) : UslEnv K m n :=
  ιSl K m n (projSlEnv hD (Matrix.single i j 1))

theorem genEnvSl_rel (hD : (m : K) ≠ n) (i j k l : Idx m n) :
    genEnvSl hD i j * genEnvSl hD k l - sgn K i j k l • (genEnvSl hD k l * genEnvSl hD i j)
      = (if j = k then genEnvSl hD i l else 0)
        - sgn K i j k l • (if l = i then genEnvSl hD k j else 0) := by
  have hrel := RingQuot.mkAlgHom_rel K (RelSl.bracket _ _ _ _ _
    (isHomog_proj_SlEnv hD i j) (isHomog_proj_SlEnv hD k l) (proj_bracket_SlEnv hD i j k l))
  rw [sgnPar_bpar_SlEnv] at hrel
  simp only [map_sub, map_mul, map_smul] at hrel
  have h' : genEnvSl hD i j * genEnvSl hD k l - sgn K i j k l • (genEnvSl hD k l * genEnvSl hD i j)
      = ιSlL_SlEnv K m n (if j = k then projSlEnv hD (Matrix.single i l 1) else 0)
        - sgn K i j k l
          • ιSlL_SlEnv K m n (if l = i then projSlEnv hD (Matrix.single k j 1) else 0) := hrel
  rw [h']
  split_ifs <;> (try simp only [map_zero, smul_zero, sub_zero, zero_sub]) <;>
    simp only [genEnvSl, ιSlL_SlEnv_apply]

theorem genEnvSl_lift_rel (hD : (m : K) ≠ n) :
    ∀ ⦃x y : FreeAlgebra K (Idx m n × Idx m n)⦄, Rel K m n x y →
      FreeAlgebra.lift K (fun ij : Idx m n × Idx m n => genEnvSl hD ij.1 ij.2) x
        = FreeAlgebra.lift K (fun ij : Idx m n × Idx m n => genEnvSl hD ij.1 ij.2) y := by
  intro x y hxy
  cases hxy with
  | bracket i j k l =>
    simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift K (fun ij : Idx m n × Idx m n => genEnvSl hD ij.1 ij.2)),
      map_zero]
    exact genEnvSl_rel hD i j k l

/-- `U(gl(m|n)) → UslEnv`, `E_{i,j} ↦ ιSl (π E_{i,j})`. -/
noncomputable def psiSlEnv (hD : (m : K) ≠ n) : U K m n →ₐ[K] UslEnv K m n :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (fun ij : Idx m n × Idx m n => genEnvSl hD ij.1 ij.2), genEnvSl_lift_rel hD⟩

theorem psiSlEnv_E (hD : (m : K) ≠ n) (i j : Idx m n) :
    psiSlEnv hD (E K i j) = genEnvSl hD i j :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K
    (FreeAlgebra.lift K (fun ij : Idx m n × Idx m n => genEnvSl hD ij.1 ij.2))
    (genEnvSl_lift_rel hD) (FreeAlgebra.ι K (i, j))).trans (FreeAlgebra.lift_ι_apply _ _)

theorem psiSlEnv_matU_proj (hD : (m : K) ≠ n) (A : Matrix (Idx m n) (Idx m n) K) :
    psiSlEnv hD (matU K m n A) = ιSl K m n (projSlEnv hD A) := by
  have hA : A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : K) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  calc psiSlEnv hD (matU K m n A)
      = ∑ i, ∑ j, A i j • ιSlL_SlEnv K m n (projSlEnv hD (Matrix.single i j 1)) := by
        simp only [matU, map_sum, map_smul, psiSlEnv_E, genEnvSl, ιSlL_SlEnv_apply]
    _ = ιSlL_SlEnv K m n (projSlEnv hD A) := by
        conv_rhs => rw [hA]
        simp only [map_sum, map_smul]
    _ = ιSl K m n (projSlEnv hD A) := rfl

theorem psiSlEnv_matU (hD : (m : K) ≠ n) (x : slMat K m n) :
    psiSlEnv hD (matU K m n (x : Matrix (Idx m n) (Idx m n) K)) = ιSl K m n x := by
  rw [psiSlEnv_matU_proj, projSlEnv_of_mem]

/-- **`ψ ∘ φ = id`.** -/
theorem psi_phi_SlEnv (hD : (m : K) ≠ n) :
    (psiSlEnv hD).comp (phiSlEnv K m n) = AlgHom.id K (UslEnv K m n) := by
  apply RingQuot.ringQuot_ext'
  apply TensorAlgebra.hom_ext
  apply LinearMap.ext
  intro x
  show psiSlEnv hD (phiSlEnv K m n (ιSl K m n x)) = ιSl K m n x
  rw [phiSlEnv_ι, psiSlEnv_matU]

theorem phi_injective_SlEnv (hD : (m : K) ≠ n) : Function.Injective (phiSlEnv K m n) :=
  Function.LeftInverse.injective (g := psiSlEnv hD) fun u =>
    DFunLike.congr_fun (psi_phi_SlEnv hD) u

/-! ### The image of `φ` is `Usl` -/

theorem contrSl_matU_SlEnv (A : Matrix (Idx m n) (Idx m n) K) :
    contrSl (0 : Idx m n → K) (matU K m n A)
      = matU K m n A - (∑ i, ∑ j, A i j * coefSl K i j) • TSl (0 : Idx m n → K) := by
  simp only [matU, map_sum, map_smul, contrSl_E, genSl, smul_sub, Finset.sum_sub_distrib, smul_smul,
    Finset.sum_smul]

theorem sum_coef_SlEnv (A : Matrix (Idx m n) (Idx m n) K) :
    ∑ i, ∑ j, A i j * coefSl K i j = supertrace K m n A / ((m : K) - n) := by
  simp only [coefSl, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, cSl]
  rw [supertrace_eq_SlEnv, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem matU_mem_Usl_SlEnv (hD : (m : K) ≠ n) (x : slMat K m n) :
    matU K m n (x : Matrix (Idx m n) (Idx m n) K) ∈ Usl K m n := by
  have h := contrSl_mem hD (0 : Idx m n → K) (matU K m n (x : Matrix (Idx m n) (Idx m n) K))
  rwa [contrSl_matU_SlEnv, sum_coef_SlEnv,
    show supertrace K m n (x : Matrix (Idx m n) (Idx m n) K) = 0 from x.2, zero_div, zero_smul,
    sub_zero] at h

theorem phi_mem_Usl_SlEnv (hD : (m : K) ≠ n) (u : UslEnv K m n) :
    phiSlEnv K m n u ∈ Usl K m n := by
  obtain ⟨t, rfl⟩ : ∃ t, mkSlEnv K m n t = u := RingQuot.mkAlgHom_surjective K (RelSl K m n) u
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | ι x =>
    show phiSlEnv K m n (ιSl K m n x) ∈ Usl K m n
    rw [phiSlEnv_ι]
    exact matU_mem_Usl_SlEnv hD x
  | mul a b ha hb =>
    rw [map_mul, map_mul]
    exact mul_mem ha hb
  | add a b ha hb =>
    rw [map_add, map_add]
    exact add_mem ha hb

theorem single_mem_slMat_SlEnv {i j : Idx m n} (hij : i ≠ j) :
    Matrix.single i j (1 : K) ∈ slMat K m n := by
  show supertrace K m n (Matrix.single i j (1 : K)) = 0
  rw [supertrace_single_SlEnv, if_neg hij]

theorem range_phi_SlEnv (hD : (m : K) ≠ n) : (phiSlEnv K m n).range = Usl K m n := by
  apply le_antisymm
  · intro y hy
    obtain ⟨u, rfl⟩ := (AlgHom.mem_range _).mp hy
    exact phi_mem_Usl_SlEnv hD u
  · apply Algebra.adjoin_le
    rintro _ ⟨i, j, hij, rfl⟩
    refine (AlgHom.mem_range _).mpr ⟨ιSl K m n ⟨Matrix.single i j 1, single_mem_slMat_SlEnv hij⟩, ?_⟩
    rw [phiSlEnv_ι]
    exact (matU_single_SlEnv i j (1 : K)).trans (one_smul K _)

/-- **For `m ≠ n`, `UslEnv ≅ Usl`, by `ιSl x ↦ matU x`.** -/
theorem usl_env_iso_aux (hD : (m : K) ≠ n) :
    ∃ e : UslEnv K m n ≃ₐ[K] Usl K m n,
      ∀ x : slMat K m n,
        ((e (ιSl K m n x) : Usl K m n) : U K m n)
          = matU K m n (x : Matrix (Idx m n) (Idx m n) K) :=
  ⟨(AlgEquiv.ofInjective (phiSlEnv K m n) (phi_injective_SlEnv hD)).trans
      (Subalgebra.equivOfEq _ _ (range_phi_SlEnv hD)),
    fun x => phiSlEnv_ι x⟩

end OddSingularVector
