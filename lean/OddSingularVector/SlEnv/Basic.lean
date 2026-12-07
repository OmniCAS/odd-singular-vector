/-
The enveloping algebra `UslEnv` of `sl(m|n)` (`Defs/SLEnv.lean`) and the algebra map
`phiSlEnv : UslEnv → U(gl(m|n))`, `ιSl x ↦ matU x = ∑ x_{i,j} E_{i,j}`.

* `supertrace_bracket_SlEnv`, `slMat_bracket_mem_SlEnv`: for `A`, `B` homogeneous of parities `a`, `b`,
  `str (A B) = (-1)^{ab} str (B A)`: the term `(i, j)` of `str (A B)` is `s_i A_{i,j} B_{j,i}`, and when it
  is not zero, `E_{i,j}` has parity `a` and `b`, so `s_i = (-1)^{ab} s_j` (`bracket_term_SlEnv`).
* `matU` is linear (`matUL_SlEnv`) and `matU A * matU B = ∑ A_{i,j} B_{k,l} E_{i,j} E_{k,l}`
  (`matU_mul_SlEnv`).
* `matU_bracket_SlEnv`: for `A`, `B` homogeneous of parities `a`, `b`,
  `matU A matU B - (-1)^{ab} matU B matU A = matU (A B - (-1)^{ab} B A)`. On the terms with
  `A_{i,j} B_{k,l} ≠ 0` the sign of the relation of `U(gl(m|n))` is `(-1)^{ab}` (`sgn_eq_sgnPar_SlEnv`),
  and `∑ A_{i,j} B_{k,l} (δ_{j,k} E_{i,l} - (-1)^{ab} δ_{l,i} E_{k,j}) = matU (A B) - (-1)^{ab} matU (B A)`.
* `phiSlEnv`: `TensorAlgebra.lift` of `x ↦ matU x`, through `RingQuot.liftAlgHom`; `phiSlEnv_ι`.
-/
import OddSingularVector.Defs.SLEnv
import OddSingularVector.Sl.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Fintype.BigOperators

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {m n : ℕ}

/-! ### The supertrace -/

theorem supertrace_eq_SlEnv (A : Matrix (Idx m n) (Idx m n) K) :
    supertrace K m n A = ∑ i, sgIdx K i * A i i := rfl

theorem supertrace_add_SlEnv (A B : Matrix (Idx m n) (Idx m n) K) :
    supertrace K m n (A + B) = supertrace K m n A + supertrace K m n B := by
  simp only [supertrace_eq_SlEnv, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem supertrace_sub_SlEnv (A B : Matrix (Idx m n) (Idx m n) K) :
    supertrace K m n (A - B) = supertrace K m n A - supertrace K m n B := by
  simp only [supertrace_eq_SlEnv, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem supertrace_smul_SlEnv (c : K) (A : Matrix (Idx m n) (Idx m n) K) :
    supertrace K m n (c • A) = c * supertrace K m n A := by
  simp only [supertrace_eq_SlEnv, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem supertrace_one_SlEnv :
    supertrace K m n (1 : Matrix (Idx m n) (Idx m n) K) = (m : K) - n := by
  simp only [supertrace_eq_SlEnv, Matrix.one_apply_eq, mul_one]
  exact sum_sgIdx_sl

theorem supertrace_single_SlEnv (i j : Idx m n) :
    supertrace K m n (Matrix.single i j (1 : K)) = if i = j then sgIdx K i else 0 := by
  rw [supertrace_eq_SlEnv]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have h : ∀ a : Idx m n, sgIdx K a * Matrix.single i i (1 : K) a a
        = if i = a then sgIdx K a else 0 := by
      intro a
      rw [Matrix.single_apply]
      by_cases h : i = a
      · rw [if_pos ⟨h, h⟩, if_pos h, mul_one]
      · rw [if_neg (fun h' => h h'.1), if_neg h, mul_zero]
    rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.single_apply, if_neg (fun h => hij (h.1.trans h.2.symm)), mul_zero]

/-! ### Brackets of homogeneous matrices have supertrace zero -/

theorem bracket_term_SlEnv {a b : Bool} {A B : Matrix (Idx m n) (Idx m n) K}
    (hA : IsHomog K m n a A) (hB : IsHomog K m n b B) (i j : Idx m n) :
    sgIdx K i * (A i j * B j i) = sgnPar K a b * (sgIdx K j * (B j i * A i j)) := by
  by_cases hAij : A i j = 0
  · simp [hAij]
  by_cases hBji : B j i = 0
  · simp [hBji]
  have ha := hA i j hAij
  have hb := hB j i hBji
  by_cases hij : ((i : ℕ) < m ↔ (j : ℕ) < m)
  · have ha' : a = false := by
      cases a
      · rfl
      · exact absurd (ha.mpr rfl) (not_not.mpr hij)
    have hs : sgIdx K i = sgIdx K j := by
      unfold sgIdx
      by_cases hi : (i : ℕ) < m
      · rw [if_pos hi, if_pos (hij.mp hi)]
      · rw [if_neg hi, if_neg (fun h => hi (hij.mpr h))]
    rw [ha', hs, show sgnPar K false b = 1 by simp [sgnPar]]
    ring
  · have ha' : a = true := ha.mp hij
    have hb' : b = true := hb.mp (fun h => hij h.symm)
    have hs : sgIdx K i = -sgIdx K j := by
      unfold sgIdx
      by_cases hi : (i : ℕ) < m
      · have hj : ¬ (j : ℕ) < m := fun hj => hij ⟨fun _ => hj, fun _ => hi⟩
        rw [if_pos hi, if_neg hj, neg_neg]
      · have hj : (j : ℕ) < m := by
          by_contra hj
          exact hij ⟨fun h => absurd h hi, fun h => absurd h hj⟩
        rw [if_neg hi, if_pos hj]
    rw [ha', hb', hs, show sgnPar K true true = -1 by simp [sgnPar]]
    ring

/-- `str (A B - (-1)^{ab} B A) = 0` for `A`, `B` homogeneous of parities `a`, `b`. -/
theorem supertrace_bracket_SlEnv {a b : Bool} {A B : Matrix (Idx m n) (Idx m n) K}
    (hA : IsHomog K m n a A) (hB : IsHomog K m n b B) :
    supertrace K m n (A * B - sgnPar K a b • (B * A)) = 0 := by
  have e1 : supertrace K m n (A * B) = ∑ i, ∑ j, sgIdx K i * (A i j * B j i) := by
    rw [supertrace_eq_SlEnv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
  have e2 : supertrace K m n (B * A) = ∑ i, ∑ j, sgIdx K j * (B j i * A i j) := by
    rw [supertrace_eq_SlEnv, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
  rw [supertrace_sub_SlEnv, supertrace_smul_SlEnv, e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [bracket_term_SlEnv hA hB i j, sub_self]

theorem slMat_bracket_mem_SlEnv {a b : Bool} {A B : Matrix (Idx m n) (Idx m n) K}
    (hA : IsHomog K m n a A) (hB : IsHomog K m n b B) :
    A * B - sgnPar K a b • (B * A) ∈ slMat K m n :=
  supertrace_bracket_SlEnv hA hB

/-! ### The element `matU A` -/

theorem matU_add_SlEnv (A B : Matrix (Idx m n) (Idx m n) K) :
    matU K m n (A + B) = matU K m n A + matU K m n B := by
  simp only [matU, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem matU_smul_SlEnv (c : K) (A : Matrix (Idx m n) (Idx m n) K) :
    matU K m n (c • A) = c • matU K m n A := by
  simp only [matU, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem matU_sub_SlEnv (A B : Matrix (Idx m n) (Idx m n) K) :
    matU K m n (A - B) = matU K m n A - matU K m n B := by
  simp only [matU, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

variable (K m n) in
/-- `A ↦ matU A` as a linear map. -/
noncomputable def matUL_SlEnv : Matrix (Idx m n) (Idx m n) K →ₗ[K] U K m n where
  toFun := matU K m n
  map_add' := matU_add_SlEnv
  map_smul' c A := by
    rw [RingHom.id_apply]
    exact matU_smul_SlEnv c A

theorem matUL_SlEnv_apply (A : Matrix (Idx m n) (Idx m n) K) :
    matUL_SlEnv K m n A = matU K m n A := rfl

theorem matU_single_SlEnv (i j : Idx m n) (c : K) :
    matU K m n (Matrix.single i j c) = c • E K i j := by
  unfold matU
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · have h1 : Matrix.single i j c i j = c := Matrix.single_apply_same _ _ _
      exact congrArg (fun x : K => x • E K i j) h1
    · intro b _ hb
      have h0 : Matrix.single i j c i b = 0 :=
        Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hb h.2.symm)
      exact (congrArg (fun x : K => x • E K i b) h0).trans (zero_smul K _)
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    have h0 : Matrix.single i j c a b = 0 :=
      Matrix.single_apply_of_ne _ _ _ _ _ (fun h => ha h.1.symm)
    exact (congrArg (fun x : K => x • E K a b) h0).trans (zero_smul K _)

theorem matU_eq_pair_SlEnv (A : Matrix (Idx m n) (Idx m n) K) :
    matU K m n A = ∑ x : Idx m n × Idx m n, A x.1 x.2 • E K x.1 x.2 := by
  simp only [matU, Fintype.sum_prod_type]

theorem matU_mul_SlEnv (A B : Matrix (Idx m n) (Idx m n) K) :
    matU K m n A * matU K m n B
      = ∑ x : Idx m n × Idx m n, ∑ y : Idx m n × Idx m n,
          (A x.1 x.2 * B y.1 y.2) • (E K x.1 x.2 * E K y.1 y.2) := by
  rw [matU_eq_pair_SlEnv A, matU_eq_pair_SlEnv B, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_mul_smul_comm]

theorem sum_ite_left_SlEnv (A B : Matrix (Idx m n) (Idx m n) K) :
    ∑ x : Idx m n × Idx m n, ∑ y : Idx m n × Idx m n,
        (A x.1 x.2 * B y.1 y.2) • (if x.2 = y.1 then E K x.1 y.2 else 0)
      = matU K m n (A * B) := by
  simp only [Fintype.sum_prod_type, smul_ite, smul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [matU, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem sum_ite_right_SlEnv (A B : Matrix (Idx m n) (Idx m n) K) :
    ∑ x : Idx m n × Idx m n, ∑ y : Idx m n × Idx m n,
        (A x.1 x.2 * B y.1 y.2) • (if y.2 = x.1 then E K y.1 x.2 else 0)
      = matU K m n (B * A) := by
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type, smul_ite, smul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [matU, Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ring

/-- On the terms with `A_{i,j} B_{k,l} ≠ 0` the sign of the relation is `(-1)^{ab}`. -/
theorem sgn_eq_sgnPar_SlEnv {a b : Bool} {A B : Matrix (Idx m n) (Idx m n) K}
    (hA : IsHomog K m n a A) (hB : IsHomog K m n b B) {i j k l : Idx m n} (hij : A i j ≠ 0)
    (hkl : B k l ≠ 0) : sgn K i j k l = sgnPar K a b := by
  have h : (¬((i : ℕ) < m ↔ (j : ℕ) < m) ∧ ¬((k : ℕ) < m ↔ (l : ℕ) < m)) ↔ (a && b) = true := by
    rw [Bool.and_eq_true, hA i j hij, hB k l hkl]
  unfold sgn sgnPar
  by_cases hc : (a && b) = true
  · rw [if_pos (h.mpr hc), if_pos hc]
  · rw [if_neg (mt h.mp hc), if_neg hc]

/-- **`matU A matU B - (-1)^{ab} matU B matU A = matU (A B - (-1)^{ab} B A)`** for `A`, `B` homogeneous of
parities `a`, `b`. -/
theorem matU_bracket_SlEnv {a b : Bool} {A B : Matrix (Idx m n) (Idx m n) K}
    (hA : IsHomog K m n a A) (hB : IsHomog K m n b B) :
    matU K m n A * matU K m n B - sgnPar K a b • (matU K m n B * matU K m n A)
      = matU K m n (A * B - sgnPar K a b • (B * A)) := by
  have hterm : ∀ x y : Idx m n × Idx m n,
      (A x.1 x.2 * B y.1 y.2) • (E K x.1 x.2 * E K y.1 y.2)
        - sgnPar K a b • ((B y.1 y.2 * A x.1 x.2) • (E K y.1 y.2 * E K x.1 x.2))
      = (A x.1 x.2 * B y.1 y.2) • (if x.2 = y.1 then E K x.1 y.2 else 0)
        - sgnPar K a b • ((A x.1 x.2 * B y.1 y.2) • (if y.2 = x.1 then E K y.1 x.2 else 0)) := by
    rintro ⟨i, j⟩ ⟨k, l⟩
    dsimp only
    by_cases h0 : A i j * B k l = 0
    · rw [h0, mul_comm (B k l), h0]
      simp
    · have hij : A i j ≠ 0 := left_ne_zero_of_mul h0
      have hkl : B k l ≠ 0 := right_ne_zero_of_mul h0
      rw [← sgn_eq_sgnPar_SlEnv hA hB hij hkl, E_mul_E i j k l, mul_comm (B k l)]
      module
  have hmul' : matU K m n B * matU K m n A
      = ∑ x : Idx m n × Idx m n, ∑ y : Idx m n × Idx m n,
          (B y.1 y.2 * A x.1 x.2) • (E K y.1 y.2 * E K x.1 x.2) := by
    rw [matU_mul_SlEnv, Finset.sum_comm]
  rw [matU_sub_SlEnv, matU_smul_SlEnv, ← sum_ite_left_SlEnv A B, ← sum_ite_right_SlEnv A B,
    matU_mul_SlEnv A B, hmul', Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => hterm x y

/-! ### The algebra map `UslEnv → U` -/

theorem phi_lift_rel_SlEnv :
    ∀ ⦃u v : TensorAlgebra K (slMat K m n)⦄, RelSl K m n u v →
      TensorAlgebra.lift K ((matUL_SlEnv K m n).comp (slMat K m n).subtype) u
        = TensorAlgebra.lift K ((matUL_SlEnv K m n).comp (slMat K m n).subtype) v := by
  intro u v huv
  cases huv with
  | bracket a b x y z hx hy hz =>
    simp only [map_sub, map_mul, map_smul, TensorAlgebra.lift_ι_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, matUL_SlEnv_apply]
    rw [hz]
    exact matU_bracket_SlEnv hx hy

variable (K m n) in
/-- `UslEnv → U(gl(m|n))`, `ιSl x ↦ matU x`. -/
noncomputable def phiSlEnv : UslEnv K m n →ₐ[K] U K m n :=
  RingQuot.liftAlgHom K
    ⟨TensorAlgebra.lift K ((matUL_SlEnv K m n).comp (slMat K m n).subtype), phi_lift_rel_SlEnv⟩

theorem phiSlEnv_ι (x : slMat K m n) :
    phiSlEnv K m n (ιSl K m n x) = matU K m n (x : Matrix (Idx m n) (Idx m n) K) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K
    (TensorAlgebra.lift K ((matUL_SlEnv K m n).comp (slMat K m n).subtype)) phi_lift_rel_SlEnv
    (TensorAlgebra.ι K x)).trans (TensorAlgebra.lift_ι_apply _ _)

end OddSingularVector
