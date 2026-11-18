/-
The filtration of the Fock space by the degree, and the degrees of the operators of the model.

`Fle k` is the span of the products of at most `k` creation operators applied to the vacuum. A
creation operator raises the degree by one and an annihilation operator lowers it by one, so every
operator built from them has a degree `OpLe e`. For the operators `rho lam i j` of the model:

* all of them have degree at most `1` (`opLe_rho`);
* for `i ≤ j` (diagonal and raising operators) the degree is at most `0` (`opLe_rho_of_le`);
* for `j < i` the operator `rho lam i j - y (i, j)` has degree at most `0` (`opLe_rho_sub_y`), and
  `rho lam i j` does not depend on `lam` (`rho_low_indep`).

A polynomial in the even variables that is homogeneous of degree `k` and lies in `Fle (k - 1)` is
zero (`eq_zero_of_isHomogeneous_of_mem_Fle`); this is what makes leading terms well defined.
-/
import OddSingularVector.Model.Stages
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {m n : ℕ} [Parity m n]

/-! ### The filtration -/

variable (K m n) in
/-- The vectors of degree at most `k`. -/
noncomputable def Fle (k : ℤ) : Submodule K (Fock K m n) :=
  Submodule.span K
    {u | ∃ L : List (Var m n), (L.length : ℤ) ≤ k ∧
      u = (L.map (fun v => (y v : Op K m n))).prod vac}

theorem Fle_mono {k k' : ℤ} (h : k ≤ k') : Fle K m n k ≤ Fle K m n k' :=
  Submodule.span_mono (by
    rintro u ⟨L, hL, rfl⟩
    exact ⟨L, hL.trans h, rfl⟩)

theorem vac_mem_Fle : (vac : Fock K m n) ∈ Fle K m n 0 :=
  Submodule.subset_span ⟨[], le_refl _, rfl⟩

theorem Fle_neg {k : ℤ} (h : k < 0) : Fle K m n k = ⊥ := by
  rw [Fle, Submodule.span_eq_bot]
  rintro u ⟨L, hL, rfl⟩
  exfalso
  have := Int.natCast_nonneg L.length
  omega

theorem y_Fle (v : Var m n) (k : ℤ) :
    Fle K m n k ≤ (Fle K m n (k + 1)).comap (y v : Op K m n) := by
  refine Submodule.span_le.mpr ?_
  rintro u ⟨L, hL, rfl⟩
  refine Submodule.subset_span ⟨v :: L, ?_, ?_⟩
  · rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega
  · rw [List.map_cons, List.prod_cons, Module.End.mul_apply]

theorem d_y_apply' (v v' : Var m n) (u : Fock K m n) :
    d v (y v' u) = sg K (pv v) (pv v') • y v' (d v u) + (if v = v' then u else 0) := by
  have e := congrArg (fun T : Op K m n => T u) (d_mul_y (K := K) v v')
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, ite_op_apply,
    Module.End.one_apply] at e
  exact e

theorem d_prod_y_vac (v : Var m n) : ∀ L : List (Var m n),
    d v ((L.map (fun w => (y w : Op K m n))).prod vac) ∈ Fle K m n ((L.length : ℤ) - 1)
  | [] => by
    rw [List.map_nil, List.prod_nil, Module.End.one_apply, d_vac]
    exact Submodule.zero_mem _
  | w :: L => by
    have ih := d_prod_y_vac v L
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, d_y_apply']
    have e : ((w :: L).length : ℤ) - 1 = ((L.length : ℤ) - 1) + 1 := by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    rw [e]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (y_Fle w _ ih)) ?_
    split_ifs
    · refine Fle_mono (by omega) (Submodule.subset_span ⟨L, le_refl _, rfl⟩)
    · exact Submodule.zero_mem _

theorem d_Fle (v : Var m n) (k : ℤ) :
    Fle K m n k ≤ (Fle K m n (k - 1)).comap (d v : Op K m n) := by
  refine Submodule.span_le.mpr ?_
  rintro u ⟨L, hL, rfl⟩
  exact Fle_mono (by omega) (d_prod_y_vac v L)

/-- Every vector has a degree. -/
theorem exists_mem_Fle (u : Fock K m n) : ∃ k : ℤ, u ∈ Fle K m n k := by
  let Z : Submodule K (Fock K m n) :=
    { carrier := {u | ∃ k : ℤ, u ∈ Fle K m n k}
      add_mem' := by
        rintro a b ⟨k, hk⟩ ⟨k', hk'⟩
        exact ⟨max k k', Submodule.add_mem _ (Fle_mono (le_max_left _ _) hk)
          (Fle_mono (le_max_right _ _) hk')⟩
      zero_mem' := ⟨0, Submodule.zero_mem _⟩
      smul_mem' := by
        rintro c a ⟨k, hk⟩
        exact ⟨k, Submodule.smul_mem _ c hk⟩ }
  have hZ : Z = ⊤ := fock_span Z ⟨0, vac_mem_Fle⟩ (by
    rintro v u ⟨k, hk⟩
    exact ⟨k + 1, y_Fle v k hk⟩)
  have : u ∈ Z := by
    rw [hZ]
    exact Submodule.mem_top
  exact this

/-! ### The degree of an operator -/

variable (K m n) in
/-- The operator `T` raises the degree by at most `e`. -/
def OpLe (e : ℤ) (T : Op K m n) : Prop :=
  ∀ (k : ℤ) (u : Fock K m n), u ∈ Fle K m n k → T u ∈ Fle K m n (k + e)

theorem OpLe.mono {e e' : ℤ} {T : Op K m n} (h : OpLe K m n e T) (he : e ≤ e') :
    OpLe K m n e' T := fun k u hu => Fle_mono (by omega) (h k u hu)

theorem opLe_y (v : Var m n) : OpLe K m n 1 (y v) := fun k _ hu => y_Fle v k hu

theorem opLe_d (v : Var m n) : OpLe K m n (-1) (d v) := fun k _ hu => d_Fle v k hu

theorem opLe_zero (e : ℤ) : OpLe K m n e (0 : Op K m n) := fun _ _ _ => by
  rw [LinearMap.zero_apply]
  exact Submodule.zero_mem _

theorem opLe_one : OpLe K m n 0 (1 : Op K m n) := fun k u hu => by
  rw [Module.End.one_apply, add_zero]
  exact hu

theorem OpLe.add {e : ℤ} {S T : Op K m n} (hS : OpLe K m n e S) (hT : OpLe K m n e T) :
    OpLe K m n e (S + T) := fun k u hu => by
  rw [LinearMap.add_apply]
  exact Submodule.add_mem _ (hS k u hu) (hT k u hu)

theorem OpLe.neg {e : ℤ} {T : Op K m n} (hT : OpLe K m n e T) : OpLe K m n e (-T) :=
  fun k u hu => by
    rw [LinearMap.neg_apply]
    exact Submodule.neg_mem _ (hT k u hu)

theorem OpLe.sub {e : ℤ} {S T : Op K m n} (hS : OpLe K m n e S) (hT : OpLe K m n e T) :
    OpLe K m n e (S - T) := by
  rw [sub_eq_add_neg]
  exact hS.add hT.neg

theorem OpLe.smul {e : ℤ} {T : Op K m n} (c : K) (hT : OpLe K m n e T) :
    OpLe K m n e (c • T) := fun k u hu => by
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ c (hT k u hu)

theorem OpLe.mul {e e' : ℤ} {S T : Op K m n} (hS : OpLe K m n e S) (hT : OpLe K m n e' T) :
    OpLe K m n (e + e') (S * T) := fun k u hu => by
  rw [Module.End.mul_apply]
  have := hS _ _ (hT k u hu)
  rwa [add_assoc, add_comm e' e] at this

theorem OpLe.sum {ι : Type*} {e : ℤ} (s : Finset ι) {T : ι → Op K m n}
    (h : ∀ i ∈ s, OpLe K m n e (T i)) : OpLe K m n e (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact opLe_zero e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem opLe_y_mul_d (v w : Var m n) : OpLe K m n 0 (y v * d w : Op K m n) := by
  have := (opLe_y (K := K) v).mul (opLe_d w)
  rwa [add_neg_cancel] at this

/-! ### The degrees of the operators of the model -/

/-- Every operator of a stage has degree at most `1`, and at most `0` when `i ≤ j`. -/
theorem opLe_Rst (lam : Idx m n → K) : ∀ (k : ℕ) (i j : Idx m n),
    OpLe K m n 1 (Rst lam k i j) ∧ (i ≤ j → OpLe K m n 0 (Rst lam k i j)) := by
  intro k
  induction k with
  | zero =>
    intro i j
    exact ⟨opLe_zero 1, fun _ => opLe_zero 0⟩
  | succ k ih =>
    intro i j
    by_cases h : k < m + n
    · have e : Rst lam (k + 1) = step lam ⟨k, h⟩ (Rst lam k) := by simp [Rst, h]
      rw [e]
      set κ : Idx m n := ⟨k, h⟩ with hκ
      -- the entries `a, b < κ`
      have hLL : ∀ a b : Idx m n, OpLe K m n 1 (stepLL κ (Rst lam k) a b) ∧
          (a ≤ b → OpLe K m n 0 (stepLL κ (Rst lam k) a b)) := by
        intro a b
        unfold stepLL
        exact ⟨(ih a b).1.sub (((opLe_y_mul_d _ _).mono (by norm_num)).smul _),
          fun hab => ((ih a b).2 hab).sub ((opLe_y_mul_d _ _).smul _)⟩
      rcases lt_trichotomy i κ with hi | hi | hi
      · rcases lt_trichotomy j κ with hj | hj | hj
        · have e' : step lam κ (Rst lam k) i j = stepLL κ (Rst lam k) i j := by
            simp [step, hi, hj]
          rw [e']
          exact hLL i j
        · subst hj
          rw [step_col hi]
          have h0 : OpLe K m n 0
              (∑ c ∈ Iio κ, step lam κ (Rst lam k) i c * d (κ, c)
                - (sg K (pv (κ, i)) (pv (κ, i)) * lam κ) • d (κ, i)) := by
            refine OpLe.sub (OpLe.sum _ fun c hc => ?_) (((opLe_d _).mono (by norm_num)).smul _)
            have e' : step lam κ (Rst lam k) i c = stepLL κ (Rst lam k) i c := by
              simp [step, hi, mem_Iio.mp hc]
            rw [e']
            have := (hLL i c).1.mul (opLe_d (K := K) (κ, c))
            rwa [add_neg_cancel] at this
          exact ⟨h0.mono (by norm_num), fun _ => h0⟩
        · rw [step_of_lt_right hj]
          exact ⟨opLe_zero 1, fun _ => opLe_zero 0⟩
      · subst hi
        rcases lt_trichotomy j κ with hj | hj | hj
        · rw [step_row hj]
          exact ⟨opLe_y _, fun hle => absurd hj (not_lt.mpr hle)⟩
        · subst hj
          rw [step_diag]
          have h0 : OpLe K m n 0 (lam κ • (1 : Op K m n) + ∑ c ∈ Iio κ, y (κ, c) * d (κ, c)) :=
            (opLe_one.smul _).add (OpLe.sum _ fun c _ => opLe_y_mul_d _ _)
          exact ⟨h0.mono (by norm_num), fun _ => h0⟩
        · rw [step_of_lt_right hj]
          exact ⟨opLe_zero 1, fun _ => opLe_zero 0⟩
      · rw [step_of_lt_left hi]
        exact ⟨opLe_zero 1, fun _ => opLe_zero 0⟩
    · have e : Rst lam (k + 1) = Rst lam k := by simp [Rst, h]
      rw [e]
      exact ih i j

theorem opLe_rho (lam : Idx m n → K) (i j : Idx m n) : OpLe K m n 1 (rho lam i j) :=
  (opLe_Rst lam (m + n) i j).1

theorem opLe_rho_of_le (lam : Idx m n → K) {i j : Idx m n} (h : i ≤ j) :
    OpLe K m n 0 (rho lam i j) :=
  (opLe_Rst lam (m + n) i j).2 h

/-- The leading term of a lowering operator is the creation operator. -/
theorem opLe_Rst_sub_y (lam : Idx m n → K) : ∀ (k : ℕ) (i j : Idx m n), j < i → (i : ℕ) < k →
    OpLe K m n 0 (Rst lam k i j - y (i, j)) := by
  intro k
  induction k with
  | zero => intro i j _ hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i j hji hi
    by_cases h : k < m + n
    · have e : Rst lam (k + 1) = step lam ⟨k, h⟩ (Rst lam k) := by simp [Rst, h]
      rw [e]
      set κ : Idx m n := ⟨k, h⟩ with hκ
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
      · have hiκ : i < κ := Fin.lt_def.mpr hi'
        have hjκ : j < κ := lt_trans hji hiκ
        rw [step_LL hiκ hjκ]
        have e' : Rst lam k i j - sg K (pv (i, j)) (pv (κ, i)) • (y (κ, j) * d (κ, i)) - y (i, j)
            = (Rst lam k i j - y (i, j))
              - sg K (pv (i, j)) (pv (κ, i)) • (y (κ, j) * d (κ, i)) := by abel
        rw [e']
        exact (ih i j hji hi').sub ((opLe_y_mul_d _ _).smul _)
      · have hiκ : i = κ := Fin.ext hi'
        subst hiκ
        rw [step_row hji, sub_self]
        exact opLe_zero 0
    · have e : Rst lam (k + 1) = Rst lam k := by simp [Rst, h]
      rw [e]
      refine ih i j hji ?_
      have := i.isLt
      omega

theorem opLe_rho_sub_y (lam : Idx m n → K) {i j : Idx m n} (h : j < i) :
    OpLe K m n 0 (rho lam i j - y (i, j)) :=
  opLe_Rst_sub_y lam (m + n) i j h i.isLt

/-- The lowering operators do not depend on the highest weight. -/
theorem Rst_low_indep (lam lam' : Idx m n → K) : ∀ (k : ℕ) (i j : Idx m n), j < i →
    Rst lam k i j = Rst lam' k i j := by
  intro k
  induction k with
  | zero => intro i j _; rfl
  | succ k ih =>
    intro i j hji
    by_cases h : k < m + n
    · have e : Rst lam (k + 1) = step lam ⟨k, h⟩ (Rst lam k) := by simp [Rst, h]
      have e' : Rst lam' (k + 1) = step lam' ⟨k, h⟩ (Rst lam' k) := by simp [Rst, h]
      rw [e, e']
      set κ : Idx m n := ⟨k, h⟩ with hκ
      rcases lt_trichotomy i κ with hi | hi | hi
      · have hj : j < κ := lt_trans hji hi
        rw [step_LL hi hj, step_LL hi hj, ih i j hji]
      · subst hi
        rw [step_row hji, step_row hji]
      · rw [step_of_lt_left hi, step_of_lt_left hi]
    · have e : Rst lam (k + 1) = Rst lam k := by simp [Rst, h]
      have e' : Rst lam' (k + 1) = Rst lam' k := by simp [Rst, h]
      rw [e, e']
      exact ih i j hji

theorem rho_low_indep (lam lam' : Idx m n → K) {i j : Idx m n} (h : j < i) :
    rho lam i j = rho lam' i j :=
  Rst_low_indep lam lam' (m + n) i j h

/-! ### Homogeneous polynomials -/

/-- The vector `p ⊗ w` of the Fock space. -/
noncomputable abbrev ftm (p : MvPolynomial (BVar m n) K) (w : ExteriorAlgebra K (FVar m n → K)) :
    Fock K m n := Fock.tmul p w

/-- `p ↦ p ⊗ 1` is injective. -/
theorem ftm_one_injective (p : MvPolynomial (BVar m n) K)
    (h : ftm p (1 : ExteriorAlgebra K (FVar m n → K)) = 0) : p = 0 := by
  let φ : FockT K m n →ₗ[K] MvPolynomial (BVar m n) K :=
    (TensorProduct.rid K (MvPolynomial (BVar m n) K)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id
        (ExteriorAlgebra.algebraMapInv (R := K) (M := FVar m n → K)).toLinearMap
  have h1 : φ (p ⊗ₜ[K] (1 : ExteriorAlgebra K (FVar m n → K))) = p := by
    simp [φ]
  have h2 : (p ⊗ₜ[K] (1 : ExteriorAlgebra K (FVar m n → K))) = 0 := h
  rw [h2, map_zero] at h1
  exact h1.symm

/-- A homogeneous polynomial of degree `k` in the even variables that has degree at most `k - 1`
as a vector of the Fock space is zero. -/
theorem eq_zero_of_isHomogeneous_of_mem_Fle [CharZero K] : ∀ (k : ℕ)
    (p : MvPolynomial (BVar m n) K), p.IsHomogeneous k →
    ftm p (1 : ExteriorAlgebra K (FVar m n → K)) ∈ Fle K m n ((k : ℤ) - 1) → p = 0 := by
  intro k
  induction k with
  | zero =>
    intro p _ hp
    rw [Fle_neg (by norm_num)] at hp
    exact ftm_one_injective p ((Submodule.mem_bot K).mp hp)
  | succ k ih =>
    intro p hp hmem
    have hd : ∀ b : BVar m n, MvPolynomial.pderiv b p = 0 := by
      intro b
      refine ih _ (by simpa using hp.pderiv (i := b)) ?_
      have := d_Fle (K := K) b.1 _ hmem
      rw [Submodule.mem_comap, d_of_even b.2] at this
      have e : ((k + 1 : ℕ) : ℤ) - 1 - 1 = (k : ℤ) - 1 := by push_cast; ring
      rw [e] at this
      exact this
    have he := hp.sum_X_mul_pderiv
    simp only [hd, mul_zero, Finset.sum_const_zero] at he
    have hk : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [← Nat.cast_smul_eq_nsmul K] at he
    exact (smul_eq_zero.mp he.symm).resolve_left hk

end OddSingularVector
