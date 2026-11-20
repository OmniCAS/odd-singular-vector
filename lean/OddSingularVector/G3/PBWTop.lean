/-
Leading terms of the ordered monomials in the Fock model of `G(3)` (`G3/Model.lean`), for the
linear independence of `G3/PBWIndep.lean`. This follows `OSPE/PBW.lean`.

For a lowering generator `x`, the matrix `adG K x` is strictly lower triangular in the positions,
so `ThetaG λ (adG K x) = Y_x + (degree ≤ 0)`, where `Y_x = ellG (adG K x) = ∑ (adG x)_{wu} y(w, u)`
is linear in the creation operators (`opLe_ThetaG_sub_ellG`, from `opLe_rho_sub_y`). For an even
`x` it is the multiplication by the linear polynomial `lpolG (adG K x)` (`ellG_ftm`).

* `QuG_vac_top`: `QuG K n · vac` has degree `≤ |n| = ∑ n_k`, and its component of degree `|n|` is
  `∏_k lpolG(adG (yG k))^{n_k}`.
* `QuMG`: the linear map from the polynomials in six variables to `UG K` sending the monomial with
  the exponents `n` to `QuG K n`; `LpolyG`, the symbol map (the variable `k` goes to
  `lpolG (adG K (yG k))`); `QuMG_top`: the component of the top degree of `QuMG p · vac` is the
  symbol of the top homogeneous component of `p`.
-/
import OddSingularVector.G3.PBWWord
import OddSingularVector.G3.Model

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K]

/-! ### The creation part of an operator -/

/-- The creation part of the operator of a matrix. -/
noncomputable def ellG (X : Matrix GenG GenG K) : Op K DimG 0 :=
  ∑ w, ∑ u, X w u • y ((posG w, posG u) : Var DimG 0)

theorem opLe_ThetaG (lam : Fin 3 → K) (X : Matrix GenG GenG K) :
    OpLe K DimG 0 1 (ThetaG lam X) := by
  rw [ThetaG_apply]
  exact OpLe.sum _ fun w _ => OpLe.sum _ fun u _ =>
    (opLe_rho (LamG lam) (posG w) (posG u)).smul _

theorem opLe_ellG (X : Matrix GenG GenG K) : OpLe K DimG 0 1 (ellG X) :=
  OpLe.sum _ fun _ _ => OpLe.sum _ fun _ _ => (opLe_y _).smul _

/-- For a lowering generator, the operator and its creation part differ by an operator of degree
at most `0`. -/
theorem opLe_ThetaG_sub_ellG (lam : Fin 3 → K) {x : GenG} (hx : IsLowG x) :
    OpLe K DimG 0 0 (ThetaG lam (adG K x) - ellG (adG K x)) := by
  have e : ThetaG lam (adG K x) - ellG (adG K x)
      = ∑ w, ∑ u, adG K x w u • (rhoOpG lam w u - y ((posG w, posG u) : Var DimG 0)) := by
    rw [ThetaG_apply, ellG, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_sub]
  rw [e]
  refine OpLe.sum _ fun w _ => OpLe.sum _ fun u _ => ?_
  by_cases h : adG K x w u = 0
  · rw [h, zero_smul]
    exact opLe_zero 0
  · exact (opLe_rho_sub_y (LamG lam) (adG_lower hx h)).smul _

/-! ### Linear polynomials -/

theorem ftmG_add_left (p q : MvPolynomial (BVar DimG 0) K)
    (w : ExteriorAlgebra K (FVar DimG 0 → K)) : ftm (p + q) w = ftm p w + ftm q w :=
  Fock.add_tmul p q w

theorem ftmG_smul_left (c : K) (p : MvPolynomial (BVar DimG 0) K)
    (w : ExteriorAlgebra K (FVar DimG 0 → K)) : ftm (c • p) w = c • ftm p w :=
  Fock.smul_tmul c p w

theorem ftmG_zero_left (w : ExteriorAlgebra K (FVar DimG 0 → K)) :
    ftm (0 : MvPolynomial (BVar DimG 0) K) w = 0 :=
  Fock.zero_tmul w

theorem ftmG_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (BVar DimG 0) K)
    (w : ExteriorAlgebra K (FVar DimG 0 → K)) :
    ftm (∑ i ∈ s, f i) w = ∑ i ∈ s, ftm (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ftmG_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ftmG_add_left, ih]

variable (K) in
/-- The even variable `y(w, u)` (or `0` if it is odd). -/
noncomputable def xvG (w u : GenG) : MvPolynomial (BVar DimG 0) K :=
  if h : pv ((posG w, posG u) : Var DimG 0) = false then MvPolynomial.X ⟨(posG w, posG u), h⟩
  else 0

/-- The linear polynomial of a matrix in the even variables. -/
noncomputable def lpolG (X : Matrix GenG GenG K) : MvPolynomial (BVar DimG 0) K :=
  ∑ w, ∑ u, X w u • xvG K w u

/-- For an even matrix, the creation part is the multiplication by the linear polynomial. -/
theorem ellG_ftm {X : Matrix GenG GenG K} (hX : ∀ w u, X w u ≠ 0 → pvG w u = false)
    (p : MvPolynomial (BVar DimG 0) K) (f : ExteriorAlgebra K (FVar DimG 0 → K)) :
    ellG X (ftm p f) = ftm (lpolG X * p) f := by
  unfold ellG lpolG
  rw [LinearMap.sum_apply, Finset.sum_mul, ftmG_sum_left]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [LinearMap.sum_apply, Finset.sum_mul, ftmG_sum_left]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [LinearMap.smul_apply, smul_mul_assoc, ftmG_smul_left]
  by_cases h : pv ((posG w, posG u) : Var DimG 0) = false
  · rw [xvG, dite_eq_left h, y_of_even h]
    rfl
  · have hx : X w u = 0 := by
      by_contra hne
      exact h (hX w u hne)
    rw [hx, zero_smul, zero_smul]

theorem xvG_isHomogeneous (w u : GenG) : (xvG K w u).IsHomogeneous 1 := by
  unfold xvG
  split_ifs
  · exact MvPolynomial.isHomogeneous_X _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem lpolG_isHomogeneous (X : Matrix GenG GenG K) : (lpolG X).IsHomogeneous 1 := by
  unfold lpolG
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun w _ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun u _ => ?_
  rw [MvPolynomial.smul_eq_C_mul]
  exact (xvG_isHomogeneous w u).C_mul _

theorem adG_yG_even (k : Fin 6) (w u : GenG) (h : adG K (yG k) w u ≠ 0) : pvG w u = false :=
  (adG_pv (yG k) w u h).trans (gparG_yG k)

/-! ### The leading terms of the ordered monomials -/

/-- One step: a lowering generator `yG k` raises the degree by one, and multiplies the leading
term by `lpolG (adG K (yG k))`. -/
theorem top_stepG (lam : Fin 3 → K) (k : Fin 6) {a : ℤ} {v : Fock K DimG 0}
    {P : MvPolynomial (BVar DimG 0) K} (hv : v ∈ Fle K DimG 0 a)
    (hP : v - ftm P 1 ∈ Fle K DimG 0 (a - 1)) :
    ThetaG lam (adG K (yG k)) v ∈ Fle K DimG 0 (a + 1) ∧
      ThetaG lam (adG K (yG k)) v - ftm (lpolG (adG K (yG k)) * P) 1 ∈ Fle K DimG 0 a := by
  refine ⟨opLe_ThetaG lam _ _ _ hv, ?_⟩
  rw [← ellG_ftm (adG_yG_even k)]
  have e : ThetaG lam (adG K (yG k)) v - ellG (adG K (yG k)) (ftm P 1)
      = (ThetaG lam (adG K (yG k)) - ellG (adG K (yG k))) v
        + ellG (adG K (yG k)) (v - ftm P 1) := by
    rw [LinearMap.sub_apply, map_sub]
    abel
  rw [e]
  refine Submodule.add_mem _ ?_ ?_
  · have := opLe_ThetaG_sub_ellG lam (isLowG_yG k) _ _ hv
    rwa [add_zero] at this
  · have := opLe_ellG (adG K (yG k)) _ _ hP
    rwa [sub_add_cancel] at this

theorem top_powG (lam : Fin 3 → K) (k : Fin 6) :
    ∀ (m : ℕ) {a : ℤ} {v : Fock K DimG 0} {P : MvPolynomial (BVar DimG 0) K},
      v ∈ Fle K DimG 0 a → v - ftm P 1 ∈ Fle K DimG 0 (a - 1) →
      (ThetaG lam (adG K (yG k)) ^ m) v ∈ Fle K DimG 0 (a + m) ∧
        (ThetaG lam (adG K (yG k)) ^ m) v - ftm (lpolG (adG K (yG k)) ^ m * P) 1
          ∈ Fle K DimG 0 (a + m - 1)
  | 0, a, v, P, hv, hP => by
    simp only [pow_zero, Module.End.one_apply, one_mul, Nat.cast_zero, add_zero]
    exact ⟨hv, hP⟩
  | m + 1, a, v, P, hv, hP => by
    obtain ⟨h1, h2⟩ := top_powG lam k m hv hP
    obtain ⟨h3, h4⟩ := top_stepG lam k h1 h2
    rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
    have e2 : (a + ((m + 1 : ℕ) : ℤ)) = a + m + 1 := by push_cast; ring
    rw [e2, add_sub_cancel_right]
    exact ⟨h3, h4⟩

/-- The symbol of `QuG K n`. -/
noncomputable def symQG (n : Fin 6 → ℕ) : MvPolynomial (BVar DimG 0) K :=
  ∏ k, lpolG (adG K (yG k)) ^ n k

theorem repG_QuG_apply [CharZero K] (lam : Fin 3 → K) (n : Fin 6 → ℕ) (v : Fock K DimG 0) :
    repG lam (QuG K n) v = (ThetaG lam (adG K (yG 0)) ^ n 0) ((ThetaG lam (adG K (yG 1)) ^ n 1)
      ((ThetaG lam (adG K (yG 2)) ^ n 2) ((ThetaG lam (adG K (yG 3)) ^ n 3)
        ((ThetaG lam (adG K (yG 4)) ^ n 4) ((ThetaG lam (adG K (yG 5)) ^ n 5) v))))) := by
  simp only [QuG, map_mul, map_pow, repG_genG, Module.End.mul_apply]

/-- **The leading term of an ordered monomial**: `QuG K n · vac` has degree at most `|n|`, and
differs from its symbol by a vector of degree at most `|n| - 1`. -/
theorem QuG_vac_top [CharZero K] (lam : Fin 3 → K) (n : Fin 6 → ℕ) :
    repG lam (QuG K n) vac ∈ Fle K DimG 0 (∑ k, (n k : ℤ)) ∧
      repG lam (QuG K n) vac - ftm (symQG n) 1 ∈ Fle K DimG 0 (∑ k, (n k : ℤ) - 1) := by
  have h0 : (vac : Fock K DimG 0) ∈ Fle K DimG 0 0 := vac_mem_Fle
  have h0' : (vac : Fock K DimG 0) - ftm 1 1 ∈ Fle K DimG 0 (0 - 1) := by
    rw [show (vac : Fock K DimG 0) - ftm 1 1 = 0 from sub_self _]
    exact Submodule.zero_mem _
  obtain ⟨a5, b5⟩ := top_powG lam 5 (n 5) h0 h0'
  obtain ⟨a4, b4⟩ := top_powG lam 4 (n 4) a5 b5
  obtain ⟨a3, b3⟩ := top_powG lam 3 (n 3) a4 b4
  obtain ⟨a2, b2⟩ := top_powG lam 2 (n 2) a3 b3
  obtain ⟨a1, b1⟩ := top_powG lam 1 (n 1) a2 b2
  obtain ⟨a0, b0⟩ := top_powG lam 0 (n 0) a1 b1
  have ed : (0 : ℤ) + (n 5 : ℤ) + (n 4 : ℤ) + (n 3 : ℤ) + (n 2 : ℤ) + (n 1 : ℤ) + (n 0 : ℤ)
      = ∑ k, (n k : ℤ) := by
    rw [Fin.sum_univ_six]
    ring
  have ep : lpolG (adG K (yG 0)) ^ n 0 * (lpolG (adG K (yG 1)) ^ n 1 *
      (lpolG (adG K (yG 2)) ^ n 2 * (lpolG (adG K (yG 3)) ^ n 3 *
        (lpolG (adG K (yG 4)) ^ n 4 * (lpolG (adG K (yG 5)) ^ n 5 * 1))))) = symQG n := by
    rw [symQG, Fin.prod_univ_six]
    ring
  rw [repG_QuG_apply, ← ed, ← ep]
  exact ⟨a0, b0⟩

/-! ### Quantisation -/

variable (K) in
/-- The quantisation map: the monomial with the exponents `e` goes to `QuG K e`. -/
noncomputable def QuMG : MvPolynomial (Fin 6) K →ₗ[K] UG K :=
  (MvPolynomial.basisMonomials (Fin 6) K).constr K (fun e => QuG K e)

theorem QuMG_monomial (e : Fin 6 →₀ ℕ) : QuMG K (MvPolynomial.monomial e 1) = QuG K e := by
  have h := (MvPolynomial.basisMonomials (Fin 6) K).constr_basis K (fun e => QuG K e) e
  rwa [MvPolynomial.coe_basisMonomials] at h

variable (K) in
/-- The symbol map: the variable `k` goes to the linear polynomial of `yG k`. -/
noncomputable def LpolyG : MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (BVar DimG 0) K :=
  MvPolynomial.aeval (fun k => lpolG (adG K (yG k)))

theorem LpolyG_monomial (e : Fin 6 →₀ ℕ) :
    LpolyG K (MvPolynomial.monomial e 1) = symQG e := by
  rw [LpolyG, MvPolynomial.aeval_monomial, map_one, one_mul, symQG,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem LpolyG_isHomogeneous {p : MvPolynomial (Fin 6) K} {k : ℕ} (hp : p.IsHomogeneous k) :
    (LpolyG K p).IsHomogeneous k := by
  have := hp.aeval (fun g : Fin 6 => lpolG (adG K (yG g))) (fun g => lpolG_isHomogeneous _)
  rwa [one_mul] at this

theorem degree_eq_sum (e : Fin 6 →₀ ℕ) : (e.sum fun _ n => n) = ∑ k, e k :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem monoG_smul (e : Fin 6 →₀ ℕ) (c : K) :
    MvPolynomial.monomial e c = c • MvPolynomial.monomial e (1 : K) := by
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

theorem QuMG_monomial_mem [CharZero K] (lam : Fin 3 → K) (e : Fin 6 →₀ ℕ) :
    repG lam (QuMG K (MvPolynomial.monomial e 1)) vac
      ∈ Fle K DimG 0 ((e.sum fun _ n => n : ℕ) : ℤ) := by
  rw [QuMG_monomial, degree_eq_sum]
  push_cast
  exact (QuG_vac_top lam e).1

theorem QuMG_monomial_top [CharZero K] (lam : Fin 3 → K) (e : Fin 6 →₀ ℕ) :
    repG lam (QuMG K (MvPolynomial.monomial e 1)) vac
        - ftm (LpolyG K (MvPolynomial.monomial e 1)) 1
      ∈ Fle K DimG 0 (((e.sum fun _ n => n : ℕ) : ℤ) - 1) := by
  rw [QuMG_monomial, LpolyG_monomial, degree_eq_sum]
  push_cast
  exact (QuG_vac_top lam e).2

theorem repG_QuMG_eq_sum [CharZero K] (lam : Fin 3 → K) (p : MvPolynomial (Fin 6) K) :
    repG lam (QuMG K p) vac
      = ∑ e ∈ p.support, p.coeff e • repG lam (QuMG K (MvPolynomial.monomial e 1)) vac := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [monoG_smul, map_smul, map_smul, LinearMap.smul_apply]

/-- The quantisation of a polynomial of degree at most `k` has degree at most `k`. -/
theorem QuMG_mem_Fle [CharZero K] (lam : Fin 3 → K) (p : MvPolynomial (Fin 6) K) :
    repG lam (QuMG K p) vac ∈ Fle K DimG 0 (p.totalDegree : ℤ) := by
  rw [repG_QuMG_eq_sum]
  refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
  refine Fle_mono ?_ (QuMG_monomial_mem lam e)
  exact_mod_cast MvPolynomial.le_totalDegree he

/-- **The leading term of the quantisation.** For a polynomial of degree at most `k`, the vector
`QuMG p · vac` and the symbol of the homogeneous component of degree `k` of `p` differ by a vector
of degree at most `k - 1`. -/
theorem QuMG_top [CharZero K] (lam : Fin 3 → K) (k : ℕ) (p : MvPolynomial (Fin 6) K)
    (hp : p.totalDegree ≤ k) :
    repG lam (QuMG K p) vac - ftm (LpolyG K (MvPolynomial.homogeneousComponent k p)) 1
      ∈ Fle K DimG 0 ((k : ℤ) - 1) := by
  classical
  have e2 : ftm (LpolyG K (MvPolynomial.homogeneousComponent k p)) 1
      = ∑ e ∈ p.support, if e.degree = k then
          p.coeff e • ftm (LpolyG K (MvPolynomial.monomial e 1)) 1 else 0 := by
    rw [MvPolynomial.homogeneousComponent_apply, map_sum, ftmG_sum_left, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [monoG_smul, map_smul, ftmG_smul_left]
    · rfl
  rw [repG_QuMG_eq_sum, e2, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun e he => ?_
  have hle : (e.sum fun _ n => n) ≤ k := (MvPolynomial.le_totalDegree he).trans hp
  split_ifs with hd
  · rw [← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    have := QuMG_monomial_top (K := K) lam e
    have hd' : (e.sum fun _ n => n) = k := hd
    rwa [hd'] at this
  · rw [sub_zero]
    refine Submodule.smul_mem _ _ (Fle_mono ?_ (QuMG_monomial_mem lam e))
    have hd' : (e.sum fun _ n => n) ≠ k := hd
    have : (e.sum fun _ n => n) < k := lt_of_le_of_ne hle hd'
    omega

end OddSingularVector
