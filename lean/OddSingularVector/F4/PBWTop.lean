/-
Leading terms of the ordered monomials in the Fock model of `F(4)` (`F4/Model.lean`), for the
linear independence of `F4/PBWIndep.lean`. This follows `G3/PBWTop.lean`.

For a lowering generator `x`, the matrix `adF K x` is strictly lower triangular in the positions,
so `ThetaF λ (adF K x) = Y_x + (degree ≤ 0)`, where `Y_x = ellF (adF K x) = ∑ (adF x)_{wu} y(w, u)`
is linear in the creation operators (`opLe_ThetaF_sub_ellF`, from `opLe_rho_sub_y`). For an even
`x` it is the multiplication by the linear polynomial `lpolF (adF K x)` (`ellF_ftm`).

* `QuF_vac_top`: `QuF K n · vac` has degree `≤ |n| = ∑ n_k`, and its component of degree `|n|` is
  `∏_k lpolF(adF (yF4 k))^{n_k}`.
* `QuMF`: the linear map from the polynomials in nine variables to `UF4 K` sending the monomial with
  the exponents `n` to `QuF K n`; `LpolyF`, the symbol map (the variable `k` goes to
  `lpolF (adF K (yF4 k))`); `QuMF_top`: the component of the top degree of `QuMF p · vac` is the
  symbol of the top homogeneous component of `p`.
-/
import OddSingularVector.F4.PBWWord
import OddSingularVector.F4.Model

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K]

/-! ### The creation part of an operator -/

/-- The creation part of the operator of a matrix. -/
noncomputable def ellF (X : Matrix GenF GenF K) : Op K DimF 0 :=
  ∑ w, ∑ u, X w u • y ((posF w, posF u) : Var DimF 0)

theorem opLe_ThetaF (lam : Fin 4 → K) (X : Matrix GenF GenF K) :
    OpLe K DimF 0 1 (ThetaF lam X) := by
  rw [ThetaF_apply]
  exact OpLe.sum _ fun w _ => OpLe.sum _ fun u _ =>
    (opLe_rho (LamF lam) (posF w) (posF u)).smul _

theorem opLe_ellF (X : Matrix GenF GenF K) : OpLe K DimF 0 1 (ellF X) :=
  OpLe.sum _ fun _ _ => OpLe.sum _ fun _ _ => (opLe_y _).smul _

/-- For a lowering generator, the operator and its creation part differ by an operator of degree
at most `0`. -/
theorem opLe_ThetaF_sub_ellF (lam : Fin 4 → K) {x : GenF} (hx : IsLowF x) :
    OpLe K DimF 0 0 (ThetaF lam (adF K x) - ellF (adF K x)) := by
  have e : ThetaF lam (adF K x) - ellF (adF K x)
      = ∑ w, ∑ u, adF K x w u • (rhoOpF lam w u - y ((posF w, posF u) : Var DimF 0)) := by
    rw [ThetaF_apply, ellF, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_sub]
  rw [e]
  refine OpLe.sum _ fun w _ => OpLe.sum _ fun u _ => ?_
  by_cases h : adF K x w u = 0
  · rw [h, zero_smul]
    exact opLe_zero 0
  · exact (opLe_rho_sub_y (LamF lam) (adF_lower hx h)).smul _

/-! ### Linear polynomials -/

theorem ftmF4_add_left (p q : MvPolynomial (BVar DimF 0) K)
    (w : ExteriorAlgebra K (FVar DimF 0 → K)) : ftm (p + q) w = ftm p w + ftm q w :=
  Fock.add_tmul p q w

theorem ftmF4_smul_left (c : K) (p : MvPolynomial (BVar DimF 0) K)
    (w : ExteriorAlgebra K (FVar DimF 0 → K)) : ftm (c • p) w = c • ftm p w :=
  Fock.smul_tmul c p w

theorem ftmF4_zero_left (w : ExteriorAlgebra K (FVar DimF 0 → K)) :
    ftm (0 : MvPolynomial (BVar DimF 0) K) w = 0 :=
  Fock.zero_tmul w

theorem ftmF4_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (BVar DimF 0) K)
    (w : ExteriorAlgebra K (FVar DimF 0 → K)) :
    ftm (∑ i ∈ s, f i) w = ∑ i ∈ s, ftm (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ftmF4_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ftmF4_add_left, ih]

variable (K) in
/-- The even variable `y(w, u)` (or `0` if it is odd). -/
noncomputable def xvF4 (w u : GenF) : MvPolynomial (BVar DimF 0) K :=
  if h : pv ((posF w, posF u) : Var DimF 0) = false then MvPolynomial.X ⟨(posF w, posF u), h⟩
  else 0

/-- The linear polynomial of a matrix in the even variables. -/
noncomputable def lpolF (X : Matrix GenF GenF K) : MvPolynomial (BVar DimF 0) K :=
  ∑ w, ∑ u, X w u • xvF4 K w u

/-- For an even matrix, the creation part is the multiplication by the linear polynomial. -/
theorem ellF_ftm {X : Matrix GenF GenF K} (hX : ∀ w u, X w u ≠ 0 → pvF w u = false)
    (p : MvPolynomial (BVar DimF 0) K) (f : ExteriorAlgebra K (FVar DimF 0 → K)) :
    ellF X (ftm p f) = ftm (lpolF X * p) f := by
  unfold ellF lpolF
  rw [LinearMap.sum_apply, Finset.sum_mul, ftmF4_sum_left]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [LinearMap.sum_apply, Finset.sum_mul, ftmF4_sum_left]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [LinearMap.smul_apply, smul_mul_assoc, ftmF4_smul_left]
  by_cases h : pv ((posF w, posF u) : Var DimF 0) = false
  · rw [xvF4, dite_eq_left h, y_of_even h]
    rfl
  · have hx : X w u = 0 := by
      by_contra hne
      exact h (hX w u hne)
    rw [hx, zero_smul, zero_smul]

theorem xvF4_isHomogeneous (w u : GenF) : (xvF4 K w u).IsHomogeneous 1 := by
  unfold xvF4
  split_ifs
  · exact MvPolynomial.isHomogeneous_X _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem lpolF_isHomogeneous (X : Matrix GenF GenF K) : (lpolF X).IsHomogeneous 1 := by
  unfold lpolF
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun w _ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun u _ => ?_
  rw [MvPolynomial.smul_eq_C_mul]
  exact (xvF4_isHomogeneous w u).C_mul _

theorem adF_yF4_even (k : Fin 9) (w u : GenF) (h : adF K (yF4 k) w u ≠ 0) : pvF w u = false :=
  (adF_pv (yF4 k) w u h).trans (gparF_yF4 k)

/-! ### The leading terms of the ordered monomials -/

/-- One step: a lowering generator `yF4 k` raises the degree by one, and multiplies the leading
term by `lpolF (adF K (yF4 k))`. -/
theorem top_stepF (lam : Fin 4 → K) (k : Fin 9) {a : ℤ} {v : Fock K DimF 0}
    {P : MvPolynomial (BVar DimF 0) K} (hv : v ∈ Fle K DimF 0 a)
    (hP : v - ftm P 1 ∈ Fle K DimF 0 (a - 1)) :
    ThetaF lam (adF K (yF4 k)) v ∈ Fle K DimF 0 (a + 1) ∧
      ThetaF lam (adF K (yF4 k)) v - ftm (lpolF (adF K (yF4 k)) * P) 1 ∈ Fle K DimF 0 a := by
  refine ⟨opLe_ThetaF lam _ _ _ hv, ?_⟩
  rw [← ellF_ftm (adF_yF4_even k)]
  have e : ThetaF lam (adF K (yF4 k)) v - ellF (adF K (yF4 k)) (ftm P 1)
      = (ThetaF lam (adF K (yF4 k)) - ellF (adF K (yF4 k))) v
        + ellF (adF K (yF4 k)) (v - ftm P 1) := by
    rw [LinearMap.sub_apply, map_sub]
    abel
  rw [e]
  refine Submodule.add_mem _ ?_ ?_
  · have := opLe_ThetaF_sub_ellF lam (isLowF_yF4 k) _ _ hv
    rwa [add_zero] at this
  · have := opLe_ellF (adF K (yF4 k)) _ _ hP
    rwa [sub_add_cancel] at this

theorem top_powF (lam : Fin 4 → K) (k : Fin 9) :
    ∀ (m : ℕ) {a : ℤ} {v : Fock K DimF 0} {P : MvPolynomial (BVar DimF 0) K},
      v ∈ Fle K DimF 0 a → v - ftm P 1 ∈ Fle K DimF 0 (a - 1) →
      (ThetaF lam (adF K (yF4 k)) ^ m) v ∈ Fle K DimF 0 (a + m) ∧
        (ThetaF lam (adF K (yF4 k)) ^ m) v - ftm (lpolF (adF K (yF4 k)) ^ m * P) 1
          ∈ Fle K DimF 0 (a + m - 1)
  | 0, a, v, P, hv, hP => by
    simp only [pow_zero, Module.End.one_apply, one_mul, Nat.cast_zero, add_zero]
    exact ⟨hv, hP⟩
  | m + 1, a, v, P, hv, hP => by
    obtain ⟨h1, h2⟩ := top_powF lam k m hv hP
    obtain ⟨h3, h4⟩ := top_stepF lam k h1 h2
    rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
    have e2 : (a + ((m + 1 : ℕ) : ℤ)) = a + m + 1 := by push_cast; ring
    rw [e2, add_sub_cancel_right]
    exact ⟨h3, h4⟩

/-- The symbol of `QuF K n`. -/
noncomputable def symQF (n : Fin 9 → ℕ) : MvPolynomial (BVar DimF 0) K :=
  ∏ k, lpolF (adF K (yF4 k)) ^ n k

theorem repF_QuF_apply [CharZero K] (lam : Fin 4 → K) (n : Fin 9 → ℕ) (v : Fock K DimF 0) :
    repF lam (QuF K n) v = (ThetaF lam (adF K (yF4 0)) ^ n 0) ((ThetaF lam (adF K (yF4 1)) ^ n 1)
      ((ThetaF lam (adF K (yF4 2)) ^ n 2) ((ThetaF lam (adF K (yF4 3)) ^ n 3)
        ((ThetaF lam (adF K (yF4 4)) ^ n 4) ((ThetaF lam (adF K (yF4 5)) ^ n 5)
          ((ThetaF lam (adF K (yF4 6)) ^ n 6) ((ThetaF lam (adF K (yF4 7)) ^ n 7)
            ((ThetaF lam (adF K (yF4 8)) ^ n 8) v)))))))) := by
  simp only [QuF, map_mul, map_pow, repF_genF, Module.End.mul_apply]

/-- **The leading term of an ordered monomial**: `QuF K n · vac` has degree at most `|n|`, and
differs from its symbol by a vector of degree at most `|n| - 1`. -/
theorem QuF_vac_top [CharZero K] (lam : Fin 4 → K) (n : Fin 9 → ℕ) :
    repF lam (QuF K n) vac ∈ Fle K DimF 0 (∑ k, (n k : ℤ)) ∧
      repF lam (QuF K n) vac - ftm (symQF n) 1 ∈ Fle K DimF 0 (∑ k, (n k : ℤ) - 1) := by
  have h0 : (vac : Fock K DimF 0) ∈ Fle K DimF 0 0 := vac_mem_Fle
  have h0' : (vac : Fock K DimF 0) - ftm 1 1 ∈ Fle K DimF 0 (0 - 1) := by
    rw [show (vac : Fock K DimF 0) - ftm 1 1 = 0 from sub_self _]
    exact Submodule.zero_mem _
  obtain ⟨a8, b8⟩ := top_powF lam 8 (n 8) h0 h0'
  obtain ⟨a7, b7⟩ := top_powF lam 7 (n 7) a8 b8
  obtain ⟨a6, b6⟩ := top_powF lam 6 (n 6) a7 b7
  obtain ⟨a5, b5⟩ := top_powF lam 5 (n 5) a6 b6
  obtain ⟨a4, b4⟩ := top_powF lam 4 (n 4) a5 b5
  obtain ⟨a3, b3⟩ := top_powF lam 3 (n 3) a4 b4
  obtain ⟨a2, b2⟩ := top_powF lam 2 (n 2) a3 b3
  obtain ⟨a1, b1⟩ := top_powF lam 1 (n 1) a2 b2
  obtain ⟨a0, b0⟩ := top_powF lam 0 (n 0) a1 b1
  have ed : (0 : ℤ) + (n 8 : ℤ) + (n 7 : ℤ) + (n 6 : ℤ) + (n 5 : ℤ) + (n 4 : ℤ) + (n 3 : ℤ)
      + (n 2 : ℤ) + (n 1 : ℤ) + (n 0 : ℤ) = ∑ k, (n k : ℤ) := by
    rw [sum_univ_nineF]
    ring
  have ep : lpolF (adF K (yF4 0)) ^ n 0 * (lpolF (adF K (yF4 1)) ^ n 1 *
      (lpolF (adF K (yF4 2)) ^ n 2 * (lpolF (adF K (yF4 3)) ^ n 3 *
        (lpolF (adF K (yF4 4)) ^ n 4 * (lpolF (adF K (yF4 5)) ^ n 5 *
          (lpolF (adF K (yF4 6)) ^ n 6 * (lpolF (adF K (yF4 7)) ^ n 7 *
            (lpolF (adF K (yF4 8)) ^ n 8 * 1)))))))) = symQF n := by
    rw [symQF, prod_univ_nineF]
    ring
  rw [repF_QuF_apply, ← ed, ← ep]
  exact ⟨a0, b0⟩

/-! ### Quantisation -/

variable (K) in
/-- The quantisation map: the monomial with the exponents `e` goes to `QuF K e`. -/
noncomputable def QuMF : MvPolynomial (Fin 9) K →ₗ[K] UF4 K :=
  (MvPolynomial.basisMonomials (Fin 9) K).constr K (fun e => QuF K e)

theorem QuMF_monomial (e : Fin 9 →₀ ℕ) : QuMF K (MvPolynomial.monomial e 1) = QuF K e := by
  have h := (MvPolynomial.basisMonomials (Fin 9) K).constr_basis K (fun e => QuF K e) e
  rwa [MvPolynomial.coe_basisMonomials] at h

variable (K) in
/-- The symbol map: the variable `k` goes to the linear polynomial of `yF4 k`. -/
noncomputable def LpolyF : MvPolynomial (Fin 9) K →ₐ[K] MvPolynomial (BVar DimF 0) K :=
  MvPolynomial.aeval (fun k => lpolF (adF K (yF4 k)))

theorem LpolyF_monomial (e : Fin 9 →₀ ℕ) :
    LpolyF K (MvPolynomial.monomial e 1) = symQF e := by
  rw [LpolyF, MvPolynomial.aeval_monomial, map_one, one_mul, symQF,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem LpolyF_isHomogeneous {p : MvPolynomial (Fin 9) K} {k : ℕ} (hp : p.IsHomogeneous k) :
    (LpolyF K p).IsHomogeneous k := by
  have := hp.aeval (fun g : Fin 9 => lpolF (adF K (yF4 g))) (fun g => lpolF_isHomogeneous _)
  rwa [one_mul] at this

theorem degree_eq_sum_nineF (e : Fin 9 →₀ ℕ) : (e.sum fun _ n => n) = ∑ k, e k :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem monoF_smul (e : Fin 9 →₀ ℕ) (c : K) :
    MvPolynomial.monomial e c = c • MvPolynomial.monomial e (1 : K) := by
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

theorem QuMF_monomial_mem [CharZero K] (lam : Fin 4 → K) (e : Fin 9 →₀ ℕ) :
    repF lam (QuMF K (MvPolynomial.monomial e 1)) vac
      ∈ Fle K DimF 0 ((e.sum fun _ n => n : ℕ) : ℤ) := by
  rw [QuMF_monomial, degree_eq_sum_nineF]
  push_cast
  exact (QuF_vac_top lam e).1

theorem QuMF_monomial_top [CharZero K] (lam : Fin 4 → K) (e : Fin 9 →₀ ℕ) :
    repF lam (QuMF K (MvPolynomial.monomial e 1)) vac
        - ftm (LpolyF K (MvPolynomial.monomial e 1)) 1
      ∈ Fle K DimF 0 (((e.sum fun _ n => n : ℕ) : ℤ) - 1) := by
  rw [QuMF_monomial, LpolyF_monomial, degree_eq_sum_nineF]
  push_cast
  exact (QuF_vac_top lam e).2

theorem repF_QuMF_eq_sum [CharZero K] (lam : Fin 4 → K) (p : MvPolynomial (Fin 9) K) :
    repF lam (QuMF K p) vac
      = ∑ e ∈ p.support, p.coeff e • repF lam (QuMF K (MvPolynomial.monomial e 1)) vac := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [monoF_smul, map_smul, map_smul, LinearMap.smul_apply]

/-- The quantisation of a polynomial of degree at most `k` has degree at most `k`. -/
theorem QuMF_mem_Fle [CharZero K] (lam : Fin 4 → K) (p : MvPolynomial (Fin 9) K) :
    repF lam (QuMF K p) vac ∈ Fle K DimF 0 (p.totalDegree : ℤ) := by
  rw [repF_QuMF_eq_sum]
  refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
  refine Fle_mono ?_ (QuMF_monomial_mem lam e)
  exact_mod_cast MvPolynomial.le_totalDegree he

/-- **The leading term of the quantisation.** For a polynomial of degree at most `k`, the vector
`QuMF p · vac` and the symbol of the homogeneous component of degree `k` of `p` differ by a vector
of degree at most `k - 1`. -/
theorem QuMF_top [CharZero K] (lam : Fin 4 → K) (k : ℕ) (p : MvPolynomial (Fin 9) K)
    (hp : p.totalDegree ≤ k) :
    repF lam (QuMF K p) vac - ftm (LpolyF K (MvPolynomial.homogeneousComponent k p)) 1
      ∈ Fle K DimF 0 ((k : ℤ) - 1) := by
  classical
  have e2 : ftm (LpolyF K (MvPolynomial.homogeneousComponent k p)) 1
      = ∑ e ∈ p.support, if e.degree = k then
          p.coeff e • ftm (LpolyF K (MvPolynomial.monomial e 1)) 1 else 0 := by
    rw [MvPolynomial.homogeneousComponent_apply, map_sum, ftmF4_sum_left, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [monoF_smul, map_smul, ftmF4_smul_left]
    · rfl
  rw [repF_QuMF_eq_sum, e2, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun e he => ?_
  have hle : (e.sum fun _ n => n) ≤ k := (MvPolynomial.le_totalDegree he).trans hp
  split_ifs with hd
  · rw [← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    have := QuMF_monomial_top (K := K) lam e
    have hd' : (e.sum fun _ n => n) = k := hd
    rwa [hd'] at this
  · rw [sub_zero]
    refine Submodule.smul_mem _ _ (Fle_mono ?_ (QuMF_monomial_mem lam e))
    have hd' : (e.sum fun _ n => n) ≠ k := hd
    have : (e.sum fun _ n => n) < k := lt_of_le_of_ne hle hd'
    omega

end OddSingularVector
