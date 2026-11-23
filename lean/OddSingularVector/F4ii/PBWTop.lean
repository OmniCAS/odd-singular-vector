/-
Leading terms of the ordered monomials `QuFii K n` in the Fock model of `F(4)` for row (ii)
(`F4ii/Model.lean`), for the linear independence of `F4ii/PBWIndep.lean`. This follows `F4/PBWTop.lean`.

For a lowering generator `x` of row (ii), the matrix `adF K x` is strictly lower triangular in the positions
of row (ii), so `ThetaFii λ (adF K x) = Y_x + (degree ≤ 0)`, where `Y_x = ellFii (adF K x) =
∑ (adF x)_{wu} y(w, u)` is linear in the creation operators (`opLe_ThetaFii_sub_ellFii`, from
`opLe_rho_sub_y`). For an even `x` it is the multiplication by the linear polynomial `lpolFii (adF K x)`
(`ellFii_ftm`).

* `QuFii_vac_top`: `QuFii K n · vac` has degree `≤ |n| = ∑ n_k`, and its component of degree `|n|` is
  `∏_k lpolFii(adF (yFii k))^{n_k}`.
* `QuMFii`: the linear map from the polynomials in five variables to `UF4 K` sending the monomial with the
  exponents `n` to `QuFii K n`; `LpolyFii`, the symbol map (the variable `k` goes to
  `lpolFii (adF K (yFii k))`); `QuMFii_top`: the component of the top degree of `QuMFii p · vac` is the
  symbol of the top homogeneous component of `p`.
-/
import OddSingularVector.F4ii.PBWWord
import OddSingularVector.F4ii.Model

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K]

/-! ### The creation part of an operator -/

/-- The creation part of the operator of a matrix. -/
noncomputable def ellFii (X : Matrix GenF GenF K) : Op K DimFii 0 :=
  ∑ w, ∑ u, X w u • y ((posFii w, posFii u) : Var DimFii 0)

theorem opLe_ThetaFii (lam : Fin 4 → K) (X : Matrix GenF GenF K) :
    OpLe K DimFii 0 1 (ThetaFii lam X) := by
  rw [ThetaFii_apply]
  exact OpLe.sum _ fun w _ => OpLe.sum _ fun u _ =>
    (opLe_rho (LamFii lam) (posFii w) (posFii u)).smul _

theorem opLe_ellFii (X : Matrix GenF GenF K) : OpLe K DimFii 0 1 (ellFii X) :=
  OpLe.sum _ fun _ _ => OpLe.sum _ fun _ _ => (opLe_y _).smul _

/-- For a lowering generator, the operator and its creation part differ by an operator of degree
at most `0`. -/
theorem opLe_ThetaFii_sub_ellFii (lam : Fin 4 → K) {x : GenF} (hx : IsLowFii x) :
    OpLe K DimFii 0 0 (ThetaFii lam (adF K x) - ellFii (adF K x)) := by
  have e : ThetaFii lam (adF K x) - ellFii (adF K x)
      = ∑ w, ∑ u, adF K x w u • (rhoOpFii lam w u - y ((posFii w, posFii u) : Var DimFii 0)) := by
    rw [ThetaFii_apply, ellFii, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_sub]
  rw [e]
  refine OpLe.sum _ fun w _ => OpLe.sum _ fun u _ => ?_
  by_cases h : adF K x w u = 0
  · rw [h, zero_smul]
    exact opLe_zero 0
  · exact (opLe_rho_sub_y (LamFii lam) (adF_lowerFii hx h)).smul _

/-! ### Linear polynomials -/

theorem ftmFii_add_left (p q : MvPolynomial (BVar DimFii 0) K)
    (w : ExteriorAlgebra K (FVar DimFii 0 → K)) : ftm (p + q) w = ftm p w + ftm q w :=
  Fock.add_tmul p q w

theorem ftmFii_smul_left (c : K) (p : MvPolynomial (BVar DimFii 0) K)
    (w : ExteriorAlgebra K (FVar DimFii 0 → K)) : ftm (c • p) w = c • ftm p w :=
  Fock.smul_tmul c p w

theorem ftmFii_zero_left (w : ExteriorAlgebra K (FVar DimFii 0 → K)) :
    ftm (0 : MvPolynomial (BVar DimFii 0) K) w = 0 :=
  Fock.zero_tmul w

theorem ftmFii_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (BVar DimFii 0) K)
    (w : ExteriorAlgebra K (FVar DimFii 0 → K)) :
    ftm (∑ i ∈ s, f i) w = ∑ i ∈ s, ftm (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ftmFii_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ftmFii_add_left, ih]

variable (K) in
/-- The even variable `y(w, u)` (or `0` if it is odd). -/
noncomputable def xvFii (w u : GenF) : MvPolynomial (BVar DimFii 0) K :=
  if h : pv ((posFii w, posFii u) : Var DimFii 0) = false then MvPolynomial.X ⟨(posFii w, posFii u), h⟩
  else 0

/-- The linear polynomial of a matrix in the even variables. -/
noncomputable def lpolFii (X : Matrix GenF GenF K) : MvPolynomial (BVar DimFii 0) K :=
  ∑ w, ∑ u, X w u • xvFii K w u

/-- For an even matrix, the creation part is the multiplication by the linear polynomial. -/
theorem ellFii_ftm {X : Matrix GenF GenF K} (hX : ∀ w u, X w u ≠ 0 → pvFii w u = false)
    (p : MvPolynomial (BVar DimFii 0) K) (f : ExteriorAlgebra K (FVar DimFii 0 → K)) :
    ellFii X (ftm p f) = ftm (lpolFii X * p) f := by
  unfold ellFii lpolFii
  rw [LinearMap.sum_apply, Finset.sum_mul, ftmFii_sum_left]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [LinearMap.sum_apply, Finset.sum_mul, ftmFii_sum_left]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [LinearMap.smul_apply, smul_mul_assoc, ftmFii_smul_left]
  by_cases h : pv ((posFii w, posFii u) : Var DimFii 0) = false
  · rw [xvFii, dite_eq_left h, y_of_even h]
    rfl
  · have hx : X w u = 0 := by
      by_contra hne
      exact h (hX w u hne)
    rw [hx, zero_smul, zero_smul]

theorem xvFii_isHomogeneous (w u : GenF) : (xvFii K w u).IsHomogeneous 1 := by
  unfold xvFii
  split_ifs
  · exact MvPolynomial.isHomogeneous_X _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem lpolFii_isHomogeneous (X : Matrix GenF GenF K) : (lpolFii X).IsHomogeneous 1 := by
  unfold lpolFii
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun w _ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun u _ => ?_
  rw [MvPolynomial.smul_eq_C_mul]
  exact (xvFii_isHomogeneous w u).C_mul _

theorem adF_yFii_even (k : Fin 5) (w u : GenF) (h : adF K (yFii k) w u ≠ 0) : pvFii w u = false :=
  (adF_pvFii (yFii k) w u h).trans (gparF_yFii k)

/-! ### The leading terms of the ordered monomials -/

/-- One step: a lowering generator `yFii k` raises the degree by one, and multiplies the leading
term by `lpolFii (adF K (yFii k))`. -/
theorem top_stepFii (lam : Fin 4 → K) (k : Fin 5) {a : ℤ} {v : Fock K DimFii 0}
    {P : MvPolynomial (BVar DimFii 0) K} (hv : v ∈ Fle K DimFii 0 a)
    (hP : v - ftm P 1 ∈ Fle K DimFii 0 (a - 1)) :
    ThetaFii lam (adF K (yFii k)) v ∈ Fle K DimFii 0 (a + 1) ∧
      ThetaFii lam (adF K (yFii k)) v - ftm (lpolFii (adF K (yFii k)) * P) 1 ∈ Fle K DimFii 0 a := by
  refine ⟨opLe_ThetaFii lam _ _ _ hv, ?_⟩
  rw [← ellFii_ftm (adF_yFii_even k)]
  have e : ThetaFii lam (adF K (yFii k)) v - ellFii (adF K (yFii k)) (ftm P 1)
      = (ThetaFii lam (adF K (yFii k)) - ellFii (adF K (yFii k))) v
        + ellFii (adF K (yFii k)) (v - ftm P 1) := by
    rw [LinearMap.sub_apply, map_sub]
    abel
  rw [e]
  refine Submodule.add_mem _ ?_ ?_
  · have := opLe_ThetaFii_sub_ellFii lam (isLowFii_yFii k) _ _ hv
    rwa [add_zero] at this
  · have := opLe_ellFii (adF K (yFii k)) _ _ hP
    rwa [sub_add_cancel] at this

theorem top_powFii (lam : Fin 4 → K) (k : Fin 5) :
    ∀ (m : ℕ) {a : ℤ} {v : Fock K DimFii 0} {P : MvPolynomial (BVar DimFii 0) K},
      v ∈ Fle K DimFii 0 a → v - ftm P 1 ∈ Fle K DimFii 0 (a - 1) →
      (ThetaFii lam (adF K (yFii k)) ^ m) v ∈ Fle K DimFii 0 (a + m) ∧
        (ThetaFii lam (adF K (yFii k)) ^ m) v - ftm (lpolFii (adF K (yFii k)) ^ m * P) 1
          ∈ Fle K DimFii 0 (a + m - 1)
  | 0, a, v, P, hv, hP => by
    simp only [pow_zero, Module.End.one_apply, one_mul, Nat.cast_zero, add_zero]
    exact ⟨hv, hP⟩
  | m + 1, a, v, P, hv, hP => by
    obtain ⟨h1, h2⟩ := top_powFii lam k m hv hP
    obtain ⟨h3, h4⟩ := top_stepFii lam k h1 h2
    rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
    have e2 : (a + ((m + 1 : ℕ) : ℤ)) = a + m + 1 := by push_cast; ring
    rw [e2, add_sub_cancel_right]
    exact ⟨h3, h4⟩

/-- The symbol of `QuFii K n`. -/
noncomputable def symQFii (n : Fin 5 → ℕ) : MvPolynomial (BVar DimFii 0) K :=
  ∏ k, lpolFii (adF K (yFii k)) ^ n k

theorem repFii_QuFii_apply [CharZero K] (lam : Fin 4 → K) (n : Fin 5 → ℕ) (v : Fock K DimFii 0) :
    repFii lam (QuFii K n) v = (ThetaFii lam (adF K (yFii 0)) ^ n 0)
      ((ThetaFii lam (adF K (yFii 1)) ^ n 1) ((ThetaFii lam (adF K (yFii 2)) ^ n 2)
        ((ThetaFii lam (adF K (yFii 3)) ^ n 3) ((ThetaFii lam (adF K (yFii 4)) ^ n 4) v)))) := by
  simp only [QuFii, map_mul, map_pow, repFii_genF, Module.End.mul_apply]

/-- **The leading term of an ordered monomial**: `QuFii K n · vac` has degree at most `|n|`, and
differs from its symbol by a vector of degree at most `|n| - 1`. -/
theorem QuFii_vac_top [CharZero K] (lam : Fin 4 → K) (n : Fin 5 → ℕ) :
    repFii lam (QuFii K n) vac ∈ Fle K DimFii 0 (∑ k, (n k : ℤ)) ∧
      repFii lam (QuFii K n) vac - ftm (symQFii n) 1 ∈ Fle K DimFii 0 (∑ k, (n k : ℤ) - 1) := by
  have h0 : (vac : Fock K DimFii 0) ∈ Fle K DimFii 0 0 := vac_mem_Fle
  have h0' : (vac : Fock K DimFii 0) - ftm 1 1 ∈ Fle K DimFii 0 (0 - 1) := by
    rw [show (vac : Fock K DimFii 0) - ftm 1 1 = 0 from sub_self _]
    exact Submodule.zero_mem _
  obtain ⟨a4, b4⟩ := top_powFii lam 4 (n 4) h0 h0'
  obtain ⟨a3, b3⟩ := top_powFii lam 3 (n 3) a4 b4
  obtain ⟨a2, b2⟩ := top_powFii lam 2 (n 2) a3 b3
  obtain ⟨a1, b1⟩ := top_powFii lam 1 (n 1) a2 b2
  obtain ⟨a0, b0⟩ := top_powFii lam 0 (n 0) a1 b1
  have ed : (0 : ℤ) + (n 4 : ℤ) + (n 3 : ℤ) + (n 2 : ℤ) + (n 1 : ℤ) + (n 0 : ℤ)
      = ∑ k, (n k : ℤ) := by
    rw [Fin.sum_univ_five]
    ring
  have ep : lpolFii (adF K (yFii 0)) ^ n 0 * (lpolFii (adF K (yFii 1)) ^ n 1 *
      (lpolFii (adF K (yFii 2)) ^ n 2 * (lpolFii (adF K (yFii 3)) ^ n 3 *
        (lpolFii (adF K (yFii 4)) ^ n 4 * 1)))) = symQFii n := by
    rw [symQFii, Fin.prod_univ_five]
    ring
  rw [repFii_QuFii_apply, ← ed, ← ep]
  exact ⟨a0, b0⟩

/-! ### Quantisation -/

variable (K) in
/-- The quantisation map: the monomial with the exponents `e` goes to `QuFii K e`. -/
noncomputable def QuMFii : MvPolynomial (Fin 5) K →ₗ[K] UF4 K :=
  (MvPolynomial.basisMonomials (Fin 5) K).constr K (fun e => QuFii K e)

theorem QuMFii_monomial (e : Fin 5 →₀ ℕ) : QuMFii K (MvPolynomial.monomial e 1) = QuFii K e := by
  have h := (MvPolynomial.basisMonomials (Fin 5) K).constr_basis K (fun e => QuFii K e) e
  rwa [MvPolynomial.coe_basisMonomials] at h

variable (K) in
/-- The symbol map: the variable `k` goes to the linear polynomial of `yFii k`. -/
noncomputable def LpolyFii : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (BVar DimFii 0) K :=
  MvPolynomial.aeval (fun k => lpolFii (adF K (yFii k)))

theorem LpolyFii_monomial (e : Fin 5 →₀ ℕ) :
    LpolyFii K (MvPolynomial.monomial e 1) = symQFii e := by
  rw [LpolyFii, MvPolynomial.aeval_monomial, map_one, one_mul, symQFii,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem LpolyFii_isHomogeneous {p : MvPolynomial (Fin 5) K} {k : ℕ} (hp : p.IsHomogeneous k) :
    (LpolyFii K p).IsHomogeneous k := by
  have := hp.aeval (fun g : Fin 5 => lpolFii (adF K (yFii g))) (fun g => lpolFii_isHomogeneous _)
  rwa [one_mul] at this

theorem degree_eq_sum_fiveFii (e : Fin 5 →₀ ℕ) : (e.sum fun _ n => n) = ∑ k, e k :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem monoFii_smul (e : Fin 5 →₀ ℕ) (c : K) :
    MvPolynomial.monomial e c = c • MvPolynomial.monomial e (1 : K) := by
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

theorem QuMFii_monomial_mem [CharZero K] (lam : Fin 4 → K) (e : Fin 5 →₀ ℕ) :
    repFii lam (QuMFii K (MvPolynomial.monomial e 1)) vac
      ∈ Fle K DimFii 0 ((e.sum fun _ n => n : ℕ) : ℤ) := by
  rw [QuMFii_monomial, degree_eq_sum_fiveFii]
  push_cast
  exact (QuFii_vac_top lam e).1

theorem QuMFii_monomial_top [CharZero K] (lam : Fin 4 → K) (e : Fin 5 →₀ ℕ) :
    repFii lam (QuMFii K (MvPolynomial.monomial e 1)) vac
        - ftm (LpolyFii K (MvPolynomial.monomial e 1)) 1
      ∈ Fle K DimFii 0 (((e.sum fun _ n => n : ℕ) : ℤ) - 1) := by
  rw [QuMFii_monomial, LpolyFii_monomial, degree_eq_sum_fiveFii]
  push_cast
  exact (QuFii_vac_top lam e).2

theorem repFii_QuMFii_eq_sum [CharZero K] (lam : Fin 4 → K) (p : MvPolynomial (Fin 5) K) :
    repFii lam (QuMFii K p) vac
      = ∑ e ∈ p.support, p.coeff e • repFii lam (QuMFii K (MvPolynomial.monomial e 1)) vac := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [monoFii_smul, map_smul, map_smul, LinearMap.smul_apply]

/-- The quantisation of a polynomial of degree at most `k` has degree at most `k`. -/
theorem QuMFii_mem_Fle [CharZero K] (lam : Fin 4 → K) (p : MvPolynomial (Fin 5) K) :
    repFii lam (QuMFii K p) vac ∈ Fle K DimFii 0 (p.totalDegree : ℤ) := by
  rw [repFii_QuMFii_eq_sum]
  refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
  refine Fle_mono ?_ (QuMFii_monomial_mem lam e)
  exact_mod_cast MvPolynomial.le_totalDegree he

/-- **The leading term of the quantisation.** For a polynomial of degree at most `k`, the vector
`QuMFii p · vac` and the symbol of the homogeneous component of degree `k` of `p` differ by a vector
of degree at most `k - 1`. -/
theorem QuMFii_top [CharZero K] (lam : Fin 4 → K) (k : ℕ) (p : MvPolynomial (Fin 5) K)
    (hp : p.totalDegree ≤ k) :
    repFii lam (QuMFii K p) vac - ftm (LpolyFii K (MvPolynomial.homogeneousComponent k p)) 1
      ∈ Fle K DimFii 0 ((k : ℤ) - 1) := by
  classical
  have e2 : ftm (LpolyFii K (MvPolynomial.homogeneousComponent k p)) 1
      = ∑ e ∈ p.support, if e.degree = k then
          p.coeff e • ftm (LpolyFii K (MvPolynomial.monomial e 1)) 1 else 0 := by
    rw [MvPolynomial.homogeneousComponent_apply, map_sum, ftmFii_sum_left, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [monoFii_smul, map_smul, ftmFii_smul_left]
    · rfl
  rw [repFii_QuMFii_eq_sum, e2, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun e he => ?_
  have hle : (e.sum fun _ n => n) ≤ k := (MvPolynomial.le_totalDegree he).trans hp
  split_ifs with hd
  · rw [← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    have := QuMFii_monomial_top (K := K) lam e
    have hd' : (e.sum fun _ n => n) = k := hd
    rwa [hd'] at this
  · rw [sub_zero]
    refine Submodule.smul_mem _ _ (Fle_mono ?_ (QuMFii_monomial_mem lam e))
    have hd' : (e.sum fun _ n => n) ≠ k := hd
    have : (e.sum fun _ n => n) < k := lt_of_le_of_ne hle hd'
    omega

end OddSingularVector
