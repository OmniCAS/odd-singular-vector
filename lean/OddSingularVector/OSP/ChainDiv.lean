/-
The chain-sum vector divided by `2 l_t` for `osp(2M|2N)` and `β = δ_s + ε_t`.

Write `F_{I,J}(τ) = cpoly false λ p q I J` for the scalars of the chain sum along the line `λ + τ β`
(`OSP/ChainDeriv.lean`), and `l = l_t(λ) = λ_q + (N + M - 1 - q)`. Taylor expansion of `F` at
`τ = -l` (`Polynomial.divX`) gives `F(0) = F(-l) + l · (divX F)(-l)`, hence (`chainO_eq_Div`)

  `chainO λ = chainO (λ - l β) + l · ∑_{I,J} (divX F_{I,J})(-l) · F x₀ x₁ ⋯`.

The weight `λ - l β` lies on the hyperplane `l_t = 0`, where its chain-sum vector vanishes
(`chainO_plus_eq_zero_iff_D`). The root vectors of the chain sum act on the model independently of
the weight and the model map is injective in degree `-1`, so the vector of `chainO (λ - l β)` in the
Verma module of `λ` vanishes as well (`chainO_star_smul_Div`). The coefficients
`(divX F_{I,J})(-l(λ))` are polynomials in `λ`: `F_{I,J}` is the image of a polynomial over
`MvPolynomial (Idx N M) K` (`cpolyDiv`), and `-l(λ)` is the value of a polynomial (`eval_coefDiv`).
At `l = 0` the coefficient `(divX F)(0)` is the coefficient of `τ` of `F`, so the family is half of
`dchainO` there (`chainCoefO_one`).
-/
import OddSingularVector.OSP.ChainDeriv
import Mathlib.Algebra.MvPolynomial.Eval

namespace OddSingularVector

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Taylor expansion at a point -/

/-- `F(0) = F(-t) + t · (divX F)(-t)`. -/
theorem coeff_zero_eq_Div (F : Polynomial K) (t : K) :
    F.coeff 0 = F.eval (-t) + t * F.divX.eval (-t) := by
  have h := congrArg (Polynomial.eval (-t)) (Polynomial.divX_mul_X_add F)
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at h
  linear_combination h

/-- **The chain sum at `λ` is the chain sum at `λ - t β` plus `t` times a sum of the chain
monomials.** -/
theorem chainO_eq_Div (odd : Bool) (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (t : K) :
    chainO odd lam (some (true, q)) p
      = chainO odd (linePlus lam p q (-t)) (some (true, q)) p
        + t • ∑ I ∈ (rowsO odd N M (posO (some (true, q) : IdxO N M))).powerset,
            ∑ J ∈ (colsO p).powerset,
              (cpoly odd lam p q I J).divX.eval (-t) • chainMonoO K odd p q I J := by
  rw [← chainCoefO_zero, chainO_line odd lam hp hq (-t)]
  unfold chainCoefO
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [smul_smul, ← add_smul, ← coeff_zero_eq_Div]

/-! ### The chain sum at the point of the line on the hyperplane -/

theorem linePlus_q_Div (lam : Idx N M → K) {p q : Idx N M} (hq : N ≤ (q : ℕ))
    (hp : (p : ℕ) < N) (τ : K) : linePlus lam p q τ q = lam q + τ := by
  have hqp : ¬ q = p := fun e => by rw [e] at hq; omega
  show lam q + τ * ((if q = p then (1 : K) else 0) + (if q = q then 1 else 0)) = lam q + τ
  rw [ite_neg' hqp, ite_pos' rfl, zero_add, mul_one]

/-- **The chain-sum element of `λ - l β` kills the highest weight vector of `M(λ)`**, where
`l = λ_q + (N + M - 1 - q)`, so that `λ - l β` lies on the hyperplane `l_t = 0`. -/
theorem chainO_star_smul_Div [CharZero K] (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) (l : K)
    (hl : l = lam q + ((N : K) + (M : K) - 1 - ((q : ℕ) : K))) :
    chainO false (linePlus lam p q (-l)) (some (true, q)) p • hwvO false lam = 0 := by
  obtain ⟨lam', hlam'⟩ : ∃ lam' : Idx N M → K, lam' = linePlus lam p q (-l) := ⟨_, rfl⟩
  rw [← hlam']
  have hl' : lam' q + ((N : K) + (M : K) - 1 - ((q : ℕ) : K)) = 0 := by
    rw [hlam', linePlus_q_Div lam hq hp, hl]
    ring
  have hz := (chainO_plus_eq_zero_iff_D lam' hp hq (fun hN _ hm => wCas_top_D hN hm hq)).mpr hl'
  have hm0 : repO false lam' (chainO false lam' (some (true, q)) p) vac = 0 := by
    have h1 := congrArg (vermaOToModel false lam') hz
    rw [vermaOToModel_smul_hwvO, map_zero] at h1
    exact (toModelO false lam').injective (h1.trans (map_zero _).symm)
  rw [← chainCoefO_zero, repO_chainCoefO_indep false lam' lam' lam hp hq 0] at hm0
  rw [← chainCoefO_zero]
  refine inj_Zs false lam (le_refl _) (chainCoefO_smul_mem_Zs false lam' lam hp hq 0) ?_
  rw [vermaOToModel_smul_hwvO, hm0, map_zero]

/-! ### The coefficients are polynomials in `λ` -/

variable (K) in
/-- `ℓ(x)` for `osp(2M|2N)` as a polynomial in the coordinates of `λ`. -/
noncomputable def ellDiv : IdxO N M → MvPolynomial (Idx N M) K
  | some (false, a) =>
      MvPolynomial.X a + MvPolynomial.C ((N : K) + (M : K) - 1 - ((a : ℕ) : K))
  | some (true, a) =>
      -(MvPolynomial.X a + MvPolynomial.C ((N : K) + (M : K) - 1 - ((a : ℕ) : K)))
  | none => MvPolynomial.C (-(1 / 2))

theorem eval_ellDiv (lam : Idx N M → K) (x : IdxO N M) :
    MvPolynomial.eval lam (ellDiv K x) = ellO false lam x := by
  rcases x with _ | ⟨_ | _, a⟩ <;> simp [ellDiv, ellO]

variable (K) in
/-- The scalar `cpoly false λ p q I J` with `λ` replaced by the coordinates: a polynomial in `τ`
over the polynomials in the coordinates of `λ`. -/
noncomputable def cpolyDiv (p q : Idx N M) (I : Finset ℕ) (J : Finset (Idx N M)) :
    Polynomial (MvPolynomial (Idx N M) K) :=
  (∏ n ∈ rowsO false N M (posO (some (true, q) : IdxO N M)) \ I,
      (Polynomial.C (ellDiv K (some (true, q)) - ellDiv K (atO n))
        + Polynomial.C (MvPolynomial.C (if n = (q : ℕ) then (-2 : K) else -1)) * Polynomial.X))
    * ∏ k ∈ colsO p \ J,
      (Polynomial.C (MvPolynomial.X p - MvPolynomial.X k
          + MvPolynomial.C (((k : ℕ) : K) - ((p : ℕ) : K)))
        + Polynomial.C (MvPolynomial.C 1) * Polynomial.X)

theorem map_cpolyDiv (lam : Idx N M → K) (p q : Idx N M) (I : Finset ℕ)
    (J : Finset (Idx N M)) :
    (cpolyDiv K p q I J).map (MvPolynomial.eval lam) = cpoly false lam p q I J := by
  simp [cpolyDiv, cpoly, Polynomial.map_prod, eval_ellDiv]

theorem divX_map_Div {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (F : Polynomial R) :
    (F.map f).divX = F.divX.map f := by
  ext n
  rw [Polynomial.coeff_divX, Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_divX]

variable (K) in
/-- The coefficient `(divX F_{I,J})(-l)` as a polynomial in the coordinates of `λ`. -/
noncomputable def coefDiv (p q : Idx N M) (I : Finset ℕ) (J : Finset (Idx N M)) :
    MvPolynomial (Idx N M) K :=
  (cpolyDiv K p q I J).divX.eval (ellDiv K (some (true, q)))

theorem eval_coefDiv (lam : Idx N M → K) (p q : Idx N M) (I : Finset ℕ)
    (J : Finset (Idx N M)) :
    MvPolynomial.eval lam (coefDiv K p q I J)
      = (cpoly false lam p q I J).divX.eval
          (-(lam q + ((N : K) + (M : K) - 1 - ((q : ℕ) : K)))) := by
  have e : -(lam q + ((N : K) + (M : K) - 1 - ((q : ℕ) : K)))
      = MvPolynomial.eval lam (ellDiv K (some (true, q))) := by
    simp [ellDiv]
  rw [e, ← map_cpolyDiv lam p q I J, divX_map_Div, Polynomial.eval_map,
    Polynomial.eval₂_at_apply]
  rfl

/-! ### The family -/

/-- **The chain-sum vector divided by `2 l_t`** (`osp(2M|2N)`, `β = δ_s + ε_t`), over any field
of characteristic zero. -/
theorem chainO_plus_Div [CharZero K] (p q : Idx N M) (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) :
    ∃ (k : ℕ) (u : Fin k → UO K false N M) (P : Fin k → MvPolynomial (Idx N M) K),
      ∀ lam : Idx N M → K,
        chainO false lam (some (true, q)) p • hwvO false lam
            = algebraMap K (UO K false N M)
                (2 * (lam q + ((N : K) + (M : K) - 1 - ((q : ℕ) : K))))
              • ((∑ j, MvPolynomial.eval lam (P j) • u j) • hwvO false lam) ∧
          (∑ j, MvPolynomial.eval lam (P j) • u j) • hwvO false lam ≠ 0 ∧
          (lam q + ((N : K) + (M : K) - 1 - ((q : ℕ) : K)) = 0 →
            dchainO false lam p q • hwvO false lam
              = algebraMap K (UO K false N M) 2
                • ((∑ j, MvPolynomial.eval lam (P j) • u j) • hwvO false lam)) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Finset ℕ × Finset (Idx N M)),
      S = (rowsO false N M (posO (some (true, q) : IdxO N M))).powerset ×ˢ (colsO p).powerset :=
    ⟨_, rfl⟩
  refine ⟨S.card, fun j => chainMonoO K false p q (S.equivFin.symm j).1.1 (S.equivFin.symm j).1.2,
    fun j => MvPolynomial.C (1 / 2 : K) * coefDiv K p q (S.equivFin.symm j).1.1
      (S.equivFin.symm j).1.2, fun lam => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l : K, l = lam q + ((N : K) + (M : K) - 1 - ((q : ℕ) : K)) := ⟨_, rfl⟩
  rw [← hl]
  obtain ⟨W, hW⟩ : ∃ W : UO K false N M,
      W = ∑ I ∈ (rowsO false N M (posO (some (true, q) : IdxO N M))).powerset,
        ∑ J ∈ (colsO p).powerset,
          (cpoly false lam p q I J).divX.eval (-l) • chainMonoO K false p q I J := ⟨_, rfl⟩
  have hV : ∑ j : Fin S.card, MvPolynomial.eval lam (MvPolynomial.C (1 / 2 : K)
        * coefDiv K p q (S.equivFin.symm j).1.1 (S.equivFin.symm j).1.2)
          • chainMonoO K false p q (S.equivFin.symm j).1.1 (S.equivFin.symm j).1.2
      = (1 / 2 : K) • W := by
    rw [Fintype.sum_equiv S.equivFin.symm _
      (fun x : S => MvPolynomial.eval lam (MvPolynomial.C (1 / 2 : K) * coefDiv K p q x.1.1 x.1.2)
        • chainMonoO K false p q x.1.1 x.1.2) (fun _ => rfl),
      Finset.sum_coe_sort S (fun x => MvPolynomial.eval lam (MvPolynomial.C (1 / 2 : K)
        * coefDiv K p q x.1 x.2) • chainMonoO K false p q x.1 x.2),
      hS, Finset.sum_product, hW, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, eval_coefDiv, ← hl, smul_smul]
  rw [hV]
  have hU : chainO false lam (some (true, q)) p • hwvO false lam = l • (W • hwvO false lam) := by
    rw [chainO_eq_Div false lam hp hq l, add_smul, chainO_star_smul_Div lam hp hq l hl, zero_add,
      ← hW, smul_assoc]
  have hD : l = 0 → W = dchainO false lam p q := by
    intro hl0
    rw [hW, ← chainCoefO_one]
    unfold chainCoefO
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    rw [hl0, neg_zero, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]
  have hhalf : ((1 / 2 : K) • W) • hwvO false lam = (1 / 2 : K) • (W • hwvO false lam) :=
    smul_assoc _ _ _
  refine ⟨?_, ?_, fun hl0 => ?_⟩
  · rw [hU, hhalf, algebraMap_smul, smul_smul]
    congr 1
    ring
  · rw [hhalf]
    intro h0
    have hW0 : W • hwvO false lam = 0 :=
      (smul_eq_zero.mp h0).resolve_left (by norm_num)
    by_cases hl0 : l = 0
    · exact dchainO_ne_zero lam hp hq (by rw [← hD hl0]; exact hW0)
    · have hc : chainO false lam (some (true, q)) p • hwvO false lam = 0 := by
        rw [hU, hW0, smul_zero]
      exact hl0 (hl.trans ((chainO_plus_eq_zero_iff_D lam hp hq
        (fun hN _ hm => wCas_top_D hN hm hq)).mp hc))
  · rw [hhalf, algebraMap_smul, smul_smul, ← hD hl0]
    norm_num

end OddSingularVector
