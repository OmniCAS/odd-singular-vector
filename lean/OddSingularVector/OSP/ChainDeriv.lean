/-
The derivative of the chain-sum formula on the hyperplane where the chain-sum vector vanishes.

For `osp(2M|2N)` and `β = δ_s + ε_t` the chain-sum vector vanishes exactly on `l_t = 0`
(`OSP/ChainZero.lean`). Along the line `λ + τ β`, which stays in the hyperplane
`2 (λ + ρ, β) = (β, β)`, the chain-sum element is a polynomial in `τ` with coefficients in the
enveloping algebra (`chainO_line_sum`); its coefficient of `τ` is `dchainO` of
`Defs/OSPChainDeriv.lean` (`chainCoefO_one`). The lowering generators act on the model
independently of the weight, and the other generators depend affinely on it, so that the
equations "weight `λ - β`" and "annihilated by `n⁺`" for the chain-sum vectors along the line can
be differentiated at `τ = 0` (`line_deriv`); where the chain-sum vector vanishes they become the
same equations for the vector of `dchainO` (`dchainO_spec`). The top term of the candidate is a
non-zero constant times `l_t`, so the vector of `dchainO` is never zero (`dchainO_ne_zero`), and
it spans (`dchainO_unique`).
-/
import OddSingularVector.OSP.ChainZero
import OddSingularVector.OSP.ChainTopD
import OddSingularVector.Defs.OSPChainDeriv

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Polynomials in `τ` with vector coefficients -/

/-- A polynomial in `τ` with vector coefficients that vanishes for every `τ` has zero
coefficients. -/
theorem line_coeff_zero {V : Type*} [AddCommGroup V] [Module K V] [Infinite K] (n : ℕ)
    (v : ℕ → V) (h : ∀ τ : K, ∑ k ∈ range n, τ ^ k • v k = 0) : ∀ k < n, v k = 0 := by
  intro k hk
  refine (Module.forall_dual_apply_eq_zero_iff K (v k)).mp fun φ => ?_
  have hP : (∑ j ∈ range n, Polynomial.monomial j (φ (v j)) : Polynomial K) = 0 := by
    refine Polynomial.funext fun τ => ?_
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero]
    have h1 := congrArg φ (h τ)
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_monomial, map_smul, smul_eq_mul, mul_comm]
  have hc := congrArg (fun P : Polynomial K => P.coeff k) hP
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hk] using hc

/-- If the values of a polynomial in `τ` with vector coefficients lie in a submodule, so do its
coefficients. -/
theorem line_coeff_mem {V : Type*} [AddCommGroup V] [Module K V] [Infinite K]
    (G : Submodule K V) (n : ℕ) (v : ℕ → V)
    (h : ∀ τ : K, ∑ k ∈ range n, τ ^ k • v k ∈ G) : ∀ k < n, v k ∈ G := by
  intro k hk
  have h0 : ∀ τ : K, ∑ j ∈ range n, τ ^ j • (G.mkQ (v j) : V ⧸ G) = 0 := by
    intro τ
    have e : ∑ j ∈ range n, τ ^ j • (G.mkQ (v j) : V ⧸ G)
        = G.mkQ (∑ j ∈ range n, τ ^ j • v j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
    rw [e]
    exact (Submodule.Quotient.mk_eq_zero G).mpr (h τ)
  have h1 := line_coeff_zero (K := K) n (fun j => (G.mkQ (v j) : V ⧸ G)) h0 k hk
  exact (Submodule.Quotient.mk_eq_zero G).mp h1

/-- The coefficient of `τ` of a polynomial congruent to `t₀ + τ t₁` modulo a submodule. -/
theorem line_coeff_one_mem {V : Type*} [AddCommGroup V] [Module K V] [Infinite K]
    (G : Submodule K V) (n : ℕ) (m : ℕ → V) (t₀ t₁ : V)
    (h : ∀ τ : K, ∑ k ∈ range (n + 2), τ ^ k • m k - (t₀ + τ • t₁) ∈ G) : m 1 - t₁ ∈ G := by
  have key := line_coeff_mem G (n + 2)
    (fun k => m k - (if k = 0 then t₀ else if k = 1 then t₁ else 0)) (fun τ => by
      have e : ∑ k ∈ range (n + 2),
            τ ^ k • (m k - (if k = 0 then t₀ else if k = 1 then t₁ else 0))
          = ∑ k ∈ range (n + 2), τ ^ k • m k - (t₀ + τ • t₁) := by
        simp only [smul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have z : ∑ k ∈ range n, τ ^ (k + 1 + 1)
            • (if k + 1 + 1 = 0 then t₀ else if k + 1 + 1 = 1 then t₁ else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            rw [ite_neg' (by omega), ite_neg' (by omega), smul_zero]
        rw [z, zero_add, ite_neg' (by omega), ite_pos' rfl, ite_pos' rfl, pow_zero, one_smul,
          zero_add, pow_one, add_comm]
      rw [e]
      exact h τ) 1 (by omega)
  have e1 : (if (1 : ℕ) = 0 then t₀ else if (1 : ℕ) = 1 then t₁ else 0) = t₁ := by
    rw [ite_neg' (by omega), ite_pos' rfl]
  rw [e1] at key
  exact key

/-- **The derivative at `τ = 0` of an equation `(S₀ + τ S₁) w(τ) = 0`**, for a polynomial
`w(τ) = ∑ τ^k m_k`: `S₀ m₁ + S₁ m₀ = 0`. -/
theorem line_deriv {V : Type*} [AddCommGroup V] [Module K V] [Infinite K] (n : ℕ)
    (m : ℕ → V) (S₀ S₁ : Module.End K V)
    (h : ∀ τ : K, (S₀ + τ • S₁) (∑ k ∈ range (n + 2), τ ^ k • m k) = 0) :
    S₀ (m 1) + S₁ (m 0) = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K _).mp fun φ => ?_
  have hP : (∑ j ∈ range (n + 2), Polynomial.monomial j (φ (S₀ (m j)))
      + Polynomial.X * ∑ j ∈ range (n + 2), Polynomial.monomial j (φ (S₁ (m j)))
        : Polynomial K) = 0 := by
    refine Polynomial.funext fun τ => ?_
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum,
      Polynomial.eval_finsetSum, Polynomial.eval_zero]
    have h1 := congrArg φ (h τ)
    rw [LinearMap.add_apply, LinearMap.smul_apply, map_sum, map_sum, map_add, map_smul, map_sum,
      map_sum, map_zero] at h1
    rw [← h1, smul_eq_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_monomial, map_smul, map_smul, smul_eq_mul, mul_comm]
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_monomial, map_smul, map_smul, smul_eq_mul, mul_comm]
  have hc := congrArg (fun P : Polynomial K => P.coeff 1) hP
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_X_mul] using hc

/-- The derivative of an eigenvector equation along a line, at a point where the vector
vanishes. -/
theorem line_deriv_eigen {V : Type*} [AddCommGroup V] [Module K V] [Infinite K] (n : ℕ)
    (m : ℕ → V) (T₀ T₁ : Module.End K V) (c₀ c₁ : K)
    (h : ∀ τ : K, (T₀ + τ • T₁) (∑ k ∈ range (n + 2), τ ^ k • m k)
      = (c₀ + τ * c₁) • ∑ k ∈ range (n + 2), τ ^ k • m k)
    (h0 : m 0 = 0) : T₀ (m 1) = c₀ • m 1 := by
  have key := line_deriv n m (T₀ - c₀ • 1) (T₁ - c₁ • 1) (fun τ => by
    have e : (T₀ - c₀ • 1 + τ • (T₁ - c₁ • 1) : Module.End K V)
        = (T₀ + τ • T₁) - (c₀ + τ * c₁) • 1 := by
      rw [smul_sub, smul_smul, add_smul]
      abel
    rw [e, LinearMap.sub_apply, h τ, LinearMap.smul_apply, Module.End.one_apply, sub_self])
  rw [h0, map_zero, add_zero, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply] at key
  exact sub_eq_zero.mp key

/-! ### Products of affine polynomials -/

theorem eval_prod_affine {ι : Type*} (s : Finset ι) (a d : ι → K) (τ : K) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (d i) * Polynomial.X)).eval τ
      = ∏ i ∈ s, (a i + d i * τ) := by
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
    Polynomial.eval_X]

theorem coeff_zero_prod_affine {ι : Type*} (s : Finset ι) (a d : ι → K) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (d i) * Polynomial.X)).coeff 0
      = ∏ i ∈ s, a i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_prod_affine]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_zero, add_zero]

/-- The coefficient of `X` of a product of affine polynomials (the product rule). -/
theorem coeff_one_prod_affine {ι : Type*} [DecidableEq ι] (s : Finset ι) (a d : ι → K) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (d i) * Polynomial.X)).coeff 1
      = ∑ y ∈ s, d y * ∏ i ∈ s.erase y, a i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one, ite_neg' (by omega)]
  | insert x s hx ih =>
    have c0 : (Polynomial.C (a x) + Polynomial.C (d x) * Polynomial.X : Polynomial K).coeff 0
        = a x := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_zero, mul_zero, add_zero]
    have c1 : (Polynomial.C (a x) + Polynomial.C (d x) * Polynomial.X : Polynomial K).coeff 1
        = d x := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C, ite_neg' (by omega), zero_add]
    rw [Finset.prod_insert hx, Polynomial.mul_coeff_one, c0, c1, ih, coeff_zero_prod_affine,
      Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyx : x ≠ y := fun e => hx (e ▸ hy)
    rw [Finset.erase_insert_of_ne hyx,
      Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
    ring

/-! ### The scalars of the chain sum along the line `λ + τ (δ_s + ε_t)` -/

theorem ellO_line_i0 (odd : Bool) (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (τ : K) :
    ellO odd (linePlus lam p q τ) (some (true, q)) = ellO odd lam (some (true, q)) - τ := by
  have hqp : ¬ q = p := fun e => by rw [e] at hq; omega
  show -(lam q + τ * ((if q = p then (1 : K) else 0) + (if q = q then 1 else 0))
      + ((N : K) + (M : K) - 1 - ((q : ℕ) : K) + (if odd then 1 / 2 else 0)))
    = -(lam q + ((N : K) + (M : K) - 1 - ((q : ℕ) : K) + (if odd then 1 / 2 else 0))) - τ
  rw [ite_neg' hqp, ite_pos' rfl]
  ring

theorem ellO_line_row (odd : Bool) (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (τ : K) {n : ℕ}
    (hn : n ∈ rowsO odd N M (posO (some (true, q) : IdxO N M))) :
    ellO odd (linePlus lam p q τ) (atO n)
      = ellO odd lam (atO n) + τ * (if n = (q : ℕ) then 1 else 0) := by
  have hql := q.isLt
  unfold rowsO at hn
  obtain ⟨h1, -⟩ := Finset.mem_filter.mp hn
  obtain ⟨hN, hlt⟩ := Finset.mem_Ico.mp h1
  have hlt' : n < 2 * (N + M) - (q : ℕ) := hlt
  by_cases c1 : n < N + M
  · have e : (atO n : IdxO N M) = some (false, ⟨n, c1⟩) := by
      unfold atO
      rw [dite_pos' c1]
    have hnp : ¬ (⟨n, c1⟩ : Idx N M) = p := fun e' => by
      have := congrArg Fin.val e'
      simp only at this
      omega
    rw [e]
    show lam ⟨n, c1⟩ + τ * ((if (⟨n, c1⟩ : Idx N M) = p then (1 : K) else 0)
          + (if (⟨n, c1⟩ : Idx N M) = q then 1 else 0))
        + ((N : K) + (M : K) - 1 - ((n : ℕ) : K) + (if odd then 1 / 2 else 0))
      = lam ⟨n, c1⟩ + ((N : K) + (M : K) - 1 - ((n : ℕ) : K) + (if odd then 1 / 2 else 0))
        + τ * (if n = (q : ℕ) then 1 else 0)
    rw [ite_neg' hnp]
    by_cases c2 : n = (q : ℕ)
    · have hnq : (⟨n, c1⟩ : Idx N M) = q := Fin.ext c2
      rw [ite_pos' hnq, ite_pos' c2]
      ring
    · have hnq : ¬ (⟨n, c1⟩ : Idx N M) = q := fun e' => c2 (congrArg Fin.val e')
      rw [ite_neg' hnq, ite_neg' c2]
      ring
  · have c2 : ¬ n = (q : ℕ) := by omega
    rw [ite_neg' c2, mul_zero, add_zero]
    by_cases c3 : 2 * (N + M) - n < N + M
    · have e : (atO n : IdxO N M) = some (true, ⟨2 * (N + M) - n, c3⟩) := by
        unfold atO
        rw [dite_neg' c1, dite_pos' c3]
      have hap : ¬ (⟨2 * (N + M) - n, c3⟩ : Idx N M) = p := fun e' => by
        have := congrArg Fin.val e'
        simp only at this
        omega
      have haq : ¬ (⟨2 * (N + M) - n, c3⟩ : Idx N M) = q := fun e' => by
        have := congrArg Fin.val e'
        simp only at this
        omega
      rw [e]
      show -(lam ⟨2 * (N + M) - n, c3⟩
            + τ * ((if (⟨2 * (N + M) - n, c3⟩ : Idx N M) = p then (1 : K) else 0)
              + (if (⟨2 * (N + M) - n, c3⟩ : Idx N M) = q then 1 else 0))
          + ((N : K) + (M : K) - 1 - ((2 * (N + M) - n : ℕ) : K) + (if odd then 1 / 2 else 0)))
        = -(lam ⟨2 * (N + M) - n, c3⟩
          + ((N : K) + (M : K) - 1 - ((2 * (N + M) - n : ℕ) : K) + (if odd then 1 / 2 else 0)))
      rw [ite_neg' hap, ite_neg' haq, add_zero, mul_zero, add_zero]
    · have e : (atO n : IdxO N M) = none := by
        unfold atO
        rw [dite_neg' c1, dite_neg' c3]
      rw [e]
      rfl

/-- The scalar `A(x)` along the line. -/
theorem scalarA_line (odd : Bool) (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (τ : K) {n : ℕ}
    (hn : n ∈ rowsO odd N M (posO (some (true, q) : IdxO N M))) :
    ellO odd (linePlus lam p q τ) (some (true, q)) - ellO odd (linePlus lam p q τ) (atO n)
      = (ellO odd lam (some (true, q)) - ellO odd lam (atO n))
        + (if n = (q : ℕ) then (-2 : K) else -1) * τ := by
  rw [ellO_line_i0 odd lam hp hq, ellO_line_row odd lam hp hq τ hn]
  by_cases c : n = (q : ℕ)
  · rw [ite_pos' c, ite_pos' c]
    ring
  · rw [ite_neg' c, ite_neg' c]
    ring

/-- The scalar `B(k)` along the line. -/
theorem scalarB_line (lam : Idx N M → K) {p q : Idx N M} (hq : N ≤ (q : ℕ)) (τ : K)
    {k : Idx N M} (hk : k ∈ colsO p) :
    linePlus lam p q τ p - linePlus lam p q τ k + (((k : ℕ) : K) - ((p : ℕ) : K))
      = (lam p - lam k + (((k : ℕ) : K) - ((p : ℕ) : K))) + 1 * τ := by
  obtain ⟨-, hpk, hkN⟩ := Finset.mem_filter.mp hk
  have hpq : ¬ p = q := fun e => by
    rw [e] at hpk
    have := Fin.lt_def.mp hpk
    omega
  have hkp : ¬ k = p := fun e => by rw [e] at hpk; exact lt_irrefl _ hpk
  have hkq : ¬ k = q := fun e => by rw [e] at hkN; omega
  show lam p + τ * ((if p = p then (1 : K) else 0) + (if p = q then 1 else 0))
      - (lam k + τ * ((if k = p then (1 : K) else 0) + (if k = q then 1 else 0)))
      + (((k : ℕ) : K) - ((p : ℕ) : K))
    = (lam p - lam k + (((k : ℕ) : K) - ((p : ℕ) : K))) + 1 * τ
  rw [ite_pos' rfl, ite_neg' hpq, ite_neg' hkp, ite_neg' hkq]
  ring

/-! ### The chain sum along the line is a polynomial in `τ` -/

variable (K) in
/-- The product of root vectors of the chain-sum formula attached to a pair of subsets. -/
def chainMonoO (odd : Bool) (p q : Idx N M) (I : Finset ℕ) (J : Finset (Idx N M)) :
    UO K odd N M :=
  chainDownO K odd (posO (some (true, q) : IdxO N M) :: I.sort (· ≥ ·))
    * chainUpO K odd (p :: J.sort (· ≤ ·))
    * FO K odd (atO ((I.sort (· ≥ ·)).getLastD (posO (some (true, q) : IdxO N M))))
        (some (false, (J.sort (· ≤ ·)).getLastD p))

/-- The scalar of a pair of subsets along the line, as a polynomial in `τ`. -/
noncomputable def cpoly (odd : Bool) (lam : Idx N M → K) (p q : Idx N M) (I : Finset ℕ)
    (J : Finset (Idx N M)) : Polynomial K :=
  (∏ n ∈ rowsO odd N M (posO (some (true, q) : IdxO N M)) \ I,
      (Polynomial.C (ellO odd lam (some (true, q)) - ellO odd lam (atO n))
        + Polynomial.C (if n = (q : ℕ) then (-2 : K) else -1) * Polynomial.X))
    * ∏ k ∈ colsO p \ J,
      (Polynomial.C (lam p - lam k + (((k : ℕ) : K) - ((p : ℕ) : K)))
        + Polynomial.C 1 * Polynomial.X)

/-- The coefficient of `τ^k` of the chain sum along the line. -/
noncomputable def chainCoefO (odd : Bool) (lam : Idx N M → K) (p q : Idx N M) (k : ℕ) :
    UO K odd N M :=
  ∑ I ∈ (rowsO odd N M (posO (some (true, q) : IdxO N M))).powerset,
    ∑ J ∈ (colsO p).powerset, (cpoly odd lam p q I J).coeff k • chainMonoO K odd p q I J

theorem chainO_line (odd : Bool) (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (τ : K) :
    chainO odd (linePlus lam p q τ) (some (true, q)) p
      = ∑ I ∈ (rowsO odd N M (posO (some (true, q) : IdxO N M))).powerset,
          ∑ J ∈ (colsO p).powerset,
            (cpoly odd lam p q I J).eval τ • chainMonoO K odd p q I J := by
  unfold chainO
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  unfold cpoly chainMonoO
  rw [Polynomial.eval_mul, eval_prod_affine, eval_prod_affine]
  congr 2
  · exact Finset.prod_congr rfl fun n hn =>
      scalarA_line odd lam hp hq τ (Finset.mem_sdiff.mp hn).1
  · exact Finset.prod_congr rfl fun k hk => scalarB_line lam hq τ (Finset.mem_sdiff.mp hk).1

/-- The constant term is the chain sum. -/
theorem chainCoefO_zero (odd : Bool) (lam : Idx N M → K) (p q : Idx N M) :
    chainCoefO odd lam p q 0 = chainO odd lam (some (true, q)) p := by
  unfold chainCoefO chainO
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  unfold cpoly chainMonoO
  rw [Polynomial.mul_coeff_zero, coeff_zero_prod_affine, coeff_zero_prod_affine]

/-- **The coefficient of `τ` is `dchainO`.** -/
theorem chainCoefO_one (odd : Bool) (lam : Idx N M → K) (p q : Idx N M) :
    chainCoefO odd lam p q 1 = dchainO odd lam p q := by
  classical
  unfold chainCoefO dchainO
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  unfold cpoly chainMonoO
  rw [Polynomial.mul_coeff_one, coeff_zero_prod_affine, coeff_zero_prod_affine,
    coeff_one_prod_affine, coeff_one_prod_affine, add_comm]
  congr 3
  exact Finset.sum_congr rfl fun l _ => one_mul _

/-- **The chain sum along the line is a polynomial in `τ`** with the coefficients `chainCoefO`. -/
theorem chainO_line_sum (odd : Bool) (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) :
    ∃ n : ℕ, ∀ τ : K, chainO odd (linePlus lam p q τ) (some (true, q)) p
      = ∑ k ∈ range (n + 2), τ ^ k • chainCoefO odd lam p q k := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ,
      n = ∑ I ∈ (rowsO odd N M (posO (some (true, q) : IdxO N M))).powerset,
        ∑ J ∈ (colsO p).powerset, (cpoly odd lam p q I J).natDegree := ⟨_, rfl⟩
  refine ⟨n, fun τ => ?_⟩
  have hdeg : ∀ I ∈ (rowsO odd N M (posO (some (true, q) : IdxO N M))).powerset,
      ∀ J ∈ (colsO p).powerset, (cpoly odd lam p q I J).natDegree < n + 2 := by
    intro I hI J hJ
    have h1 := Finset.single_le_sum (f := fun J => (cpoly odd lam p q I J).natDegree)
      (fun _ _ => Nat.zero_le _) hJ
    have h2 := Finset.single_le_sum
      (f := fun I => ∑ J ∈ (colsO p).powerset, (cpoly odd lam p q I J).natDegree)
      (fun _ _ => Nat.zero_le _) hI
    have h1' : (cpoly odd lam p q I J).natDegree
        ≤ ∑ J ∈ (colsO p).powerset, (cpoly odd lam p q I J).natDegree := h1
    have h2' : ∑ J ∈ (colsO p).powerset, (cpoly odd lam p q I J).natDegree ≤ n := by
      rw [hn]
      exact h2
    omega
  rw [chainO_line odd lam hp hq]
  unfold chainCoefO
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (β := UO K odd N M) (s := range (n + 2))]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [Finset.sum_comm (β := UO K odd N M) (s := range (n + 2))]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Polynomial.eval_eq_sum_range' (hdeg I hI J hJ) τ, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, mul_comm]

/-- The polynomial expansion with the first two terms written out: **`dchainO` is the derivative
of the chain sum along the line.** -/
theorem dchainO_derivative (odd : Bool) (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) :
    ∃ (n : ℕ) (c : ℕ → UO K odd N M), ∀ τ : K,
      chainO odd (linePlus lam p q τ) (some (true, q)) p
        = chainO odd lam (some (true, q)) p + τ • dchainO odd lam p q
          + ∑ k ∈ range n, τ ^ (k + 2) • c k := by
  obtain ⟨n, hn⟩ := chainO_line_sum odd lam hp hq
  refine ⟨n, fun k => chainCoefO odd lam p q (k + 2), fun τ => ?_⟩
  rw [hn τ, Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, one_smul, zero_add,
    pow_one, chainCoefO_zero, chainCoefO_one]
  have e : ∑ k ∈ range n, τ ^ (k + 1 + 1) • chainCoefO odd lam p q (k + 1 + 1)
      = ∑ k ∈ range n, τ ^ (k + 2) • chainCoefO odd lam p q (k + 2) := rfl
  rw [e]
  abel

/-! ### The monomials act on the model independently of the weight -/

/-- The sets of a pair of chains. -/
theorem chain_sets (odd : Bool) {p q : Idx N M} (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ))
    {I : Finset ℕ} (hI : I ∈ (rowsO odd N M (posO (some (true, q) : IdxO N M))).powerset)
    {J : Finset (Idx N M)} (hJ : J ∈ (colsO p).powerset) :
    posO (some (true, q) : IdxO N M) ∈ SeN odd N M
      ∧ (∀ x ∈ I.sort (· ≥ ·), x ∈ SeN odd N M)
      ∧ List.Pairwise (· > ·) (posO (some (true, q) : IdxO N M) :: I.sort (· ≥ ·))
      ∧ (∀ k ∈ J.sort (· ≤ ·), (k : ℕ) < N)
      ∧ List.Pairwise (· < ·) (p :: J.sort (· ≤ ·))
      ∧ (atO ((I.sort (· ≥ ·)).getLastD (posO (some (true, q) : IdxO N M))) : IdxO N M) ∈ Se odd
      ∧ (((J.sort (· ≤ ·)).getLastD p : Idx N M) : ℕ) < N := by
  have hi : (some (true, q) : IdxO N M) ∈ Se odd := q_mem_Se odd true hq
  have hn₀ : posO (some (true, q) : IdxO N M) ∈ SeN odd N M := posO_mem_SeN hi
  have hIR : ∀ x ∈ I.sort (· ≥ ·),
      x ∈ (SeN odd N M).filter (· < posO (some (true, q) : IdxO N M)) := by
    intro x hx
    have h1 := Finset.mem_powerset.mp hI ((Finset.mem_sort _).mp hx)
    rwa [rowsO_eq hi] at h1
  have hIS : ∀ x ∈ I.sort (· ≥ ·), x ∈ SeN odd N M :=
    fun x hx => (Finset.mem_filter.mp (hIR x hx)).1
  have hJC : ∀ k ∈ J.sort (· ≤ ·), k ∈ colsO p :=
    fun k hk => Finset.mem_powerset.mp hJ ((Finset.mem_sort _).mp hk)
  have hJS : ∀ k ∈ J.sort (· ≤ ·), (k : ℕ) < N :=
    fun k hk => (Finset.mem_filter.mp (hJC k hk)).2.2
  refine ⟨hn₀, hIS, ?_, hJS, ?_,
    atO_mem_Se (getLastD_ind (fun n => n ∈ SeN odd N M) _ _ hn₀ hIS),
    getLastD_ind (fun k : Idx N M => (k : ℕ) < N) _ _ hp hJS⟩
  · refine List.pairwise_cons.mpr ⟨fun x hx => (Finset.mem_filter.mp (hIR x hx)).2, ?_⟩
    have h1 : List.Pairwise (· ≥ ·) (I.sort (· ≥ ·)) := Finset.pairwise_sort _ _
    have h2 : List.Pairwise (· ≠ ·) (I.sort (· ≥ ·)) := Finset.sort_nodup _ _
    exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2.symm
  · refine List.pairwise_cons.mpr ⟨fun k hk => (Finset.mem_filter.mp (hJC k hk)).2.1, ?_⟩
    have h1 : List.Pairwise (· ≤ ·) (J.sort (· ≤ ·)) := Finset.pairwise_sort _ _
    have h2 : List.Pairwise (· ≠ ·) (J.sort (· ≤ ·)) := Finset.sort_nodup _ _
    exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2

theorem repO_chainDownO_indep (odd : Bool) (lam lam' : Idx N M → K) :
    ∀ (l : List ℕ) (n : ℕ), n ∈ SeN odd N M → (∀ x ∈ l, x ∈ SeN odd N M) →
      List.Pairwise (· > ·) (n :: l) →
      repO odd lam (chainDownO K odd (n :: l)) = repO odd lam' (chainDownO K odd (n :: l))
  | [], n, _, _, _ => by
    show repO odd lam 1 = repO odd lam' 1
    rw [map_one, map_one]
  | x :: xs, n, hn, hl, hch => by
    have hx := hl x List.mem_cons_self
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hch
    have hlt : x < n := h1 x List.mem_cons_self
    have ih := repO_chainDownO_indep odd lam lam' xs x hx
      (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h2
    have hz : odd = false → (atO n : IdxO N M) ≠ none ∧ (atO x : IdxO N M) ≠ none :=
      fun ho => ⟨Se_ne_none (atO_mem_Se hn) ho, Se_ne_none (atO_mem_Se hx) ho⟩
    show repO odd lam (FO K odd (atO n) (atO x) * chainDownO K odd (x :: xs))
      = repO odd lam' (FO K odd (atO n) (atO x) * chainDownO K odd (x :: xs))
    rw [map_mul, map_mul, ih, repO_FO odd lam _ _ hz, repO_FO odd lam' _ _ hz]
    unfold ThF
    rw [Theta_low_indep lam lam' (lowM_so hn hx hlt)]

theorem repO_chainUpO_indep (odd : Bool) (lam lam' : Idx N M → K) :
    ∀ (l : List (Idx N M)) (p : Idx N M), List.Pairwise (· < ·) (p :: l) →
      repO odd lam (chainUpO K odd (p :: l)) = repO odd lam' (chainUpO K odd (p :: l))
  | [], p, _ => by
    show repO odd lam 1 = repO odd lam' 1
    rw [map_one, map_one]
  | k :: ks, p, hch => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hch
    have hlt : p < k := h1 k List.mem_cons_self
    have ih := repO_chainUpO_indep odd lam lam' ks k h2
    show repO odd lam (gen K odd (.T k p) * chainUpO K odd (k :: ks))
      = repO odd lam' (gen K odd (.T k p) * chainUpO K odd (k :: ks))
    rw [map_mul, map_mul, ih, repO_gen, repO_gen, ← FM_ff odd k p,
      Theta_low_indep lam lam' (lowM_gl hlt)]

/-- **The products of root vectors of the chain sum act on the model independently of the
weight.** -/
theorem repO_chainMonoO_indep (odd : Bool) (lam lam' : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) {I : Finset ℕ}
    (hI : I ∈ (rowsO odd N M (posO (some (true, q) : IdxO N M))).powerset)
    {J : Finset (Idx N M)} (hJ : J ∈ (colsO p).powerset) :
    repO odd lam (chainMonoO K odd p q I J) = repO odd lam' (chainMonoO K odd p q I J) := by
  obtain ⟨hn₀, hIS, hpwI, -, hpwJ, hlast, hlastJ⟩ := chain_sets odd hp hq hI hJ
  have hz : odd = false →
      (atO ((I.sort (· ≥ ·)).getLastD (posO (some (true, q) : IdxO N M))) : IdxO N M) ≠ none
        ∧ (some (false, (J.sort (· ≤ ·)).getLastD p) : IdxO N M) ≠ none :=
    fun ho => ⟨Se_ne_none hlast ho, Option.some_ne_none _⟩
  unfold chainMonoO
  rw [map_mul, map_mul, map_mul, map_mul,
    repO_chainDownO_indep odd lam lam' _ _ hn₀ hIS hpwI,
    repO_chainUpO_indep odd lam lam' _ _ hpwJ, repO_FO odd lam _ _ hz, repO_FO odd lam' _ _ hz]
  unfold ThF
  rw [Theta_low_indep lam lam' (lowM_odd hlast hlastJ)]

theorem repO_chainCoefO_indep (odd : Bool) (lam lam₁ lam₂ : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) (k : ℕ) :
    repO odd lam₁ (chainCoefO odd lam p q k) = repO odd lam₂ (chainCoefO odd lam p q k) := by
  unfold chainCoefO
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [map_smul, map_smul, repO_chainMonoO_indep odd lam₁ lam₂ hp hq hI hJ]

/-- **The vectors of the chain sums along the line, in the model, form a polynomial in `τ`.** -/
theorem model_line (odd : Bool) (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) :
    ∃ n : ℕ, ∀ τ : K,
      repO odd (linePlus lam p q τ) (chainO odd (linePlus lam p q τ) (some (true, q)) p) vac
        = ∑ k ∈ range (n + 2), τ ^ k • repO odd lam (chainCoefO odd lam p q k) vac := by
  obtain ⟨n, hn⟩ := chainO_line_sum odd lam hp hq
  refine ⟨n, fun τ => ?_⟩
  rw [hn τ, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, LinearMap.smul_apply,
    repO_chainCoefO_indep odd lam (linePlus lam p q τ) lam hp hq k]

/-! ### The degree of the vectors -/

theorem chainMonoO_smul_mem_Zs [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) {I : Finset ℕ}
    (hI : I ∈ (rowsO odd N M (posO (some (true, q) : IdxO N M))).powerset)
    {J : Finset (Idx N M)} (hJ : J ∈ (colsO p).powerset) :
    chainMonoO K odd p q I J • hwvO odd lam ∈ Zs odd lam (-1) := by
  obtain ⟨hn₀, hIS, -, hJS, -, hlast, hlastJ⟩ := chain_sets odd hp hq hI hJ
  have h0 := FO_smul_mem_Zs odd lam
    (atO ((I.sort (· ≥ ·)).getLastD (posO (some (true, q) : IdxO N M))))
    (some (false, (J.sort (· ≤ ·)).getLastD p)) (hwvO_mem_Zs odd lam)
  rw [dO_of_Se hlast, dO_f, ite_pos' hlastJ] at h0
  have h1 := chainUpO_smul_mem_Zs odd lam h0 (J.sort (· ≤ ·)) p hp hJS
  have h2 := chainDownO_smul_mem_Zs odd lam h1 (I.sort (· ≥ ·))
    (posO (some (true, q) : IdxO N M)) hn₀ hIS
  have e : (0 : ℤ) - 1 + 0 = -1 := by norm_num
  rw [e] at h2
  unfold chainMonoO
  rw [mul_smul, mul_smul]
  exact h2

theorem chainCoefO_smul_mem_Zs [CharZero K] (odd : Bool) (lam lam' : Idx N M → K)
    {p q : Idx N M} (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) (k : ℕ) :
    chainCoefO odd lam p q k • hwvO odd lam' ∈ Zs odd lam' (-1) := by
  unfold chainCoefO
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun I hI => ?_
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun J hJ => ?_
  rw [smul_assoc]
  exact Submodule.smul_mem _ _ (chainMonoO_smul_mem_Zs odd lam' hp hq hI hJ)

/-! ### Between the Verma module and the model -/

theorem vermaOToModel_smul_hwvO (odd : Bool) (lam : Idx N M → K) (u : UO K odd N M) :
    vermaOToModel odd lam (u • hwvO odd lam) = toModelO odd lam (repO odd lam u vac) := by
  rw [map_smul, vermaOToModel_hwvO, smul_toModelO]

theorem model_of_hasWeightO (odd : Bool) (lam mu : Idx N M → K) (u : UO K odd N M)
    (h : HasWeightO K odd mu (u • hwvO odd lam)) (a : Idx N M) :
    Theta lam (mat K odd (.T a a)) (repO odd lam u vac) = mu a • repO odd lam u vac := by
  have hm := vermaOToModel_smul_hwvO odd lam u
  obtain ⟨y, hy⟩ : ∃ y : VermaO odd lam, y = u • hwvO odd lam := ⟨_, rfl⟩
  rw [← hy] at hm
  have h1 : gen K odd (.T a a) • y = algebraMap K (UO K odd N M) (mu a) • y := by
    rw [hy]
    exact h a
  have h2 := congrArg (vermaOToModel odd lam) h1
  rw [map_smul, map_smul, hm, gen_smul_toModelO, algebraMap_smul,
    ← LinearEquiv.map_smul] at h2
  exact (toModelO odd lam).injective h2

theorem model_of_isPrimitiveO (odd : Bool) (lam : Idx N M → K) (u : UO K odd N M)
    (h : IsPrimitiveO K odd N M (u • hwvO odd lam)) (e : Gen N M) (he : IsPos e) :
    Theta lam (mat K odd e) (repO odd lam u vac) = 0 := by
  have hm := vermaOToModel_smul_hwvO odd lam u
  obtain ⟨y, hy⟩ : ∃ y : VermaO odd lam, y = u • hwvO odd lam := ⟨_, rfl⟩
  rw [← hy] at hm
  have h1 : gen K odd e • y = 0 := by
    rw [hy]
    exact h e he
  have h2 := congrArg (vermaOToModel odd lam) h1
  rw [map_smul, hm, gen_smul_toModelO, map_zero] at h2
  exact (toModelO odd lam).injective (h2.trans (map_zero _).symm)

theorem hasWeightO_of_model [CharZero K] (odd : Bool) (lam mu : Idx N M → K)
    (u : UO K odd N M) (hZ : u • hwvO odd lam ∈ Zs odd lam (-1))
    (h : ∀ a : Idx N M,
      Theta lam (mat K odd (.T a a)) (repO odd lam u vac) = mu a • repO odd lam u vac) :
    HasWeightO K odd mu (u • hwvO odd lam) := by
  have hm := vermaOToModel_smul_hwvO odd lam u
  obtain ⟨y, hy⟩ : ∃ y : VermaO odd lam, y = u • hwvO odd lam := ⟨_, rfl⟩
  rw [← hy] at hm hZ ⊢
  intro a
  have h1 : gen K odd (.T a a) • y - algebraMap K (UO K odd N M) (mu a) • y
      ∈ Zs odd lam (-1) := by
    have h2 := gen_Zs odd lam (.T a a) hZ
    rw [gdeg_Tdiag, zero_add] at h2
    refine Submodule.sub_mem _ h2 ?_
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ _ hZ
  have h3 := inj_Zs odd lam (le_refl _) h1 (by
    rw [map_sub, map_smul, map_smul, hm, gen_smul_toModelO, algebraMap_smul, h a,
      LinearEquiv.map_smul, sub_self])
  exact sub_eq_zero.mp h3

theorem isPrimitiveO_of_model [CharZero K] (odd : Bool) (lam : Idx N M → K)
    (u : UO K odd N M) (hZ : u • hwvO odd lam ∈ Zs odd lam (-1))
    (h : ∀ e : Gen N M, IsPos e → Theta lam (mat K odd e) (repO odd lam u vac) = 0) :
    IsPrimitiveO K odd N M (u • hwvO odd lam) := by
  have hm := vermaOToModel_smul_hwvO odd lam u
  obtain ⟨y, hy⟩ : ∃ y : VermaO odd lam, y = u • hwvO odd lam := ⟨_, rfl⟩
  rw [← hy] at hm hZ ⊢
  intro e he
  have h1 := gen_Zs odd lam e hZ
  have hge := gdeg_pos he
  refine inj_Zs odd lam (by omega) h1 ?_
  rw [map_smul, hm, gen_smul_toModelO, h e he, map_zero]

/-! ### The line stays in the hyperplane -/

theorem atypicalPlus_line (odd : Bool) (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (hat : AtypicalPlus odd lam p q) (τ : K) :
    AtypicalPlus odd (linePlus lam p q τ) p q := by
  have hpq : ¬ p = q := fun e => by rw [e] at hp; omega
  have hqp : ¬ q = p := fun e => hpq e.symm
  have e1 : linePlus lam p q τ p = lam p + τ := by
    show lam p + τ * ((if p = p then (1 : K) else 0) + (if p = q then 1 else 0)) = lam p + τ
    rw [ite_pos' rfl, ite_neg' hpq, add_zero, mul_one]
  have e2 : linePlus lam p q τ q = lam q + τ := by
    show lam q + τ * ((if q = p then (1 : K) else 0) + (if q = q then 1 else 0)) = lam q + τ
    rw [ite_neg' hqp, ite_pos' rfl, zero_add, mul_one]
  unfold AtypicalPlus at hat ⊢
  rw [e1, e2]
  linear_combination hat

theorem shiftPlus_line (lam : Idx N M → K) (p q : Idx N M) (τ : K) (a : Idx N M) :
    shiftPlus (linePlus lam p q τ) p q a = shiftPlus lam p q a + τ * betPQ K p q a := by
  unfold shiftPlus linePlus betPQ
  ring

/-! ### The vector of `dchainO` -/

/-- **In the model**: where the chain-sum vector of a `β`-atypical weight vanishes, the vector of
`dchainO` has weight `λ - β` and is annihilated by the positive generators. -/
theorem dchainO_model [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) (hat : AtypicalPlus odd lam p q)
    (h0 : repO odd lam (chainO odd lam (some (true, q)) p) vac = 0) :
    (∀ a : Idx N M, Theta lam (mat K odd (.T a a)) (repO odd lam (dchainO odd lam p q) vac)
        = shiftPlus lam p q a • repO odd lam (dchainO odd lam p q) vac)
      ∧ ∀ e : Gen N M, IsPos e →
          Theta lam (mat K odd e) (repO odd lam (dchainO odd lam p q) vac) = 0 := by
  obtain ⟨n, hn⟩ := model_line odd lam hp hq
  have hm0 : repO odd lam (chainCoefO odd lam p q 0) vac = 0 := by
    rw [chainCoefO_zero]
    exact h0
  have hfam := fun τ : K => chainO_plus odd (linePlus lam p q τ) hp hq
  constructor
  · intro a
    obtain ⟨B, hB⟩ := Theta_affine lam (betPQ K p q) (mat K odd (.T a a))
    have key := line_deriv_eigen n (fun k => repO odd lam (chainCoefO odd lam p q k) vac)
      (Theta lam (mat K odd (.T a a))) B (shiftPlus lam p q a) (betPQ K p q a) (fun τ => by
        have h1 := model_of_hasWeightO odd (linePlus lam p q τ) _ _ (hfam τ).1 a
        have hB' : Theta (linePlus lam p q τ) (mat K odd (.T a a))
            = Theta lam (mat K odd (.T a a)) + τ • B := hB τ
        rw [hn τ, shiftPlus_line, hB'] at h1
        exact h1) hm0
    have key' : Theta lam (mat K odd (.T a a)) (repO odd lam (chainCoefO odd lam p q 1) vac)
        = shiftPlus lam p q a • repO odd lam (chainCoefO odd lam p q 1) vac := key
    rw [chainCoefO_one] at key'
    exact key'
  · intro e he
    obtain ⟨B, hB⟩ := Theta_affine lam (betPQ K p q) (mat K odd e)
    have key := line_deriv n (fun k => repO odd lam (chainCoefO odd lam p q k) vac)
      (Theta lam (mat K odd e)) B (fun τ => by
        have h1 := model_of_isPrimitiveO odd (linePlus lam p q τ) _
          ((hfam τ).2 (atypicalPlus_line odd lam hp hq hat τ)) e he
        have hB' : Theta (linePlus lam p q τ) (mat K odd e)
            = Theta lam (mat K odd e) + τ • B := hB τ
        rw [hn τ, hB'] at h1
        exact h1)
    have key' : Theta lam (mat K odd e) (repO odd lam (chainCoefO odd lam p q 1) vac)
        + B (repO odd lam (chainCoefO odd lam p q 0) vac) = 0 := key
    rw [hm0, map_zero, add_zero, chainCoefO_one] at key'
    exact key'

/-- **In the model the vector of `dchainO` for `osp(2M|2N)` is never zero**: the top term of the
candidate is a non-zero constant times `ℓ(i₀)`, and `ℓ(i₀)` has slope `-1` along the line. -/
theorem dchainO_model_ne_zero [CharZero K] (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) :
    repO false lam (dchainO false lam p q) vac ≠ 0 := by
  have hN : 0 < N := by omega
  have hm : N - 1 - (p : ℕ) < N := by omega
  have hi : (some (true, q) : IdxO N M) ∈ Se false := q_mem_Se false true hq
  obtain ⟨c, Y, x₀, y₀, Pt, k, hc, hodd, hY, hPt, hPt0, hall⟩ := wCas_top_D (K := K) hN hm hq
  obtain ⟨n, hn⟩ := model_line false lam hp hq
  obtain ⟨κ, hκ⟩ : ∃ κ : K,
      κ = (4 : K) ^ (rowsO false N M (posO (some (true, q) : IdxO N M))).card
        * (2 : K) ^ (colsO p).card := ⟨_, rfl⟩
  have key := line_coeff_one_mem (Fle K (DV N M) 0 (k : ℤ)) n
    (fun j => κ • repO false lam (chainCoefO false lam p q j) vac)
    ((c * ellO false lam (some (true, q))) • ellM Y (ftm Pt 1))
    (-(c • ellM Y (ftm Pt 1))) (fun τ => by
      have h1 := hall (linePlus lam p q τ)
      rw [glE_sub hN hp, wCas_eq_chainO false _ hi hp, ← hκ, hn τ,
        ellO_line_i0 false lam hp hq] at h1
      have e : ∑ j ∈ range (n + 2), τ ^ j • κ • repO false lam (chainCoefO false lam p q j) vac
            - ((c * ellO false lam (some (true, q))) • ellM Y (ftm Pt 1)
              + τ • -(c • ellM Y (ftm Pt 1)))
          = κ • ∑ j ∈ range (n + 2), τ ^ j • repO false lam (chainCoefO false lam p q j) vac
            - (c * (ellO false lam (some (true, q)) - τ)) • ellM Y (ftm Pt 1) := by
        rw [Finset.smul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
        · module
      rw [← e] at h1
      exact h1)
  intro h0
  have key' : κ • repO false lam (chainCoefO false lam p q 1) vac
      - (-c) • ellM Y (ftm Pt 1) ∈ Fle K (DV N M) 0 (k : ℤ) := by
    rw [neg_smul]
    exact key
  refine not_mem_Fle_of_top (neg_ne_zero.mpr hc) hodd hY hPt hPt0 key' ?_
  rw [chainCoefO_one, h0, smul_zero]
  exact Submodule.zero_mem _

/-- **The vector of `dchainO` for `osp(2M|2N)` is never zero.** -/
theorem dchainO_ne_zero [CharZero K] (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) : dchainO false lam p q • hwvO false lam ≠ 0 := by
  intro h0
  have h1 := congrArg (vermaOToModel false lam) h0
  rw [vermaOToModel_smul_hwvO, map_zero] at h1
  exact dchainO_model_ne_zero lam hp hq
    ((toModelO false lam).injective (h1.trans (map_zero _).symm))

/-- **The derivative of the chain sum on `l_t = 0`.** For `osp(2M|2N)`, `β = δ_s + ε_t` and a
`β`-atypical weight with `λ_q + (N + M - 1 - q) = 0`, where the chain-sum vector vanishes, the
vector of `dchainO` has weight `λ - β` and is annihilated by the positive generators. -/
theorem dchainO_spec [CharZero K] (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (hat : AtypicalPlus false lam p q)
    (h0 : lam q + ((N : K) + (M : K) - 1 - ((q : ℕ) : K)) = 0) :
    HasWeightO K false (shiftPlus lam p q) (dchainO false lam p q • hwvO false lam)
      ∧ IsPrimitiveO K false N M (dchainO false lam p q • hwvO false lam) := by
  have hz : chainO false lam (some (true, q)) p • hwvO false lam = 0 :=
    (chainO_plus_eq_zero_iff_D lam hp hq (fun hN _ hm => wCas_top_D hN hm hq)).mpr h0
  have hm0 : repO false lam (chainO false lam (some (true, q)) p) vac = 0 := by
    have h1 := congrArg (vermaOToModel false lam) hz
    rw [vermaOToModel_smul_hwvO, map_zero] at h1
    exact (toModelO false lam).injective (h1.trans (map_zero _).symm)
  obtain ⟨hw, hpr⟩ := dchainO_model false lam hp hq hat hm0
  have hZ : dchainO false lam p q • hwvO false lam ∈ Zs false lam (-1) := by
    rw [← chainCoefO_one]
    exact chainCoefO_smul_mem_Zs false lam lam hp hq 1
  exact ⟨hasWeightO_of_model false lam _ _ hZ hw, isPrimitiveO_of_model false lam _ hZ hpr⟩

/-- **On `l_t = 0` the vector of `dchainO` spans** the vectors of weight `λ - β` annihilated by
`n⁺`. -/
theorem dchainO_unique [CharZero K] (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (hat : AtypicalPlus false lam p q)
    (h0 : lam q + ((N : K) + (M : K) - 1 - ((q : ℕ) : K)) = 0) (w : VermaO false lam)
    (hw : IsPrimitiveO K false N M w) (hwt : HasWeightO K false (shiftPlus lam p q) w) :
    ∃ c : K, w = c • (dchainO false lam p q • hwvO false lam) := by
  obtain ⟨hWt, hPr⟩ := dchainO_spec lam hp hq hat h0
  have e0 := vermaLiftO_hwvO false (shiftPlus lam p q) _ hPr hWt
  have e1 := vermaLiftO_hwvO false (shiftPlus lam p q) w hw hwt
  have hf : vermaLiftO false (shiftPlus lam p q) _ hPr hWt ≠ 0 := by
    intro h
    rw [h, LinearMap.zero_apply] at e0
    exact dchainO_ne_zero lam hp hq e0.symm
  have key : ∃ c : K, ∀ x, vermaLiftO false (shiftPlus lam p q) w hw hwt x
      = c • vermaLiftO false (shiftPlus lam p q) _ hPr hWt x :=
    hom_unique_plus_D lam hp hq _ _ hf
  obtain ⟨c, hc⟩ := key
  refine ⟨c, ?_⟩
  have h := hc (hwvO false (shiftPlus lam p q))
  rw [e1, e0] at h
  exact h

end OddSingularVector
