/-
**Poincaré–Birkhoff–Witt independence for the Verma module of `F(4)` in the degrees `0` and `-1`**,
by leading terms in the Fock model. This follows `G3/PBWIndep.lean`.

* The symbol map `LpolyF` (the variable `k` goes to `Y_k = lpolF (adF K (yF4 k))`) is injective:
  the variable `leadYF k = y(yF4 k, cartF (ikF k))` occurs in `Y_k` with the coefficient
  `cYF k = -wt_{ikF k}(yF4 k) ≠ 0` and in no other `Y_j` (`adF_yF4_lead`), which gives a left
  inverse `tauF4` (`tauF4_LpolyF`).
* `QuMF_vac_injective`: `QuMF p · vac = 0` only for `p = 0` (the top homogeneous component of `p`
  is detected by its symbol, `QuMF_top`, and `eq_zero_of_isHomogeneous_of_mem_Fle`).
* `QuOF_vac_injective`: `∑_s V s true · QuMF (p s) · vac = 0` only for `p = 0`: the annihilation
  operator of the odd variable `leadVF s₀ = y(V s₀ true, H)` picks the term of `s₀`
  (`d_lead_ellF`, from `adF_V_lead`).
* `linearIndependent_QuF`, `linearIndependent_VQuF`: **the vectors `QuF K n • v_λ`, resp.
  `V s true • QuF K n • v_λ`, of the Verma module are linearly independent** (for every `λ`), by
  their images under `vermaFToModel`.
-/
import OddSingularVector.F4.PBWTop

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K]

/-! ### Entries of the adjoint matrices at a Cartan element -/

theorem adF_cart_right [CharZero K] (x : GenF) (i : Fin 4) (w : GenF) :
    adF K x w (cartF i) = if w = x then -wtStF K i x else 0 := by
  rw [adF_apply, bcF_antisymm (cartF i) x w, sgF_cart_left, bcF_cart]
  split_ifs <;> ring

/-- The Cartan element used for the leading variable of `yF4 k` (one with `wt_i(yF4 k) ≠ 0`). -/
def ikF : Fin 9 → Fin 4 := ![0, 1, 2, 0, 1, 0, 1, 0, 0]

/-- The leading variable `y(yF4 k, cartF (ikF k))` of `yF4 k` (even). -/
def leadYF (k : Fin 9) : Var DimF 0 := (posF (yF4 k), posF (cartF (ikF k)))

variable (K) in
/-- The coefficient of the leading variable in `Y_k`: `-wt_{ikF k}(yF4 k)`. -/
def cYF (k : Fin 9) : K := -wtStF K (ikF k) (yF4 k)

theorem cYF_ne_zero [CharZero K] (k : Fin 9) : cYF K k ≠ 0 := by
  have h : wZF (ikF k).val (posNF (yF4 k)) ≠ 0 := by
    fin_cases k <;> decide
  simp only [cYF, wtStF, neg_ne_zero]
  exact div_ne_zero (Int.cast_ne_zero.mpr h) two_ne_zero

theorem pv_leadYF (k : Fin 9) : pv (leadYF k) = false := by
  show pvF (yF4 k) (cartF (ikF k)) = false
  rw [pvF_eq, gparF_yF4, gparF_cartF]
  rfl

/-- `y(yF4 k, cartF (ikF k))` occurs in `Y_j` only for `j = k`. -/
theorem adF_yF4_lead [CharZero K] (j k : Fin 9) :
    adF K (yF4 j) (yF4 k) (cartF (ikF k)) = if j = k then cYF K k else 0 := by
  rw [adF_cart_right]
  by_cases h : j = k
  · subst h
    rw [ite_pos' rfl, ite_pos' rfl]
    rfl
  · rw [ite_neg' (fun e => h (yF4_injective e).symm), ite_neg' h]

/-! ### A left inverse of the symbol map -/

theorem sum_sum_ite_posF {A : Type*} [AddCommMonoid A] (f : GenF → GenF → A) (a b : GenF) :
    ∑ w, ∑ u, (if ((posF a, posF b) : Var DimF 0) = (posF w, posF u) then f w u else 0)
      = f a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [ite_pos' rfl]
    · intro u _ hu
      rw [ite_neg' fun e => hu (posF_injective (congrArg Prod.snd e)).symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro w _ hw
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [ite_neg' fun e => hw (posF_injective (congrArg Prod.fst e)).symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sum_sum_smul_ite_posF {M : Type*} [AddCommGroup M] [Module K M] (f : GenF → GenF → K)
    (m : M) (a b : GenF) :
    ∑ w, ∑ u, f w u • (if ((posF a, posF b) : Var DimF 0) = (posF w, posF u) then m else 0)
      = f a b • m := by
  simp only [smul_ite, smul_zero]
  exact sum_sum_ite_posF (fun w u => f w u • m) a b

variable (K) in
/-- The images of the variables under the left inverse of the symbol map: the leading variable of
`yF4 k` goes to `X_k / cYF k`, the other variables to `0`. -/
noncomputable def tvF4 (v : Var DimF 0) : MvPolynomial (Fin 9) K :=
  ∑ k, if leadYF k = v then (cYF K k)⁻¹ • MvPolynomial.X k else 0

variable (K) in
/-- The left inverse of the symbol map. -/
noncomputable def tauF4 : MvPolynomial (BVar DimF 0) K →ₐ[K] MvPolynomial (Fin 9) K :=
  MvPolynomial.aeval (fun b => tvF4 K b.1)

theorem tauF4_xvF4 (w u : GenF) : tauF4 K (xvF4 K w u) = tvF4 K (posF w, posF u) := by
  unfold xvF4
  split_ifs with h
  · rw [tauF4, MvPolynomial.aeval_X]
  · rw [map_zero, tvF4]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    refine ite_neg' (fun e => h ?_) _ _
    rw [← e]
    exact pv_leadYF k

theorem tauF4_lpolF (X : Matrix GenF GenF K) :
    tauF4 K (lpolF X) = ∑ k, (X (yF4 k) (cartF (ikF k)) * (cYF K k)⁻¹) • MvPolynomial.X k := by
  unfold lpolF
  simp only [map_sum, map_smul, tauF4_xvF4, tvF4, leadYF, Finset.smul_sum]
  conv_lhs => enter [2, w]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_smul]
  exact sum_sum_smul_ite_posF (fun w u => X w u) _ _ _

theorem tauF4_LpolyF [CharZero K] (p : MvPolynomial (Fin 9) K) : tauF4 K (LpolyF K p) = p := by
  have h : (tauF4 K).comp (LpolyF K) = AlgHom.id K (MvPolynomial (Fin 9) K) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, LpolyF, MvPolynomial.aeval_X, tauF4_lpolF]
    simp only [adF_yF4_lead]
    rw [Finset.sum_eq_single j]
    · rw [ite_pos' rfl, mul_inv_cancel₀ (cYF_ne_zero j), one_smul]
    · intro k _ hk
      rw [ite_neg' (Ne.symm hk), zero_mul, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact congrArg (fun f : MvPolynomial (Fin 9) K →ₐ[K] MvPolynomial (Fin 9) K => f p) h

/-- **The symbol map is injective.** -/
theorem LpolyF_injective [CharZero K] : Function.Injective (LpolyF K) :=
  Function.LeftInverse.injective tauF4_LpolyF

/-! ### Homogeneous components -/

theorem hcF_totalDegree_ne_zero {σ : Type*} (p : MvPolynomial σ K) (hp : p ≠ 0) :
    MvPolynomial.homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨e, he, hd⟩ := Finset.exists_mem_eq_sup p.support
    (MvPolynomial.support_nonempty.mpr hp) (fun s => s.sum fun _ e => e)
  intro h
  have hdeg : e.degree = p.totalDegree := hd.symm
  have hc : (MvPolynomial.homogeneousComponent p.totalDegree p).coeff e = 0 := by
    rw [h]
    rfl
  rw [MvPolynomial.coeff_homogeneousComponent, ite_pos' hdeg] at hc
  exact (MvPolynomial.mem_support_iff.mp he) hc

theorem totalDegree_le_of_hcF {σ : Type*} (p : MvPolynomial σ K) (k : ℕ)
    (hp : p.totalDegree ≤ k + 1) (h : MvPolynomial.homogeneousComponent (k + 1) p = 0) :
    p.totalDegree ≤ k := by
  classical
  refine Finset.sup_le fun e he => ?_
  have h1 : (e.sum fun _ n => n) ≤ k + 1 := (MvPolynomial.le_totalDegree he).trans hp
  have h2 : (e.sum fun _ n => n) ≠ k + 1 := by
    intro hd
    have hdeg : e.degree = k + 1 := hd
    have hc : (MvPolynomial.homogeneousComponent (k + 1) p).coeff e = 0 := by
      rw [h]
      rfl
    rw [MvPolynomial.coeff_homogeneousComponent, ite_pos' hdeg] at hc
    exact (MvPolynomial.mem_support_iff.mp he) hc
  omega

theorem eq_zero_of_hc_zeroF {σ : Type*} (p : MvPolynomial σ K) (hp : p.totalDegree ≤ 0)
    (h : MvPolynomial.homogeneousComponent 0 p = 0) : p = 0 := by
  by_contra hne
  have h0 : p.totalDegree = 0 := Nat.le_zero.mp hp
  have := hcF_totalDegree_ne_zero p hne
  rw [h0] at this
  exact this h

/-! ### Independence in the degree `0` -/

/-- If the quantisation of a polynomial of degree at most `k` has degree at most `k - 1` on the
vacuum, then the polynomial has no component of degree `k`. -/
theorem QuMF_lead [CharZero K] (lam : Fin 4 → K) (k : ℕ) (p : MvPolynomial (Fin 9) K)
    (hp : p.totalDegree ≤ k) (h : repF lam (QuMF K p) vac ∈ Fle K DimF 0 ((k : ℤ) - 1)) :
    MvPolynomial.homogeneousComponent k p = 0 := by
  have h1 := QuMF_top lam k p hp
  have h2 : ftm (LpolyF K (MvPolynomial.homogeneousComponent k p)) 1
      ∈ Fle K DimF 0 ((k : ℤ) - 1) := by
    have := Submodule.sub_mem _ h h1
    rwa [sub_sub_cancel] at this
  have h3 := eq_zero_of_isHomogeneous_of_mem_Fle k _
    (LpolyF_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k p)) h2
  exact LpolyF_injective (h3.trans (map_zero _).symm)

/-- **The quantisation map is injective on the vacuum.** -/
theorem QuMF_vac_injective [CharZero K] (lam : Fin 4 → K) (p : MvPolynomial (Fin 9) K)
    (h : repF lam (QuMF K p) vac = 0) : p = 0 := by
  by_contra hp
  refine hcF_totalDegree_ne_zero p hp (QuMF_lead lam _ p le_rfl ?_)
  rw [h]
  exact Submodule.zero_mem _

/-! ### Independence in the degree `-1` -/

/-- The leading variable `y(V s true, H)` of `V s true` (odd). -/
def leadVF (s : SpinF) : Var DimF 0 := (posF (.V s true), posF (cartF 3))

theorem pv_leadVF (s : SpinF) : pv (leadVF s) = true := by
  show pvF (.V s true) (cartF 3) = true
  rw [pvF_eq, gparF_cartF]
  rfl

/-- `y(V s₀ true, H)` occurs in `Y_{V s true}` (with the coefficient `1`) only for `s = s₀`. -/
theorem adF_V_lead [CharZero K] (s s₀ : SpinF) :
    adF K (.V s true) (.V s₀ true) (cartF 3) = if s = s₀ then 1 else 0 := by
  rw [adF_cart_right]
  by_cases h : s = s₀
  · subst h
    rw [ite_pos' rfl, ite_pos' rfl]
    have e : wZF (3 : Fin 4).val (posNF (.V s true)) = -2 := wZF_three_V s
    simp only [wtStF, e]
    push_cast
    ring
  · rw [ite_neg' (fun e => h (GenF.V.inj e).1.symm), ite_neg' h]

theorem d_odd_ftm_oneF {v : Var DimF 0} (hv : pv v = true) (P : MvPolynomial (BVar DimF 0) K) :
    d v (ftm P (1 : ExteriorAlgebra K (FVar DimF 0 → K))) = 0 := by
  rw [d_of_odd hv]
  show dF _ (Fock.tmul P 1) = 0
  rw [dF_tmul, CliffordAlgebra.contractLeft_one, Fock.tmul_zero]

/-- The annihilation operator of the leading variable of `V s₀ true` picks the term of `s₀`. -/
theorem d_lead_ellF [CharZero K] (s s₀ : SpinF) (P : MvPolynomial (BVar DimF 0) K) :
    d (leadVF s₀) (ellF (adF K (.V s true)) (ftm P 1)) = if s = s₀ then ftm P 1 else 0 := by
  have key : ∀ w u : GenF,
      d (leadVF s₀) ((adF K (.V s true) w u • y ((posF w, posF u) : Var DimF 0)) (ftm P 1))
        = if leadVF s₀ = ((posF w, posF u) : Var DimF 0) then adF K (.V s true) w u • ftm P 1
          else 0 := by
    intro w u
    rw [LinearMap.smul_apply, map_smul, d_y_apply', d_odd_ftm_oneF (pv_leadVF s₀), map_zero,
      smul_zero, zero_add, smul_ite, smul_zero]
  unfold ellF
  simp only [LinearMap.sum_apply, map_sum, key]
  rw [leadVF, sum_sum_ite_posF (fun w u => adF K (.V s true) w u • ftm P 1), adF_V_lead]
  split_ifs <;> simp

/-- If a combination `∑_s V s true · QuMF (p s) · vac`, with polynomials of degree at most `k`, has
degree at most `k`, then no `p s` has a component of degree `k`. -/
theorem QuOF_lead [CharZero K] (lam : Fin 4 → K) (k : ℕ) (p : SpinF → MvPolynomial (Fin 9) K)
    (hp : ∀ s, (p s).totalDegree ≤ k)
    (h : ∑ s, ThetaF lam (adF K (.V s true)) (repF lam (QuMF K (p s)) vac)
      ∈ Fle K DimF 0 (k : ℤ)) (s₀ : SpinF) :
    MvPolynomial.homogeneousComponent k (p s₀) = 0 := by
  classical
  have dec : ∀ s : SpinF,
      d (leadVF s₀) (ThetaF lam (adF K (.V s true)) (repF lam (QuMF K (p s)) vac))
        - (if s = s₀ then ftm (LpolyF K (MvPolynomial.homogeneousComponent k (p s))) 1 else 0)
      ∈ Fle K DimF 0 ((k : ℤ) - 1) := by
    intro s
    have hv : repF lam (QuMF K (p s)) vac ∈ Fle K DimF 0 (k : ℤ) :=
      Fle_mono (by exact_mod_cast hp s) (QuMF_mem_Fle lam (p s))
    have htop := QuMF_top lam k (p s) (hp s)
    have e : ThetaF lam (adF K (.V s true)) (repF lam (QuMF K (p s)) vac)
        = (ThetaF lam (adF K (.V s true)) - ellF (adF K (.V s true)))
            (repF lam (QuMF K (p s)) vac)
          + ellF (adF K (.V s true)) (repF lam (QuMF K (p s)) vac
            - ftm (LpolyF K (MvPolynomial.homogeneousComponent k (p s))) 1)
          + ellF (adF K (.V s true))
            (ftm (LpolyF K (MvPolynomial.homogeneousComponent k (p s))) 1) := by
      rw [LinearMap.sub_apply, map_sub]
      abel
    have t1 := opLe_d (K := K) (leadVF s₀) _ _ (opLe_ThetaF_sub_ellF lam (isLowF_V s) _ _ hv)
    have t2 := opLe_d (K := K) (leadVF s₀) _ _ (opLe_ellF (adF K (.V s true)) _ _ htop)
    have e1 : (k : ℤ) + 0 + -1 = (k : ℤ) - 1 := by ring
    have e2 : (k : ℤ) - 1 + 1 + -1 = (k : ℤ) - 1 := by ring
    rw [e1] at t1
    rw [e2] at t2
    rw [e, map_add, map_add, d_lead_ellF, add_sub_cancel_right]
    exact Submodule.add_mem _ t1 t2
  have hd := opLe_d (K := K) (leadVF s₀) _ _ h
  rw [map_sum] at hd
  have hsum : ∑ s : SpinF,
      (d (leadVF s₀) (ThetaF lam (adF K (.V s true)) (repF lam (QuMF K (p s)) vac))
        - (if s = s₀ then ftm (LpolyF K (MvPolynomial.homogeneousComponent k (p s))) 1 else 0))
      ∈ Fle K DimF 0 ((k : ℤ) - 1) := Submodule.sum_mem _ fun s _ => dec s
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ s₀, ite_pos' (Finset.mem_univ _)]
    at hsum
  have e' : (k : ℤ) + -1 = (k : ℤ) - 1 := by ring
  rw [e'] at hd
  have h2 : ftm (LpolyF K (MvPolynomial.homogeneousComponent k (p s₀))) 1
      ∈ Fle K DimF 0 ((k : ℤ) - 1) := by
    have := Submodule.sub_mem _ hd hsum
    rwa [sub_sub_cancel] at this
  have h3 := eq_zero_of_isHomogeneous_of_mem_Fle k _
    (LpolyF_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k (p s₀))) h2
  exact LpolyF_injective (h3.trans (map_zero _).symm)

theorem QuOF_vac_injective_deg [CharZero K] (lam : Fin 4 → K) :
    ∀ (k : ℕ) (p : SpinF → MvPolynomial (Fin 9) K), (∀ s, (p s).totalDegree ≤ k) →
      ∑ s, ThetaF lam (adF K (.V s true)) (repF lam (QuMF K (p s)) vac) = 0 → ∀ s, p s = 0 := by
  intro k
  induction k with
  | zero =>
    intro p hp h s
    refine eq_zero_of_hc_zeroF (p s) (hp s) (QuOF_lead lam 0 p hp ?_ s)
    rw [h]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro p hp h
    refine ih p (fun s => totalDegree_le_of_hcF (p s) k (hp s) (QuOF_lead lam (k + 1) p hp ?_ s)) h
    rw [h]
    exact Submodule.zero_mem _

/-- **Independence in the degree `-1` in the model.** -/
theorem QuOF_vac_injective [CharZero K] (lam : Fin 4 → K) (p : SpinF → MvPolynomial (Fin 9) K)
    (h : ∑ s, ThetaF lam (adF K (.V s true)) (repF lam (QuMF K (p s)) vac) = 0) : p = 0 := by
  funext s
  exact QuOF_vac_injective_deg lam (Finset.univ.sup fun s => (p s).totalDegree) p
    (fun s => Finset.le_sup (f := fun s => (p s).totalDegree) (Finset.mem_univ s)) h s

/-! ### Linear independence in the Verma module -/

/-- `vermaFToModel`, as a `K`-linear map to the Fock space. -/
noncomputable def vermaFockF [CharZero K] (lam : Fin 4 → K) : VermaF lam →ₗ[K] Fock K DimF 0 :=
  (toModelF lam).symm.toLinearMap ∘ₗ (vermaFToModel lam).restrictScalars K

theorem vermaFockF_smul_hwvF [CharZero K] (lam : Fin 4 → K) (x : UF4 K) :
    vermaFockF lam (x • hwvF lam) = repF lam x vac := by
  simp only [vermaFockF, LinearMap.coe_comp, Function.comp_apply, LinearMap.restrictScalars_apply,
    vermaFToModel_smul_hwvF, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-- `p ↦ QuMF p · vac`. -/
noncomputable def vacMapF [CharZero K] (lam : Fin 4 → K) :
    MvPolynomial (Fin 9) K →ₗ[K] Fock K DimF 0 where
  toFun p := repF lam (QuMF K p) vac
  map_add' p p' := by simp only [map_add, LinearMap.add_apply]
  map_smul' c p := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- `p ↦ ∑_s V s true · QuMF (p s) · vac`. -/
noncomputable def vacMapOF [CharZero K] (lam : Fin 4 → K) :
    (SpinF → MvPolynomial (Fin 9) K) →ₗ[K] Fock K DimF 0 where
  toFun p := ∑ s, ThetaF lam (adF K (.V s true)) (repF lam (QuMF K (p s)) vac)
  map_add' p p' := by
    simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum, RingHom.id_apply]

/-- **PBW independence in the degree `0`.** The vectors `QuF K n • v_λ` are linearly
independent. -/
theorem linearIndependent_QuF [CharZero K] (lam : Fin 4 → K) :
    LinearIndependent K (fun n : Fin 9 → ℕ => QuF K n • hwvF lam) := by
  refine LinearIndependent.of_comp (vermaFockF lam) ?_
  have hker : LinearMap.ker (vacMapF lam) = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun p hp => QuMF_vac_injective lam p hp
  have h1 := (MvPolynomial.basisMonomials (Fin 9) K).linearIndependent.map' (vacMapF lam) hker
  have h2 := h1.comp (Finsupp.equivFunOnFinite.symm : (Fin 9 → ℕ) → (Fin 9 →₀ ℕ))
    Finsupp.equivFunOnFinite.symm.injective
  have e : (⇑(vermaFockF lam) ∘ fun n : Fin 9 → ℕ => QuF K n • hwvF lam)
      = (⇑(vacMapF lam) ∘ ⇑(MvPolynomial.basisMonomials (Fin 9) K)) ∘
        (Finsupp.equivFunOnFinite.symm : (Fin 9 → ℕ) → (Fin 9 →₀ ℕ)) := by
    funext n
    simp only [Function.comp_apply, vermaFockF_smul_hwvF, MvPolynomial.coe_basisMonomials,
      vacMapF, LinearMap.coe_mk, AddHom.coe_mk, QuMF_monomial, Finsupp.coe_equivFunOnFinite_symm]
  rw [e]
  exact h2

/-- **PBW independence in the degree `-1`.** The vectors `V s true • QuF K n • v_λ` are linearly
independent. -/
theorem linearIndependent_VQuF [CharZero K] (lam : Fin 4 → K) :
    LinearIndependent K (fun qn : SpinF × (Fin 9 → ℕ) =>
      genF K (.V qn.1 true) • QuF K qn.2 • hwvF lam) := by
  classical
  refine LinearIndependent.of_comp (vermaFockF lam) ?_
  have hker : LinearMap.ker (vacMapOF lam) = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun p hp => QuOF_vac_injective lam p hp
  have h1 := (Pi.basis fun _ : SpinF => MvPolynomial.basisMonomials (Fin 9) K).linearIndependent.map'
    (vacMapOF lam) hker
  let g : SpinF × (Fin 9 → ℕ) → (Σ _ : SpinF, Fin 9 →₀ ℕ) :=
    fun qn => ⟨qn.1, Finsupp.equivFunOnFinite.symm qn.2⟩
  have hg : Function.Injective g := by
    rintro ⟨s, n⟩ ⟨s', n'⟩ h
    simp only [g, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    rw [Finsupp.equivFunOnFinite.symm.injective (eq_of_heq h)]
  have h2 := h1.comp g hg
  have e : (⇑(vermaFockF lam) ∘ fun qn : SpinF × (Fin 9 → ℕ) =>
        genF K (.V qn.1 true) • QuF K qn.2 • hwvF lam)
      = (⇑(vacMapOF lam) ∘ ⇑(Pi.basis fun _ : SpinF => MvPolynomial.basisMonomials (Fin 9) K)) ∘
        g := by
    funext qn
    obtain ⟨s, n⟩ := qn
    simp only [Function.comp_apply, g, Pi.basis_apply, MvPolynomial.coe_basisMonomials, vacMapOF,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_smul, vermaFockF_smul_hwvF, map_mul, Module.End.mul_apply, repF_genF]
    rw [Finset.sum_eq_single s]
    · rw [Pi.single_eq_same, QuMF_monomial, Finsupp.coe_equivFunOnFinite_symm]
    · intro s' _ hs'
      rw [Pi.single_eq_of_ne hs', map_zero, map_zero, LinearMap.zero_apply, map_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e]
  exact h2

end OddSingularVector
