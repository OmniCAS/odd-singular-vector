/-
**Poincaré–Birkhoff–Witt independence for the Verma module of `G(3)` in the degrees `0` and `-1`**,
by leading terms in the Fock model (this follows `OSPE/PBW.lean`).

* The symbol map `LpolyG` (the variable `k` goes to `Y_k = lpolG (adG K (yG k))`) is injective: the
  variable `leadYG k = y(yG k, cartG (ikG k))` occurs in `Y_k` with the coefficient
  `cYG k = -wt_{ikG k}(yG k) ≠ 0` and in no other `Y_j` (`adG_yG_lead`), which gives a left inverse
  `tauG` (`tauG_LpolyG`).
* `QuMG_vac_injective`: `QuMG p · vac = 0` only for `p = 0` (the top homogeneous component of `p`
  is detected by its symbol, `QuMG_top`, and `eq_zero_of_isHomogeneous_of_mem_Fle`).
* `QuOG_vac_injective`: `∑_q V q true · QuMG (p q) · vac = 0` only for `p = 0`: the annihilation
  operator of the odd variable `leadVG q₀ = y(V q₀ true, H)` picks the term of `q₀`
  (`d_lead_ellG`, from `adG_V_lead`).
* `linearIndependent_QuG`, `linearIndependent_VQuG`: **the vectors `QuG K n • v_λ`, resp.
  `V q true • QuG K n • v_λ`, of the Verma module are linearly independent** (for every `λ`), by
  their images under `vermaGToModel`.
-/
import OddSingularVector.G3.PBWTop

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K]

/-! ### Entries of the adjoint matrices at a Cartan element -/

theorem adG_cart_right [CharZero K] (x : GenG) (i : Fin 3) (w : GenG) :
    adG K x w (cartG i) = if w = x then -wtStG K i x else 0 := by
  rw [adG_apply, bcG_antisymm (cartG i) x w, sgG_cart_left, bcG_cart]
  split_ifs <;> ring

/-- The Cartan element used for the leading variable of `yG k` (one with `wt_i(yG k) ≠ 0`). -/
def ikG : Fin 6 → Fin 3 := ![0, 0, 0, 0, 0, 1]

/-- The leading variable `y(yG k, cartG (ikG k))` of `yG k` (even). -/
def leadYG (k : Fin 6) : Var DimG 0 := (posG (yG k), posG (cartG (ikG k)))

variable (K) in
/-- The coefficient of the leading variable in `Y_k`: `-wt_{ikG k}(yG k)`. -/
def cYG (k : Fin 6) : K := -wtStG K (ikG k) (yG k)

theorem cYG_ne_zero [CharZero K] (k : Fin 6) : cYG K k ≠ 0 := by
  have h : wZG (ikG k).val (posNG (yG k)) ≠ 0 := by
    fin_cases k <;> decide
  simp only [cYG, wtStG, neg_ne_zero, Int.cast_ne_zero]
  exact h

theorem pv_leadYG (k : Fin 6) : pv (leadYG k) = false := by
  show pvG (yG k) (cartG (ikG k)) = false
  rw [pvG_eq, gparG_yG, gparG_cartG]
  rfl

/-- `y(yG k, cartG (ikG k))` occurs in `Y_j` only for `j = k`. -/
theorem adG_yG_lead [CharZero K] (j k : Fin 6) :
    adG K (yG j) (yG k) (cartG (ikG k)) = if j = k then cYG K k else 0 := by
  rw [adG_cart_right]
  by_cases h : j = k
  · subst h
    rw [ite_pos' rfl, ite_pos' rfl]
    rfl
  · rw [ite_neg' (fun e => h (yG_injective e).symm), ite_neg' h]

/-! ### A left inverse of the symbol map -/

theorem sum_sum_ite_posG {A : Type*} [AddCommMonoid A] (f : GenG → GenG → A) (a b : GenG) :
    ∑ w, ∑ u, (if ((posG a, posG b) : Var DimG 0) = (posG w, posG u) then f w u else 0)
      = f a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [ite_pos' rfl]
    · intro u _ hu
      rw [ite_neg' fun e => hu (posG_injective (congrArg Prod.snd e)).symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro w _ hw
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [ite_neg' fun e => hw (posG_injective (congrArg Prod.fst e)).symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sum_sum_smul_ite_posG {M : Type*} [AddCommGroup M] [Module K M] (f : GenG → GenG → K)
    (m : M) (a b : GenG) :
    ∑ w, ∑ u, f w u • (if ((posG a, posG b) : Var DimG 0) = (posG w, posG u) then m else 0)
      = f a b • m := by
  simp only [smul_ite, smul_zero]
  exact sum_sum_ite_posG (fun w u => f w u • m) a b

variable (K) in
/-- The images of the variables under the left inverse of the symbol map: the leading variable of
`yG k` goes to `X_k / cYG k`, the other variables to `0`. -/
noncomputable def tvG (v : Var DimG 0) : MvPolynomial (Fin 6) K :=
  ∑ k, if leadYG k = v then (cYG K k)⁻¹ • MvPolynomial.X k else 0

variable (K) in
/-- The left inverse of the symbol map. -/
noncomputable def tauG : MvPolynomial (BVar DimG 0) K →ₐ[K] MvPolynomial (Fin 6) K :=
  MvPolynomial.aeval (fun b => tvG K b.1)

theorem tauG_xvG (w u : GenG) : tauG K (xvG K w u) = tvG K (posG w, posG u) := by
  unfold xvG
  split_ifs with h
  · rw [tauG, MvPolynomial.aeval_X]
  · rw [map_zero, tvG]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    refine ite_neg' (fun e => h ?_) _ _
    rw [← e]
    exact pv_leadYG k

theorem tauG_lpolG (X : Matrix GenG GenG K) :
    tauG K (lpolG X) = ∑ k, (X (yG k) (cartG (ikG k)) * (cYG K k)⁻¹) • MvPolynomial.X k := by
  unfold lpolG
  simp only [map_sum, map_smul, tauG_xvG, tvG, leadYG, Finset.smul_sum]
  conv_lhs => enter [2, w]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_smul]
  exact sum_sum_smul_ite_posG (fun w u => X w u) _ _ _

theorem tauG_LpolyG [CharZero K] (p : MvPolynomial (Fin 6) K) : tauG K (LpolyG K p) = p := by
  have h : (tauG K).comp (LpolyG K) = AlgHom.id K (MvPolynomial (Fin 6) K) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, LpolyG, MvPolynomial.aeval_X, tauG_lpolG]
    simp only [adG_yG_lead]
    rw [Finset.sum_eq_single j]
    · rw [ite_pos' rfl, mul_inv_cancel₀ (cYG_ne_zero j), one_smul]
    · intro k _ hk
      rw [ite_neg' (Ne.symm hk), zero_mul, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact congrArg (fun f : MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 6) K => f p) h

/-- **The symbol map is injective.** -/
theorem LpolyG_injective [CharZero K] : Function.Injective (LpolyG K) :=
  Function.LeftInverse.injective tauG_LpolyG

/-! ### Homogeneous components -/

theorem hcG_totalDegree_ne_zero {σ : Type*} (p : MvPolynomial σ K) (hp : p ≠ 0) :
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

theorem totalDegree_le_of_hcG {σ : Type*} (p : MvPolynomial σ K) (k : ℕ)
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

theorem eq_zero_of_hc_zeroG {σ : Type*} (p : MvPolynomial σ K) (hp : p.totalDegree ≤ 0)
    (h : MvPolynomial.homogeneousComponent 0 p = 0) : p = 0 := by
  by_contra hne
  have h0 : p.totalDegree = 0 := Nat.le_zero.mp hp
  have := hcG_totalDegree_ne_zero p hne
  rw [h0] at this
  exact this h

/-! ### Independence in the degree `0` -/

/-- If the quantisation of a polynomial of degree at most `k` has degree at most `k - 1` on the
vacuum, then the polynomial has no component of degree `k`. -/
theorem QuMG_lead [CharZero K] (lam : Fin 3 → K) (k : ℕ) (p : MvPolynomial (Fin 6) K)
    (hp : p.totalDegree ≤ k) (h : repG lam (QuMG K p) vac ∈ Fle K DimG 0 ((k : ℤ) - 1)) :
    MvPolynomial.homogeneousComponent k p = 0 := by
  have h1 := QuMG_top lam k p hp
  have h2 : ftm (LpolyG K (MvPolynomial.homogeneousComponent k p)) 1
      ∈ Fle K DimG 0 ((k : ℤ) - 1) := by
    have := Submodule.sub_mem _ h h1
    rwa [sub_sub_cancel] at this
  have h3 := eq_zero_of_isHomogeneous_of_mem_Fle k _
    (LpolyG_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k p)) h2
  exact LpolyG_injective (h3.trans (map_zero _).symm)

/-- **The quantisation map is injective on the vacuum.** -/
theorem QuMG_vac_injective [CharZero K] (lam : Fin 3 → K) (p : MvPolynomial (Fin 6) K)
    (h : repG lam (QuMG K p) vac = 0) : p = 0 := by
  by_contra hp
  refine hcG_totalDegree_ne_zero p hp (QuMG_lead lam _ p le_rfl ?_)
  rw [h]
  exact Submodule.zero_mem _

/-! ### Independence in the degree `-1` -/

/-- The leading variable `y(V q true, H)` of `V q true` (odd). -/
def leadVG (q : W7) : Var DimG 0 := (posG (.V q true), posG (cartG 2))

theorem pv_leadVG (q : W7) : pv (leadVG q) = true := by
  show pvG (.V q true) (cartG 2) = true
  rw [pvG_eq, gparG_cartG]
  rfl

/-- `y(V q₀ true, H)` occurs in `Y_{V q true}` (with the coefficient `1`) only for `q = q₀`. -/
theorem adG_V_lead [CharZero K] (q q₀ : W7) :
    adG K (.V q true) (.V q₀ true) (cartG 2) = if q = q₀ then 1 else 0 := by
  rw [adG_cart_right]
  by_cases h : q = q₀
  · subst h
    rw [ite_pos' rfl, ite_pos' rfl]
    have e : wZG (2 : Fin 3).val (posNG (.V q true)) = -1 := wZG_two_V q
    simp only [wtStG, e]
    push_cast
    ring
  · rw [ite_neg' (fun e => h (GenG.V.inj e).1.symm), ite_neg' h]

theorem d_odd_ftm_oneG {v : Var DimG 0} (hv : pv v = true) (P : MvPolynomial (BVar DimG 0) K) :
    d v (ftm P (1 : ExteriorAlgebra K (FVar DimG 0 → K))) = 0 := by
  rw [d_of_odd hv]
  show dF _ (Fock.tmul P 1) = 0
  rw [dF_tmul, CliffordAlgebra.contractLeft_one, Fock.tmul_zero]

/-- The annihilation operator of the leading variable of `V q₀ true` picks the term of `q₀`. -/
theorem d_lead_ellG [CharZero K] (q q₀ : W7) (P : MvPolynomial (BVar DimG 0) K) :
    d (leadVG q₀) (ellG (adG K (.V q true)) (ftm P 1)) = if q = q₀ then ftm P 1 else 0 := by
  have key : ∀ w u : GenG,
      d (leadVG q₀) ((adG K (.V q true) w u • y ((posG w, posG u) : Var DimG 0)) (ftm P 1))
        = if leadVG q₀ = ((posG w, posG u) : Var DimG 0) then adG K (.V q true) w u • ftm P 1
          else 0 := by
    intro w u
    rw [LinearMap.smul_apply, map_smul, d_y_apply', d_odd_ftm_oneG (pv_leadVG q₀), map_zero,
      smul_zero, zero_add, smul_ite, smul_zero]
  unfold ellG
  simp only [LinearMap.sum_apply, map_sum, key]
  rw [leadVG, sum_sum_ite_posG (fun w u => adG K (.V q true) w u • ftm P 1), adG_V_lead]
  split_ifs <;> simp

/-- If a combination `∑_q V q true · QuMG (p q) · vac`, with polynomials of degree at most `k`, has
degree at most `k`, then no `p q` has a component of degree `k`. -/
theorem QuOG_lead [CharZero K] (lam : Fin 3 → K) (k : ℕ) (p : W7 → MvPolynomial (Fin 6) K)
    (hp : ∀ q, (p q).totalDegree ≤ k)
    (h : ∑ q, ThetaG lam (adG K (.V q true)) (repG lam (QuMG K (p q)) vac)
      ∈ Fle K DimG 0 (k : ℤ)) (q₀ : W7) :
    MvPolynomial.homogeneousComponent k (p q₀) = 0 := by
  classical
  have dec : ∀ q : W7,
      d (leadVG q₀) (ThetaG lam (adG K (.V q true)) (repG lam (QuMG K (p q)) vac))
        - (if q = q₀ then ftm (LpolyG K (MvPolynomial.homogeneousComponent k (p q))) 1 else 0)
      ∈ Fle K DimG 0 ((k : ℤ) - 1) := by
    intro q
    have hv : repG lam (QuMG K (p q)) vac ∈ Fle K DimG 0 (k : ℤ) :=
      Fle_mono (by exact_mod_cast hp q) (QuMG_mem_Fle lam (p q))
    have htop := QuMG_top lam k (p q) (hp q)
    have e : ThetaG lam (adG K (.V q true)) (repG lam (QuMG K (p q)) vac)
        = (ThetaG lam (adG K (.V q true)) - ellG (adG K (.V q true)))
            (repG lam (QuMG K (p q)) vac)
          + ellG (adG K (.V q true)) (repG lam (QuMG K (p q)) vac
            - ftm (LpolyG K (MvPolynomial.homogeneousComponent k (p q))) 1)
          + ellG (adG K (.V q true))
            (ftm (LpolyG K (MvPolynomial.homogeneousComponent k (p q))) 1) := by
      rw [LinearMap.sub_apply, map_sub]
      abel
    have t1 := opLe_d (K := K) (leadVG q₀) _ _ (opLe_ThetaG_sub_ellG lam (isLowG_V q) _ _ hv)
    have t2 := opLe_d (K := K) (leadVG q₀) _ _ (opLe_ellG (adG K (.V q true)) _ _ htop)
    have e1 : (k : ℤ) + 0 + -1 = (k : ℤ) - 1 := by ring
    have e2 : (k : ℤ) - 1 + 1 + -1 = (k : ℤ) - 1 := by ring
    rw [e1] at t1
    rw [e2] at t2
    rw [e, map_add, map_add, d_lead_ellG, add_sub_cancel_right]
    exact Submodule.add_mem _ t1 t2
  have hd := opLe_d (K := K) (leadVG q₀) _ _ h
  rw [map_sum] at hd
  have hsum : ∑ q : W7,
      (d (leadVG q₀) (ThetaG lam (adG K (.V q true)) (repG lam (QuMG K (p q)) vac))
        - (if q = q₀ then ftm (LpolyG K (MvPolynomial.homogeneousComponent k (p q))) 1 else 0))
      ∈ Fle K DimG 0 ((k : ℤ) - 1) := Submodule.sum_mem _ fun q _ => dec q
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ q₀, ite_pos' (Finset.mem_univ _)]
    at hsum
  have e' : (k : ℤ) + -1 = (k : ℤ) - 1 := by ring
  rw [e'] at hd
  have h2 : ftm (LpolyG K (MvPolynomial.homogeneousComponent k (p q₀))) 1
      ∈ Fle K DimG 0 ((k : ℤ) - 1) := by
    have := Submodule.sub_mem _ hd hsum
    rwa [sub_sub_cancel] at this
  have h3 := eq_zero_of_isHomogeneous_of_mem_Fle k _
    (LpolyG_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k (p q₀))) h2
  exact LpolyG_injective (h3.trans (map_zero _).symm)

theorem QuOG_vac_injective_deg [CharZero K] (lam : Fin 3 → K) :
    ∀ (k : ℕ) (p : W7 → MvPolynomial (Fin 6) K), (∀ q, (p q).totalDegree ≤ k) →
      ∑ q, ThetaG lam (adG K (.V q true)) (repG lam (QuMG K (p q)) vac) = 0 → ∀ q, p q = 0 := by
  intro k
  induction k with
  | zero =>
    intro p hp h q
    refine eq_zero_of_hc_zeroG (p q) (hp q) (QuOG_lead lam 0 p hp ?_ q)
    rw [h]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro p hp h
    refine ih p (fun q => totalDegree_le_of_hcG (p q) k (hp q) (QuOG_lead lam (k + 1) p hp ?_ q)) h
    rw [h]
    exact Submodule.zero_mem _

/-- **Independence in the degree `-1` in the model.** -/
theorem QuOG_vac_injective [CharZero K] (lam : Fin 3 → K) (p : W7 → MvPolynomial (Fin 6) K)
    (h : ∑ q, ThetaG lam (adG K (.V q true)) (repG lam (QuMG K (p q)) vac) = 0) : p = 0 := by
  funext q
  exact QuOG_vac_injective_deg lam (Finset.univ.sup fun q => (p q).totalDegree) p
    (fun q => Finset.le_sup (f := fun q => (p q).totalDegree) (Finset.mem_univ q)) h q

/-! ### Linear independence in the Verma module -/

/-- `vermaGToModel`, as a `K`-linear map to the Fock space. -/
noncomputable def vermaFockG [CharZero K] (lam : Fin 3 → K) : VermaG lam →ₗ[K] Fock K DimG 0 :=
  (toModelG lam).symm.toLinearMap ∘ₗ (vermaGToModel lam).restrictScalars K

theorem vermaFockG_smul_hwvG [CharZero K] (lam : Fin 3 → K) (x : UG K) :
    vermaFockG lam (x • hwvG lam) = repG lam x vac := by
  simp only [vermaFockG, LinearMap.coe_comp, Function.comp_apply, LinearMap.restrictScalars_apply,
    vermaGToModel_smul_hwvG, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-- `p ↦ QuMG p · vac`. -/
noncomputable def vacMapG [CharZero K] (lam : Fin 3 → K) :
    MvPolynomial (Fin 6) K →ₗ[K] Fock K DimG 0 where
  toFun p := repG lam (QuMG K p) vac
  map_add' p p' := by simp only [map_add, LinearMap.add_apply]
  map_smul' c p := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- `p ↦ ∑_q V q true · QuMG (p q) · vac`. -/
noncomputable def vacMapOG [CharZero K] (lam : Fin 3 → K) :
    (W7 → MvPolynomial (Fin 6) K) →ₗ[K] Fock K DimG 0 where
  toFun p := ∑ q, ThetaG lam (adG K (.V q true)) (repG lam (QuMG K (p q)) vac)
  map_add' p p' := by
    simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum, RingHom.id_apply]

/-- **PBW independence in the degree `0`.** The vectors `QuG K n • v_λ` are linearly
independent. -/
theorem linearIndependent_QuG [CharZero K] (lam : Fin 3 → K) :
    LinearIndependent K (fun n : Fin 6 → ℕ => QuG K n • hwvG lam) := by
  refine LinearIndependent.of_comp (vermaFockG lam) ?_
  have hker : LinearMap.ker (vacMapG lam) = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun p hp => QuMG_vac_injective lam p hp
  have h1 := (MvPolynomial.basisMonomials (Fin 6) K).linearIndependent.map' (vacMapG lam) hker
  have h2 := h1.comp (Finsupp.equivFunOnFinite.symm : (Fin 6 → ℕ) → (Fin 6 →₀ ℕ))
    Finsupp.equivFunOnFinite.symm.injective
  have e : (⇑(vermaFockG lam) ∘ fun n : Fin 6 → ℕ => QuG K n • hwvG lam)
      = (⇑(vacMapG lam) ∘ ⇑(MvPolynomial.basisMonomials (Fin 6) K)) ∘
        (Finsupp.equivFunOnFinite.symm : (Fin 6 → ℕ) → (Fin 6 →₀ ℕ)) := by
    funext n
    simp only [Function.comp_apply, vermaFockG_smul_hwvG, MvPolynomial.coe_basisMonomials,
      vacMapG, LinearMap.coe_mk, AddHom.coe_mk, QuMG_monomial, Finsupp.coe_equivFunOnFinite_symm]
  rw [e]
  exact h2

/-- **PBW independence in the degree `-1`.** The vectors `V q true • QuG K n • v_λ` are linearly
independent. -/
theorem linearIndependent_VQuG [CharZero K] (lam : Fin 3 → K) :
    LinearIndependent K (fun qn : W7 × (Fin 6 → ℕ) =>
      genG K (.V qn.1 true) • QuG K qn.2 • hwvG lam) := by
  classical
  refine LinearIndependent.of_comp (vermaFockG lam) ?_
  have hker : LinearMap.ker (vacMapOG lam) = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun p hp => QuOG_vac_injective lam p hp
  have h1 := (Pi.basis fun _ : W7 => MvPolynomial.basisMonomials (Fin 6) K).linearIndependent.map'
    (vacMapOG lam) hker
  let g : W7 × (Fin 6 → ℕ) → (Σ _ : W7, Fin 6 →₀ ℕ) :=
    fun qn => ⟨qn.1, Finsupp.equivFunOnFinite.symm qn.2⟩
  have hg : Function.Injective g := by
    rintro ⟨q, n⟩ ⟨q', n'⟩ h
    simp only [g, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    rw [Finsupp.equivFunOnFinite.symm.injective (eq_of_heq h)]
  have h2 := h1.comp g hg
  have e : (⇑(vermaFockG lam) ∘ fun qn : W7 × (Fin 6 → ℕ) =>
        genG K (.V qn.1 true) • QuG K qn.2 • hwvG lam)
      = (⇑(vacMapOG lam) ∘ ⇑(Pi.basis fun _ : W7 => MvPolynomial.basisMonomials (Fin 6) K)) ∘
        g := by
    funext qn
    obtain ⟨q, n⟩ := qn
    simp only [Function.comp_apply, g, Pi.basis_apply, MvPolynomial.coe_basisMonomials, vacMapOG,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_smul, vermaFockG_smul_hwvG, map_mul, Module.End.mul_apply, repG_genG]
    rw [Finset.sum_eq_single q]
    · rw [Pi.single_eq_same, QuMG_monomial, Finsupp.coe_equivFunOnFinite_symm]
    · intro q' _ hq'
      rw [Pi.single_eq_of_ne hq', map_zero, map_zero, LinearMap.zero_apply, map_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e]
  exact h2

end OddSingularVector
