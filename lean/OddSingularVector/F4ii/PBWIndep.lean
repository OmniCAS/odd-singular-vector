/-
**Poincaré–Birkhoff–Witt independence for the Verma module of `F(4)`, row (ii), in the degrees `0` and
`-1`**, by leading terms in the Fock model (`F4ii/Model.lean`). This follows `F4/PBWIndep.lean`, whose
general lemmas (`adF_cart_right`, `hcF_totalDegree_ne_zero`, `totalDegree_le_of_hcF`,
`eq_zero_of_hc_zeroF`) are reused.

* The symbol map `LpolyFii` (the variable `k` goes to `Y_k = lpolFii (adF K (yFii k))`) is injective: the
  variable `leadYFii k = y(yFii k, cartF (ikFii k))` occurs in `Y_k` with the coefficient
  `cYFii k = -wt_{ikFii k}(yFii k) ≠ 0` and in no other `Y_j` (`adF_yFii_lead`), which gives a left inverse
  `tauFii` (`tauFii_LpolyFii`).
* `QuMFii_vac_injective`: `QuMFii p · vac = 0` only for `p = 0`.
* `QuOFii_vac_injective`: `∑_q vLowFii q · QuMFii (p q) · vac = 0` only for `p = 0`: the annihilation
  operator of the odd variable `leadVFii q₀ = y(vLowFii q₀, T 0 0)` picks the term of `q₀`, with the
  coefficient `½ = -wt_0(vLowFii q₀)` (`d_lead_ellFii`, from `adF_V_leadFii`).
* `linearIndependent_QuFii`, `linearIndependent_VQuFii`: **the vectors `QuFii K n • v_λ`, resp.
  `vLowFii b d • QuFii K n • v_λ`, of the Verma module of row (ii) are linearly independent** (for every
  `λ`), by their images under `vermaFiiToModel`.
-/
import OddSingularVector.F4ii.PBWTop
import OddSingularVector.F4.PBWIndep

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K]

/-! ### The leading variables of the degree-0 letters -/

/-- The Cartan element used for the leading variable of `yFii k` (one with `wt_i(yFii k) ≠ 0`). -/
def ikFii : Fin 5 → Fin 4 := ![1, 2, 3, 1, 1]

/-- The leading variable `y(yFii k, cartF (ikFii k))` of `yFii k` (even). -/
def leadYFii (k : Fin 5) : Var DimFii 0 := (posFii (yFii k), posFii (cartF (ikFii k)))

variable (K) in
/-- The coefficient of the leading variable in `Y_k`: `-wt_{ikFii k}(yFii k)`. -/
def cYFii (k : Fin 5) : K := -wtStF K (ikFii k) (yFii k)

theorem cYFii_ne_zero [CharZero K] (k : Fin 5) : cYFii K k ≠ 0 := by
  have h : wZF (ikFii k).val (posNF (yFii k)) ≠ 0 := by
    fin_cases k <;> decide
  simp only [cYFii, wtStF, neg_ne_zero]
  exact div_ne_zero (Int.cast_ne_zero.mpr h) two_ne_zero

theorem pv_leadYFii (k : Fin 5) : pv (leadYFii k) = false := by
  show pvFii (yFii k) (cartF (ikFii k)) = false
  rw [pvFii_eq, gparF_yFii, gparF_cartF]
  rfl

/-- `y(yFii k, cartF (ikFii k))` occurs in `Y_j` only for `j = k`. -/
theorem adF_yFii_lead [CharZero K] (j k : Fin 5) :
    adF K (yFii j) (yFii k) (cartF (ikFii k)) = if j = k then cYFii K k else 0 := by
  rw [adF_cart_right]
  by_cases h : j = k
  · subst h
    rw [ite_pos' rfl, ite_pos' rfl]
    rfl
  · rw [ite_neg' (fun e => h (yFii_injective e).symm), ite_neg' h]

/-! ### A left inverse of the symbol map -/

theorem sum_sum_ite_posFii {A : Type*} [AddCommMonoid A] (f : GenF → GenF → A) (a b : GenF) :
    ∑ w, ∑ u, (if ((posFii a, posFii b) : Var DimFii 0) = (posFii w, posFii u) then f w u else 0)
      = f a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [ite_pos' rfl]
    · intro u _ hu
      rw [ite_neg' fun e => hu (posFii_injective (congrArg Prod.snd e)).symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro w _ hw
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [ite_neg' fun e => hw (posFii_injective (congrArg Prod.fst e)).symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sum_sum_smul_ite_posFii {M : Type*} [AddCommGroup M] [Module K M] (f : GenF → GenF → K)
    (m : M) (a b : GenF) :
    ∑ w, ∑ u, f w u • (if ((posFii a, posFii b) : Var DimFii 0) = (posFii w, posFii u) then m else 0)
      = f a b • m := by
  simp only [smul_ite, smul_zero]
  exact sum_sum_ite_posFii (fun w u => f w u • m) a b

variable (K) in
/-- The images of the variables under the left inverse of the symbol map: the leading variable of
`yFii k` goes to `X_k / cYFii k`, the other variables to `0`. -/
noncomputable def tvFii (v : Var DimFii 0) : MvPolynomial (Fin 5) K :=
  ∑ k, if leadYFii k = v then (cYFii K k)⁻¹ • MvPolynomial.X k else 0

variable (K) in
/-- The left inverse of the symbol map. -/
noncomputable def tauFii : MvPolynomial (BVar DimFii 0) K →ₐ[K] MvPolynomial (Fin 5) K :=
  MvPolynomial.aeval (fun b => tvFii K b.1)

theorem tauFii_xvFii (w u : GenF) : tauFii K (xvFii K w u) = tvFii K (posFii w, posFii u) := by
  unfold xvFii
  split_ifs with h
  · rw [tauFii, MvPolynomial.aeval_X]
  · rw [map_zero, tvFii]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    refine ite_neg' (fun e => h ?_) _ _
    rw [← e]
    exact pv_leadYFii k

theorem tauFii_lpolFii (X : Matrix GenF GenF K) :
    tauFii K (lpolFii X)
      = ∑ k, (X (yFii k) (cartF (ikFii k)) * (cYFii K k)⁻¹) • MvPolynomial.X k := by
  unfold lpolFii
  simp only [map_sum, map_smul, tauFii_xvFii, tvFii, leadYFii, Finset.smul_sum]
  conv_lhs => enter [2, w]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_smul]
  exact sum_sum_smul_ite_posFii (fun w u => X w u) _ _ _

theorem tauFii_LpolyFii [CharZero K] (p : MvPolynomial (Fin 5) K) :
    tauFii K (LpolyFii K p) = p := by
  have h : (tauFii K).comp (LpolyFii K) = AlgHom.id K (MvPolynomial (Fin 5) K) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, LpolyFii, MvPolynomial.aeval_X, tauFii_lpolFii]
    simp only [adF_yFii_lead]
    rw [Finset.sum_eq_single j]
    · rw [ite_pos' rfl, mul_inv_cancel₀ (cYFii_ne_zero j), one_smul]
    · intro k _ hk
      rw [ite_neg' (Ne.symm hk), zero_mul, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact congrArg (fun f : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 5) K => f p) h

/-- **The symbol map is injective.** -/
theorem LpolyFii_injective [CharZero K] : Function.Injective (LpolyFii K) :=
  Function.LeftInverse.injective tauFii_LpolyFii

/-! ### Independence in the degree `0` -/

/-- If the quantisation of a polynomial of degree at most `k` has degree at most `k - 1` on the
vacuum, then the polynomial has no component of degree `k`. -/
theorem QuMFii_lead [CharZero K] (lam : Fin 4 → K) (k : ℕ) (p : MvPolynomial (Fin 5) K)
    (hp : p.totalDegree ≤ k) (h : repFii lam (QuMFii K p) vac ∈ Fle K DimFii 0 ((k : ℤ) - 1)) :
    MvPolynomial.homogeneousComponent k p = 0 := by
  have h1 := QuMFii_top lam k p hp
  have h2 : ftm (LpolyFii K (MvPolynomial.homogeneousComponent k p)) 1
      ∈ Fle K DimFii 0 ((k : ℤ) - 1) := by
    have := Submodule.sub_mem _ h h1
    rwa [sub_sub_cancel] at this
  have h3 := eq_zero_of_isHomogeneous_of_mem_Fle k _
    (LpolyFii_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k p)) h2
  exact LpolyFii_injective (h3.trans (map_zero _).symm)

/-- **The quantisation map is injective on the vacuum.** -/
theorem QuMFii_vac_injective [CharZero K] (lam : Fin 4 → K) (p : MvPolynomial (Fin 5) K)
    (h : repFii lam (QuMFii K p) vac = 0) : p = 0 := by
  by_contra hp
  refine hcF_totalDegree_ne_zero p hp (QuMFii_lead lam _ p le_rfl ?_)
  rw [h]
  exact Submodule.zero_mem _

/-! ### Independence in the degree `-1` -/

/-- The leading variable `y(vLowFii q.1 q.2, T 0 0)` of `vLowFii q.1 q.2` (odd). -/
def leadVFii (q : (Bool × Bool) × Bool) : Var DimFii 0 :=
  (posFii (vLowFii q.1 q.2), posFii (cartF 0))

theorem pv_leadVFii (q : (Bool × Bool) × Bool) : pv (leadVFii q) = true := by
  show pvFii (vLowFii q.1 q.2) (cartF 0) = true
  rw [pvFii_eq, gparF_cartF]
  rfl

/-- `y(vLowFii q₀, T 0 0)` occurs in `Y_{vLowFii q}` (with the coefficient `½ = -wt_0(vLowFii q)`) only
for `q = q₀`. -/
theorem adF_V_leadFii [CharZero K] (q q₀ : (Bool × Bool) × Bool) :
    adF K (vLowFii q.1 q.2) (vLowFii q₀.1 q₀.2) (cartF 0) = if q = q₀ then (2 : K)⁻¹ else 0 := by
  rw [adF_cart_right]
  by_cases h : q = q₀
  · subst h
    rw [ite_pos' rfl, ite_pos' rfl]
    have e : wZF (0 : Fin 4).val (posNF (vLowFii q.1 q.2)) = -1 := wZF_zero_vLowFii q.1 q.2
    simp only [wtStF, e]
    push_cast
    ring
  · rw [ite_neg' h]
    refine ite_neg' (fun e => h ?_) _ _
    obtain ⟨e1, e2⟩ := vLowFii_injective e
    exact Prod.ext e1.symm e2.symm

theorem d_odd_ftm_oneFii {v : Var DimFii 0} (hv : pv v = true)
    (P : MvPolynomial (BVar DimFii 0) K) :
    d v (ftm P (1 : ExteriorAlgebra K (FVar DimFii 0 → K))) = 0 := by
  rw [d_of_odd hv]
  show dF _ (Fock.tmul P 1) = 0
  rw [dF_tmul, CliffordAlgebra.contractLeft_one, Fock.tmul_zero]

/-- The annihilation operator of the leading variable of `vLowFii q₀` picks the term of `q₀`. -/
theorem d_lead_ellFii [CharZero K] (q q₀ : (Bool × Bool) × Bool) (P : MvPolynomial (BVar DimFii 0) K) :
    d (leadVFii q₀) (ellFii (adF K (vLowFii q.1 q.2)) (ftm P 1))
      = if q = q₀ then (2 : K)⁻¹ • ftm P 1 else 0 := by
  have key : ∀ w u : GenF,
      d (leadVFii q₀) ((adF K (vLowFii q.1 q.2) w u • y ((posFii w, posFii u) : Var DimFii 0))
          (ftm P 1))
        = if leadVFii q₀ = ((posFii w, posFii u) : Var DimFii 0) then
            adF K (vLowFii q.1 q.2) w u • ftm P 1 else 0 := by
    intro w u
    rw [LinearMap.smul_apply, map_smul, d_y_apply', d_odd_ftm_oneFii (pv_leadVFii q₀), map_zero,
      smul_zero, zero_add, smul_ite, smul_zero]
  unfold ellFii
  simp only [LinearMap.sum_apply, map_sum, key]
  rw [leadVFii, sum_sum_ite_posFii (fun w u => adF K (vLowFii q.1 q.2) w u • ftm P 1),
    adF_V_leadFii]
  split_ifs <;> simp

/-- If a combination `∑_q vLowFii q · QuMFii (p q) · vac`, with polynomials of degree at most `k`, has
degree at most `k`, then no `p q` has a component of degree `k`. -/
theorem QuOFii_lead [CharZero K] (lam : Fin 4 → K) (k : ℕ)
    (p : (Bool × Bool) × Bool → MvPolynomial (Fin 5) K) (hp : ∀ q, (p q).totalDegree ≤ k)
    (h : ∑ q, ThetaFii lam (adF K (vLowFii q.1 q.2)) (repFii lam (QuMFii K (p q)) vac)
      ∈ Fle K DimFii 0 (k : ℤ)) (q₀ : (Bool × Bool) × Bool) :
    MvPolynomial.homogeneousComponent k (p q₀) = 0 := by
  classical
  have dec : ∀ q : (Bool × Bool) × Bool,
      d (leadVFii q₀) (ThetaFii lam (adF K (vLowFii q.1 q.2)) (repFii lam (QuMFii K (p q)) vac))
        - (if q = q₀ then
            (2 : K)⁻¹ • ftm (LpolyFii K (MvPolynomial.homogeneousComponent k (p q))) 1 else 0)
      ∈ Fle K DimFii 0 ((k : ℤ) - 1) := by
    intro q
    have hv : repFii lam (QuMFii K (p q)) vac ∈ Fle K DimFii 0 (k : ℤ) :=
      Fle_mono (by exact_mod_cast hp q) (QuMFii_mem_Fle lam (p q))
    have htop := QuMFii_top lam k (p q) (hp q)
    have e : ThetaFii lam (adF K (vLowFii q.1 q.2)) (repFii lam (QuMFii K (p q)) vac)
        = (ThetaFii lam (adF K (vLowFii q.1 q.2)) - ellFii (adF K (vLowFii q.1 q.2)))
            (repFii lam (QuMFii K (p q)) vac)
          + ellFii (adF K (vLowFii q.1 q.2)) (repFii lam (QuMFii K (p q)) vac
            - ftm (LpolyFii K (MvPolynomial.homogeneousComponent k (p q))) 1)
          + ellFii (adF K (vLowFii q.1 q.2))
            (ftm (LpolyFii K (MvPolynomial.homogeneousComponent k (p q))) 1) := by
      rw [LinearMap.sub_apply, map_sub]
      abel
    have t1 := opLe_d (K := K) (leadVFii q₀) _ _
      (opLe_ThetaFii_sub_ellFii lam (isLowFii_vLowFii q.1 q.2) _ _ hv)
    have t2 := opLe_d (K := K) (leadVFii q₀) _ _ (opLe_ellFii (adF K (vLowFii q.1 q.2)) _ _ htop)
    have e1 : (k : ℤ) + 0 + -1 = (k : ℤ) - 1 := by ring
    have e2 : (k : ℤ) - 1 + 1 + -1 = (k : ℤ) - 1 := by ring
    rw [e1] at t1
    rw [e2] at t2
    rw [e, map_add, map_add, d_lead_ellFii, add_sub_cancel_right]
    exact Submodule.add_mem _ t1 t2
  have hd := opLe_d (K := K) (leadVFii q₀) _ _ h
  rw [map_sum] at hd
  have hsum : ∑ q : (Bool × Bool) × Bool,
      (d (leadVFii q₀) (ThetaFii lam (adF K (vLowFii q.1 q.2)) (repFii lam (QuMFii K (p q)) vac))
        - (if q = q₀ then
            (2 : K)⁻¹ • ftm (LpolyFii K (MvPolynomial.homogeneousComponent k (p q))) 1 else 0))
      ∈ Fle K DimFii 0 ((k : ℤ) - 1) := Submodule.sum_mem _ fun q _ => dec q
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ q₀, ite_pos' (Finset.mem_univ _)]
    at hsum
  have e' : (k : ℤ) + -1 = (k : ℤ) - 1 := by ring
  rw [e'] at hd
  have h2 : (2 : K)⁻¹ • ftm (LpolyFii K (MvPolynomial.homogeneousComponent k (p q₀))) 1
      ∈ Fle K DimFii 0 ((k : ℤ) - 1) := by
    have := Submodule.sub_mem _ hd hsum
    rwa [sub_sub_cancel] at this
  have h2' := Submodule.smul_mem _ (2 : K) h2
  rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at h2'
  have h3 := eq_zero_of_isHomogeneous_of_mem_Fle k _
    (LpolyFii_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k (p q₀))) h2'
  exact LpolyFii_injective (h3.trans (map_zero _).symm)

theorem QuOFii_vac_injective_deg [CharZero K] (lam : Fin 4 → K) :
    ∀ (k : ℕ) (p : (Bool × Bool) × Bool → MvPolynomial (Fin 5) K), (∀ q, (p q).totalDegree ≤ k) →
      ∑ q, ThetaFii lam (adF K (vLowFii q.1 q.2)) (repFii lam (QuMFii K (p q)) vac) = 0 →
        ∀ q, p q = 0 := by
  intro k
  induction k with
  | zero =>
    intro p hp h q
    refine eq_zero_of_hc_zeroF (p q) (hp q) (QuOFii_lead lam 0 p hp ?_ q)
    rw [h]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro p hp h
    refine ih p (fun q => totalDegree_le_of_hcF (p q) k (hp q)
      (QuOFii_lead lam (k + 1) p hp ?_ q)) h
    rw [h]
    exact Submodule.zero_mem _

/-- **Independence in the degree `-1` in the model.** -/
theorem QuOFii_vac_injective [CharZero K] (lam : Fin 4 → K)
    (p : (Bool × Bool) × Bool → MvPolynomial (Fin 5) K)
    (h : ∑ q, ThetaFii lam (adF K (vLowFii q.1 q.2)) (repFii lam (QuMFii K (p q)) vac) = 0) :
    p = 0 := by
  funext q
  exact QuOFii_vac_injective_deg lam (Finset.univ.sup fun q => (p q).totalDegree) p
    (fun q => Finset.le_sup (f := fun q => (p q).totalDegree) (Finset.mem_univ q)) h q

/-! ### Linear independence in the Verma module -/

/-- `vermaFiiToModel`, as a `K`-linear map to the Fock space. -/
noncomputable def vermaFockFii [CharZero K] (lam : Fin 4 → K) :
    VermaFii lam →ₗ[K] Fock K DimFii 0 :=
  (toModelFii lam).symm.toLinearMap ∘ₗ (vermaFiiToModel lam).restrictScalars K

theorem vermaFockFii_smul_hwvFii [CharZero K] (lam : Fin 4 → K) (x : UF4 K) :
    vermaFockFii lam (x • hwvFii lam) = repFii lam x vac := by
  simp only [vermaFockFii, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.restrictScalars_apply, vermaFiiToModel_smul_hwvFii, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

/-- `p ↦ QuMFii p · vac`. -/
noncomputable def vacMapFii [CharZero K] (lam : Fin 4 → K) :
    MvPolynomial (Fin 5) K →ₗ[K] Fock K DimFii 0 where
  toFun p := repFii lam (QuMFii K p) vac
  map_add' p p' := by simp only [map_add, LinearMap.add_apply]
  map_smul' c p := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- `p ↦ ∑_q vLowFii q · QuMFii (p q) · vac`. -/
noncomputable def vacMapOFii [CharZero K] (lam : Fin 4 → K) :
    ((Bool × Bool) × Bool → MvPolynomial (Fin 5) K) →ₗ[K] Fock K DimFii 0 where
  toFun p := ∑ q, ThetaFii lam (adF K (vLowFii q.1 q.2)) (repFii lam (QuMFii K (p q)) vac)
  map_add' p p' := by
    simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum, RingHom.id_apply]

/-- **PBW independence in the degree `0`.** The vectors `QuFii K n • v_λ` are linearly independent. -/
theorem linearIndependent_QuFii [CharZero K] (lam : Fin 4 → K) :
    LinearIndependent K (fun n : Fin 5 → ℕ => QuFii K n • hwvFii lam) := by
  refine LinearIndependent.of_comp (vermaFockFii lam) ?_
  have hker : LinearMap.ker (vacMapFii lam) = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun p hp => QuMFii_vac_injective lam p hp
  have h1 := (MvPolynomial.basisMonomials (Fin 5) K).linearIndependent.map' (vacMapFii lam) hker
  have h2 := h1.comp (Finsupp.equivFunOnFinite.symm : (Fin 5 → ℕ) → (Fin 5 →₀ ℕ))
    Finsupp.equivFunOnFinite.symm.injective
  have e : (⇑(vermaFockFii lam) ∘ fun n : Fin 5 → ℕ => QuFii K n • hwvFii lam)
      = (⇑(vacMapFii lam) ∘ ⇑(MvPolynomial.basisMonomials (Fin 5) K)) ∘
        (Finsupp.equivFunOnFinite.symm : (Fin 5 → ℕ) → (Fin 5 →₀ ℕ)) := by
    funext n
    simp only [Function.comp_apply, vermaFockFii_smul_hwvFii, MvPolynomial.coe_basisMonomials,
      vacMapFii, LinearMap.coe_mk, AddHom.coe_mk, QuMFii_monomial,
      Finsupp.coe_equivFunOnFinite_symm]
  rw [e]
  exact h2

/-- **PBW independence in the degree `-1`.** The vectors `vLowFii b d • QuFii K n • v_λ` are linearly
independent. -/
theorem linearIndependent_VQuFii [CharZero K] (lam : Fin 4 → K) :
    LinearIndependent K (fun q : (Bool × Bool) × Bool × (Fin 5 → ℕ) =>
      genF K (vLowFii q.1 q.2.1) • QuFii K q.2.2 • hwvFii lam) := by
  classical
  refine LinearIndependent.of_comp (vermaFockFii lam) ?_
  have hker : LinearMap.ker (vacMapOFii lam) = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun p hp => QuOFii_vac_injective lam p hp
  have h1 := (Pi.basis fun _ : (Bool × Bool) × Bool =>
    MvPolynomial.basisMonomials (Fin 5) K).linearIndependent.map' (vacMapOFii lam) hker
  let g : (Bool × Bool) × Bool × (Fin 5 → ℕ) → (Σ _ : (Bool × Bool) × Bool, Fin 5 →₀ ℕ) :=
    fun q => ⟨(q.1, q.2.1), Finsupp.equivFunOnFinite.symm q.2.2⟩
  have hg : Function.Injective g := by
    rintro ⟨b, d, n⟩ ⟨b', d', n'⟩ h
    simp only [g, Sigma.mk.inj_iff, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    rw [Finsupp.equivFunOnFinite.symm.injective (eq_of_heq h)]
  have h2 := h1.comp g hg
  have e : (⇑(vermaFockFii lam) ∘ fun q : (Bool × Bool) × Bool × (Fin 5 → ℕ) =>
        genF K (vLowFii q.1 q.2.1) • QuFii K q.2.2 • hwvFii lam)
      = (⇑(vacMapOFii lam) ∘ ⇑(Pi.basis fun _ : (Bool × Bool) × Bool =>
          MvPolynomial.basisMonomials (Fin 5) K)) ∘ g := by
    funext q
    obtain ⟨b, d, n⟩ := q
    simp only [Function.comp_apply, g, Pi.basis_apply, MvPolynomial.coe_basisMonomials, vacMapOFii,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_smul, vermaFockFii_smul_hwvFii, map_mul, Module.End.mul_apply, repFii_genF]
    rw [Finset.sum_eq_single (b, d)]
    · rw [Pi.single_eq_same, QuMFii_monomial, Finsupp.coe_equivFunOnFinite_symm]
    · intro q' _ hq'
      rw [Pi.single_eq_of_ne hq', map_zero, map_zero, LinearMap.zero_apply, map_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e]
  exact h2

end OddSingularVector
