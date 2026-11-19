/-
Off the hyperplane `2 (λ + ρ, β) = (β, β)` there is no singular vector of weight `λ - β`.

The Casimir-type operator `Cas (Sall odd)` of all the indices acts on the image of the Verma module
in the model by the scalar `Hval (hatv λ)` of the vacuum (`Cas_repO`). On a vector of weight `μ`
annihilated by all the raising operators `F_{j,i}` it acts by `Hval (hatv μ)` (`Cas_apply`). The
raising operators `F_{j,i}` are, up to a sign, the operators of the positive generators
(`ThF_up_of_primitive`), so a vector of `M(λ)` of weight `μ` annihilated by `n⁺` has image `0` in
the model when the two scalars differ; on the vectors of `δ`-degree `-1` the map to the model is
injective (`inj_Zs`), so the vector is `0` (`eq_zero_of_Hval_ne`).

The differences of the scalars are `-4` times the left-hand sides of the atypicality conditions
(`Hval_shiftPlus`, `Hval_shift`, `Hval_shiftZero`), which gives the three statements
`primitive_eq_zero_plus`, `primitive_eq_zero_minus`, `primitive_eq_zero_zero`, and the statements
for homomorphisms (`hom_eq_zero_of_primitive`).
-/
import OddSingularVector.OSP.ChainDeriv
import OddSingularVector.OSP.ChainUnique

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The raising operators on a primitive vector of the model -/

/-- A vector of the model annihilated by the operators of the positive generators is annihilated
by every raising operator `F_{j,i}` (`j` before `i`) between indices of `Sall odd`. -/
theorem ThF_up_of_primitive (odd : Bool) (lam : Idx N M → K) {W : Fock K (DV N M) 0}
    (h : ∀ e : Gen N M, IsPos e → Theta lam (mat K odd e) W = 0) {j i : IdxO N M}
    (hj : j ∈ Sall odd) (hi : i ∈ Sall odd) (hlt : (posV j : Idx (DV N M) 0) < posV i) :
    ThF lam j i W = 0 := by
  unfold ThF
  rcases j with _ | ⟨_ | _, b⟩ <;> rcases i with _ | ⟨_ | _, a⟩
  · exact absurd hlt (lt_irrefl _)
  · exact absurd hlt (lt_asymm (posV_lt_nf a))
  · -- `j = none`, `i = some (true, a)`
    cases odd with
    | false => exact absurd rfl ((mem_Sall_iff false _).mp hj rfl)
    | true =>
      rw [FM_nt, map_smul, LinearMap.smul_apply, h (.Rp a) trivial, smul_zero]
  · -- `j = some (false, b)`, `i = none`
    cases odd with
    | false => exact absurd rfl ((mem_Sall_iff false _).mp hi rfl)
    | true => rw [FM_fn, h (.Rp b) trivial]
  · rw [FM_ff odd b a]
    exact h (.T b a) ((posV_lt_ff a b).mp hlt)
  · rw [FM_ft odd b a]
    exact h (.P b a) trivial
  · exact absurd hlt (lt_asymm (posV_lt_tn b))
  · exact absurd hlt (lt_asymm (posV_lt_tf b a))
  · rw [FM_tt odd b a, map_smul, LinearMap.smul_apply, h (.T a b) ((posV_lt_tt a b).mp hlt),
      smul_zero]

/-! ### The Casimir argument -/

/-- **A primitive vector of weight `μ` of `δ`-degree `-1` vanishes when the Casimir scalars of `λ`
and `μ` differ.** -/
theorem eq_zero_of_Hval_ne [CharZero K] (odd : Bool) (lam mu : Idx N M → K)
    (hmu : lamD mu = lamD lam - 1) {w : VermaO odd lam} (hw : IsPrimitiveO K odd N M w)
    (hwt : HasWeightO K odd mu w)
    (hne : Hval (Sall odd) (hatv lam) ≠ Hval (Sall odd) (hatv mu)) : w = 0 := by
  -- the vector has `δ`-degree `-1`
  have hC : Cd K N M odd • w = (lamD lam - 1) • w := by
    rw [Cd_smul_of_weight odd hwt, hmu]
  obtain ⟨P, hP⟩ := verma_deg_neg_one odd lam hC
  have hZ : w ∈ Zs odd lam (-1) := by
    rw [hP]
    exact family_mem_Zs odd lam P
  -- write it as `u • v_λ⁺`
  obtain ⟨u, hu⟩ : ∃ u : UO K odd N M, w = u • hwvO odd lam := by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    refine ⟨u, ?_⟩
    unfold hwvO
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [hu] at hw hwt hZ ⊢
  refine inj_Zs odd lam (le_refl _) hZ ?_
  rw [vermaOToModel_smul_hwvO]
  -- the image in the model
  have hdiag := model_of_hasWeightO odd lam mu u hwt
  have hprim := model_of_isPrimitiveO odd lam u hw
  set W := repO odd lam u vac with hW
  have h1 := Cas_repO odd lam u
  rw [← hW] at h1
  have h2 := Cas_apply lam (Sall odd) W (hatv mu)
    (ThF_diag_of_weight odd lam mu W hdiag)
  have h3 : ∑ i ∈ Sall odd, ∑ j ∈ Sall odd, (if (posV j : Idx (DV N M) 0) < posV i then
      sgp K j • ThF lam i j (ThF lam j i W) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    split_ifs with hlt
    · rw [ThF_up_of_primitive odd lam hprim hj hi hlt, map_zero, smul_zero]
    · rfl
  rw [h3, smul_zero, add_zero, h1] at h2
  have h4 : (Hval (Sall odd) (hatv lam) - Hval (Sall odd) (hatv mu)) • W = 0 := by
    rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h4 with h5 | h5
  · exact absurd (sub_eq_zero.mp h5) hne
  · rw [h5, map_zero]

/-- The sum of the `λ_a` over the `δ`'s, for the weight `λ - β`, `β = δ_s - ε_t`. -/
theorem lamD_shift (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) : lamD (shift lam p q) = lamD lam - 1 := by
  classical
  unfold lamD shift
  have e : ∀ c : Idx N M, (if (c : ℕ) < N then
        lam c - (if c = p then (1 : K) else 0) + (if c = q then 1 else 0) else 0)
      = (if (c : ℕ) < N then lam c else 0) - (if c = p then 1 else 0) := by
    intro c
    by_cases hc : (c : ℕ) < N
    · have hcq : ¬ c = q := fun h => by
        rw [h] at hc
        omega
      rw [ite_pos' hc, ite_pos' hc, ite_neg' hcq, add_zero]
    · have hcp : ¬ c = p := fun h => hc (by rw [h]; exact hp)
      rw [ite_neg' hc, ite_neg' hc, ite_neg' hcp, sub_zero]
  rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ p,
    ite_pos' (Finset.mem_univ _)]

theorem Hval_ne_of_mul {a b c : K} [CharZero K] (h : a - b = -4 * c) (hc : c ≠ 0) : a ≠ b := by
  intro e
  rw [e, sub_self] at h
  have h4 : (-4 : K) ≠ 0 := by norm_num
  exact hc ((mul_eq_zero.mp h.symm).resolve_left h4)

/-! ### The three kinds of odd positive roots -/

/-- **Off the hyperplane there is no singular vector of weight `λ - (δ_s + ε_t)`.** -/
theorem primitive_eq_zero_plus [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) (hat : ¬ AtypicalPlus odd lam p q)
    {w : VermaO odd lam} (hw : IsPrimitiveO K odd N M w)
    (hwt : HasWeightO K odd (shiftPlus lam p q) w) : w = 0 :=
  eq_zero_of_Hval_ne odd lam _ (lamD_shiftPlus lam hp hq) hw hwt
    (Hval_ne_of_mul (Hval_shiftPlus odd lam hp hq) hat)

/-- **Off the hyperplane there is no singular vector of weight `λ - (δ_s - ε_t)`.** -/
theorem primitive_eq_zero_minus [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) (hat : ¬ Atypical lam p q)
    {w : VermaO odd lam} (hw : IsPrimitiveO K odd N M w)
    (hwt : HasWeightO K odd (shift lam p q) w) : w = 0 :=
  eq_zero_of_Hval_ne odd lam _ (lamD_shift lam hp hq) hw hwt
    (Hval_ne_of_mul (Hval_shift odd lam hp hq) hat)

/-- **Off the hyperplane there is no singular vector of weight `λ - δ_s`** (`osp(2M+1|2N)`). -/
theorem primitive_eq_zero_zero [CharZero K] (lam : Idx N M → K) {p : Idx N M}
    (hp : (p : ℕ) < N) (hat : ¬ AtypicalZero lam p)
    {w : VermaO true lam} (hw : IsPrimitiveO K true N M w)
    (hwt : HasWeightO K true (shiftZero lam p) w) : w = 0 :=
  eq_zero_of_Hval_ne true lam _ (lamD_shiftZero lam hp) hw hwt
    (Hval_ne_of_mul (Hval_shiftZero lam hp) hat)

/-! ### Homomorphisms -/

/-- A homomorphism `M(μ) → M(λ)` is zero when every primitive vector of weight `μ` of `M(λ)` is
zero. -/
theorem hom_eq_zero_of_primitive (odd : Bool) (lam mu : Idx N M → K)
    (h : ∀ w : VermaO odd lam, IsPrimitiveO K odd N M w → HasWeightO K odd mu w → w = 0)
    (f : VermaO odd mu →ₗ[UO K odd N M] VermaO odd lam) : f = 0 := by
  have hgP : IsPrimitiveO K odd N M (f (hwvO odd mu)) := by
    intro x hx
    rw [← map_smul, isPrimitiveO_hwvO odd _ x hx, map_zero]
  have hgW : HasWeightO K odd mu (f (hwvO odd mu)) := by
    intro a
    rw [← map_smul, hasWeightO_hwvO odd _ a, map_smul]
  have h0 := h _ hgP hgW
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have e : (Submodule.Quotient.mk a : VermaO odd mu) = a • hwvO odd mu := by
    unfold hwvO
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [e, map_smul, h0, smul_zero, LinearMap.zero_apply]

end OddSingularVector
