/-
For every `λ`, the vectors `f_a f_b v` and `f_b f_a v` of `M(λ)` are linearly independent, for each pair
`{a, b} ⊂ {0, 1, 2}`.

* `pair12_Dm` (`{1, 2}`): the odd reflection at `e_A` gives `M(λ) → F`, `v ↦ e_A f₀`, into the Fock model of
  `D21/Model.lean` with the highest weight `λ + (1, -1, -1)`. The image of `a f_1 f_2 v + b f_2 f_1 v` is a
  lowering element applied to `f₀`, so its vanishing transfers to every highest weight
  (`low_transfer`); at the highest weights `(1, 0, -1)` and `(2, -1, -1)`, `E_0` followed by `f_A`
  gives `a - b = 0` and `(a + b)(1 + α)² = 0` (`pair12_fock_Dm`).
* `pair01_Dm`, `pair02_Dm`: the isomorphisms of `D21/BorelIso.lean` exchanging the copies `0` and `2`
  (`α ↦ -(1+α)`), resp. `0` and `1` (`α ↦ -α/(1+α)`), preserve the positive generators of this Borel
  subalgebra (`isPosDm_perm`), map `M(λ)` to `M(λ ∘ σ⁻¹)` (`phi_mem_vermaIdealDm_gen`) and the pair to
  `{2, 1}`, resp. `{1, 2}` (`pair_transport_Dm`).
-/
import OddSingularVector.D21Mixed.Eqns

namespace OddSingularVector

universe u

variable {K : Type u} [Field K]

theorem isPosDm_V_iff {s : Fin 3 → Bool} :
    IsPosDm (.V s) ↔ ∃ i j : Fin 3, i ≠ j ∧ s i = true ∧ s j = true := by
  constructor
  · intro h
    have h' : (s 0 = true ∧ s 1 = true) ∨ (s 0 = true ∧ s 2 = true) ∨ (s 1 = true ∧ s 2 = true) := h
    rcases h' with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
    exacts [⟨0, 1, by decide, h0, h1⟩, ⟨0, 2, by decide, h0, h2⟩, ⟨1, 2, by decide, h1, h2⟩]
  · rintro ⟨i, j, hij, hi, hj⟩
    show (s 0 = true ∧ s 1 = true) ∨ (s 0 = true ∧ s 2 = true) ∨ (s 1 = true ∧ s 2 = true)
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    all_goals first | exact absurd rfl hij | tauto

/-- A permutation of the copies of `sl(2)` preserves the positive generators of this Borel
subalgebra. -/
theorem isPosDm_perm (σ : Equiv.Perm (Fin 3)) {g : GenD} (hg : IsPosDm g) :
    IsPosDm (permGDk σ g) := by
  cases g with
  | E i => trivial
  | F i => exact hg
  | H i => exact hg
  | V s =>
    obtain ⟨i, j, hij, hi, hj⟩ := isPosDm_V_iff.mp hg
    show IsPosDm (.V (s ∘ σ.symm))
    exact isPosDm_V_iff.mpr ⟨σ i, σ j, σ.injective.ne hij, by simpa using hi, by simpa using hj⟩

variable {α α' : K}

theorem tauDk_ne_Dm (d : IsoDataDk α α') (s : Fin 3 → Bool) : tauDk d.a s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => by
    split_ifs
    exacts [d.ha j, one_ne_zero]

/-- The isomorphism maps the Verma ideal of `λ` into that of `λ ∘ σ⁻¹`. -/
theorem phi_mem_vermaIdealDm_gen (d : IsoDataDk α α') (lam : Fin 3 → K) {y : UD α}
    (hy : y ∈ vermaIdealDm α lam) : phiDk d y ∈ vermaIdealDm α' (lam ∘ d.σ.symm) := by
  unfold vermaIdealDm at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨g, hg, rfl⟩ | ⟨i, rfl⟩
    · rw [phiDk_genD]
      exact Submodule.smul_of_tower_mem _ _
        (Submodule.subset_span (Or.inl ⟨_, isPosDm_perm d.σ hg, rfl⟩))
    · rw [map_sub, phiDk_genD, AlgHom.commutes]
      simp only [chiDk, permGDk, one_smul]
      exact Submodule.subset_span (Or.inr ⟨d.σ i, by simp⟩)
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul]
    exact (vermaIdealDm _ _).smul_mem _ hx

/-- The isomorphism transports a relation `a f_p f_q v + b f_q f_p v = 0`. -/
theorem pair_transport_Dm (d : IsoDataDk α α') (lam : Fin 3 → K) (p q : Fin 3 → Bool) (a b : K)
    (h : a • genD α (.V p) • genD α (.V q) • hwvDm α lam
      + b • genD α (.V q) • genD α (.V p) • hwvDm α lam = 0) :
    a • genD α' (.V (p ∘ d.σ.symm)) • genD α' (.V (q ∘ d.σ.symm)) • hwvDm α' (lam ∘ d.σ.symm)
      + b • genD α' (.V (q ∘ d.σ.symm)) • genD α' (.V (p ∘ d.σ.symm)) • hwvDm α' (lam ∘ d.σ.symm)
      = 0 := by
  have h1 : (a • (genD α (.V p) * genD α (.V q)) + b • (genD α (.V q) * genD α (.V p))) •
      hwvDm α lam = 0 := by
    rw [add_smul, smul_assoc, smul_assoc, mul_smul, mul_smul]
    exact h
  rw [smul_hwvDm, Submodule.Quotient.mk_eq_zero] at h1
  have h2 := phi_mem_vermaIdealDm_gen d lam h1
  have h3 : phiDk d (a • (genD α (.V p) * genD α (.V q)) + b • (genD α (.V q) * genD α (.V p))) •
      hwvDm α' (lam ∘ d.σ.symm) = 0 := by
    rw [smul_hwvDm, Submodule.Quotient.mk_eq_zero]
    exact h2
  have hφ : ∀ (s : Fin 3 → Bool) (Z : VermaDm α' (lam ∘ d.σ.symm)),
      phiDk d (genD α (.V s)) • Z = tauDk d.a s • genD α' (.V (s ∘ d.σ.symm)) • Z := fun s Z => by
    rw [phiDk_genD, smul_assoc]
    rfl
  have h4 : a • phiDk d (genD α (.V p)) • phiDk d (genD α (.V q)) • hwvDm α' (lam ∘ d.σ.symm)
      + b • phiDk d (genD α (.V q)) • phiDk d (genD α (.V p)) • hwvDm α' (lam ∘ d.σ.symm) = 0 := by
    convert h3 using 1
    rw [map_add, map_smul, map_smul, map_mul, map_mul, add_smul, smul_assoc, smul_assoc, mul_smul,
      mul_smul]
  simp only [hφ] at h4
  rw [genD_smul_comm_K α' _ (tauDk d.a q), genD_smul_comm_K α' _ (tauDk d.a p)] at h4
  generalize genD α' (.V (p ∘ d.σ.symm)) • genD α' (.V (q ∘ d.σ.symm)) • hwvDm α' (lam ∘ d.σ.symm)
    = A at h4 ⊢
  generalize genD α' (.V (q ∘ d.σ.symm)) • genD α' (.V (p ∘ d.σ.symm)) • hwvDm α' (lam ∘ d.σ.symm)
    = B at h4 ⊢
  have e : (tauDk d.a p * tauDk d.a q) • (a • A + b • B) = 0 := by
    linear_combination (norm := module) h4
  exact eq_zero_of_smul_Dm (mul_ne_zero (tauDk_ne_Dm d p) (tauDk_ne_Dm d q)) e

section Fock

variable [CharZero K] (α)

/-- In the Fock model with the highest weight `μ`, with `Z = e_A f₀`: `E_0` and then `f_A` turn
`a f_B f_C Z + b f_C f_B Z` into a multiple of `f₀`. -/
theorem pair12_fock_Dm (μ : Fin 3 → K) (a b : K)
    (h : a • genD α (.V ![false, true, false]) • genD α (.V ![false, false, true]) •
          genD α (.V ![false, true, true]) • toF (fockModelD α) μ (fockModelD α).f₀
        + b • genD α (.V ![false, false, true]) • genD α (.V ![false, true, false]) •
          genD α (.V ![false, true, true]) • toF (fockModelD α) μ (fockModelD α).f₀ = 0) :
    (a * (cD K α 0 * (μ 0 - 1) + cD K α 1 * (μ 1 + 1) + -cD K α 2 * (μ 2 + 1))
      + b * (cD K α 0 * (μ 0 - 1) + -cD K α 1 * (μ 1 + 1) + cD K α 2 * (μ 2 + 1)))
      * (-cD K α 0 * μ 0 + cD K α 1 * μ 1 + cD K α 2 * μ 2) = 0 := by
  have hYP := isPrimitiveD_f₀ (fockModelD α) μ
  have hYW := hasWeightD_f₀ (fockModelD α) μ
  have hZP := isPrimitiveDm_eA_Dm α hYP
  have hZW : HasWeightD α ![μ 0 - 1, μ 1 + 1, μ 2 + 1]
      (genD α (.V ![false, true, true]) • toF (fockModelD α) μ (fockModelD α).f₀) :=
    hasWeightD_V_Dm α hYW _ _ (by intro j; fin_cases j <;> norm_num [sgnD] <;> (try ring))
  have hfA : genD α (.V ![true, false, false]) • genD α (.V ![false, true, true]) •
      toF (fockModelD α) μ (fockModelD α).f₀
      = (-cD K α 0 * μ 0 + cD K α 1 * μ 1 + cD K α 2 * μ 2) • toF (fockModelD α) μ (fockModelD α).f₀ := by
    rw [vv_H_Dm α (bD_fA_eA_Dm α) hYW, hYP (.V ![true, false, false]) rfl, smul_zero, neg_zero,
      zero_add]
  generalize genD α (.V ![false, true, true]) • toF (fockModelD α) μ (fockModelD α).f₀ = Z
    at h hZP hZW hfA
  have hE1 : genD α (.E 0) • genD α (.V ![false, true, false]) • genD α (.V ![false, false, true]) • Z
      = (cD K α 0 * (μ 0 - 1) + cD K α 1 * (μ 1 + 1) + -cD K α 2 * (μ 2 + 1)) • Z := by
    rw [E_V_f_Dm α _ (i := 0) (t := ![false, true, false]) rfl, upd_Dm_1,
      E_V_f_Dm α _ (i := 0) (t := ![false, false, true]) rfl, upd_Dm_3,
      hZP (.E 0) trivial, smul_zero, zero_add, hZP (.V ![true, false, true]) (isPosDm_V rfl),
      smul_zero, zero_add, vv_H_Dm α (bD_eC_fC_Dm α) hZW,
      hZP (.V ![true, true, false]) (isPosDm_V rfl), smul_zero, neg_zero, zero_add]
    all_goals simp only [Matrix.cons_val]
  have hE2 : genD α (.E 0) • genD α (.V ![false, false, true]) • genD α (.V ![false, true, false]) • Z
      = (cD K α 0 * (μ 0 - 1) + -cD K α 1 * (μ 1 + 1) + cD K α 2 * (μ 2 + 1)) • Z := by
    rw [E_V_f_Dm α _ (i := 0) (t := ![false, false, true]) rfl, upd_Dm_3,
      E_V_f_Dm α _ (i := 0) (t := ![false, true, false]) rfl, upd_Dm_1,
      hZP (.E 0) trivial, smul_zero, zero_add, hZP (.V ![true, true, false]) (isPosDm_V rfl),
      smul_zero, zero_add, vv_H_Dm α (bD_eB_fB_Dm α) hZW,
      hZP (.V ![true, false, true]) (isPosDm_V rfl), smul_zero, neg_zero, zero_add]
    all_goals simp only [Matrix.cons_val]
  have h1 := congrArg (fun W => genD α (.E 0) • W) h
  simp only [smul_add, smul_zero, genD_smul_comm_K] at h1
  rw [hE1, hE2, smul_smul, smul_smul, ← add_smul] at h1
  have h2 := congrArg (fun W => genD α (.V ![true, false, false]) • W) h1
  simp only [smul_zero, genD_smul_comm_K] at h2
  rw [hfA, smul_smul] at h2
  have h3 := smul_f₀_eq_zero (fockModelD α) h2
  linear_combination h3

variable {α}

/-- **`f_1 f_2 v` and `f_2 f_1 v` are linearly independent in `M(λ)`.** -/
theorem pair12_Dm (hα1 : α ≠ -1) (lam : Fin 3 → K) (a b : K)
    (h : a • genD α (.V (sfDm 1)) • genD α (.V (sfDm 2)) • hwvDm α lam
      + b • genD α (.V (sfDm 2)) • genD α (.V (sfDm 1)) • hwvDm α lam = 0) : a = 0 ∧ b = 0 := by
  rw [sfDm_1, sfDm_2] at h
  have hP := isPrimitiveDm_eA_Dm α (isPrimitiveD_f₀ (fockModelD α) ![lam 0 + 1, lam 1 - 1, lam 2 - 1])
  have hW : HasWeightD α lam (genD α (.V ![false, true, true]) •
      toF (fockModelD α) ![lam 0 + 1, lam 1 - 1, lam 2 - 1] (fockModelD α).f₀) :=
    hasWeightD_V_Dm α (hasWeightD_f₀ (fockModelD α) _) _ _
      (by intro j; fin_cases j <;> norm_num [sgnD] <;> (try ring))
  have hV : ∀ t : Fin 3 → Bool, t 0 = false → IsLowU (fockModelD α) (genD α (.V t)) :=
    fun _ ht => isLowU_V (fockModelD α) ht
  have hlow : IsLowU (fockModelD α) ((a • (genD α (.V ![false, true, false]) *
      genD α (.V ![false, false, true])) + b • (genD α (.V ![false, false, true]) *
      genD α (.V ![false, true, false]))) * genD α (.V ![false, true, true])) :=
    ((((hV _ rfl).mul (hV _ rfl)).smul a).add (((hV _ rfl).mul (hV _ rfl)).smul b)).mul (hV _ rfl)
  have h1 : (a • (genD α (.V ![false, true, false]) * genD α (.V ![false, false, true]))
      + b • (genD α (.V ![false, false, true]) * genD α (.V ![false, true, false]))) •
      hwvDm α lam = 0 := by
    rw [add_smul, smul_assoc, smul_assoc, mul_smul, mul_smul]
    exact h
  have e := congrArg (vermaDmLift α lam _ hP hW) h1
  rw [map_smul, vermaDmLift_hwvDm, map_zero, ← mul_smul, smul_toF] at e
  replace e : (fockModelD α).ρ ![lam 0 + 1, lam 1 - 1, lam 2 - 1] ((a • (genD α (.V ![false, true, false]) *
      genD α (.V ![false, false, true])) + b • (genD α (.V ![false, false, true]) *
      genD α (.V ![false, true, false]))) * genD α (.V ![false, true, true])) (fockModelD α).f₀ = 0 := e
  have key : ∀ μ : Fin 3 → K,
      (a * (cD K α 0 * (μ 0 - 1) + cD K α 1 * (μ 1 + 1) + -cD K α 2 * (μ 2 + 1))
        + b * (cD K α 0 * (μ 0 - 1) + -cD K α 1 * (μ 1 + 1) + cD K α 2 * (μ 2 + 1)))
        * (-cD K α 0 * μ 0 + cD K α 1 * μ 1 + cD K α 2 * μ 2) = 0 := fun μ => by
    have ht := low_transfer (fockModelD α) hlow e μ
    rw [mul_smul, add_smul, smul_assoc, smul_assoc, mul_smul, mul_smul] at ht
    exact pair12_fock_Dm α μ a b ht
  have k1 := key ![1, 0, -1]
  have k2 := key ![2, -1, -1]
  simp only [cD, Matrix.cons_val] at k1 k2
  have hab : a - b = 0 := by linear_combination k1
  have hab2 : (a + b) * (1 + α) ^ 2 = 0 := by linear_combination -k2
  have h1α : (1 + α) ≠ 0 := fun e => hα1 (by linear_combination e)
  have hsum : a + b = 0 := (mul_eq_zero.mp hab2).resolve_right (pow_ne_zero 2 h1α)
  have ha : a = 0 := by
    have h2a : (2 : K) * a = 0 := by linear_combination hab + hsum
    exact (mul_eq_zero.mp h2a).resolve_left two_ne_zero
  exact ⟨ha, by linear_combination hsum - ha⟩

theorem comp_swap01_0_Dm : sfDm 0 ∘ ⇑(Equiv.swap (0 : Fin 3) 1).symm = sfDm 1 := by decide
theorem comp_swap01_2_Dm : sfDm 2 ∘ ⇑(Equiv.swap (0 : Fin 3) 1).symm = sfDm 2 := by decide
theorem comp_swap02_0_Dm : sfDm 0 ∘ ⇑(Equiv.swap (0 : Fin 3) 2).symm = sfDm 2 := by decide
theorem comp_swap02_1_Dm : sfDm 1 ∘ ⇑(Equiv.swap (0 : Fin 3) 2).symm = sfDm 1 := by decide

/-- **`f_0 f_2 v` and `f_2 f_0 v` are linearly independent in `M(λ)`.** -/
theorem pair02_Dm (hα0 : α ≠ 0) (hα1 : α ≠ -1) (lam : Fin 3 → K) (a b : K)
    (h : a • genD α (.V (sfDm 0)) • genD α (.V (sfDm 2)) • hwvDm α lam
      + b • genD α (.V (sfDm 2)) • genD α (.V (sfDm 0)) • hwvDm α lam = 0) : a = 0 ∧ b = 0 := by
  have h1α : 1 + α ≠ 0 := fun e => hα1 (by linear_combination e)
  have ht := pair_transport_Dm (isoDataDk_one α h1α) lam (sfDm 0) (sfDm 2) a b h
  have e0 : sfDm 0 ∘ ⇑(isoDataDk_one α h1α).σ.symm = sfDm 1 := comp_swap01_0_Dm
  have e2 : sfDm 2 ∘ ⇑(isoDataDk_one α h1α).σ.symm = sfDm 2 := comp_swap01_2_Dm
  rw [e0, e2] at ht
  refine pair12_Dm (fun e => ?_) _ a b ht
  have e' := (div_eq_iff h1α).mp e
  exact absurd (by linear_combination e' : (1 : K) = 0) one_ne_zero

/-- **`f_0 f_1 v` and `f_1 f_0 v` are linearly independent in `M(λ)`.** -/
theorem pair01_Dm (hα0 : α ≠ 0) (lam : Fin 3 → K) (a b : K)
    (h : a • genD α (.V (sfDm 0)) • genD α (.V (sfDm 1)) • hwvDm α lam
      + b • genD α (.V (sfDm 1)) • genD α (.V (sfDm 0)) • hwvDm α lam = 0) : a = 0 ∧ b = 0 := by
  have ht := pair_transport_Dm (isoDataDk_two α) lam (sfDm 0) (sfDm 1) a b h
  have e0 : sfDm 0 ∘ ⇑(isoDataDk_two α).σ.symm = sfDm 2 := comp_swap02_0_Dm
  have e1 : sfDm 1 ∘ ⇑(isoDataDk_two α).σ.symm = sfDm 1 := comp_swap02_1_Dm
  rw [e0, e1] at ht
  obtain ⟨hb, ha⟩ := pair12_Dm (fun e => hα0 (by linear_combination -e)) _ b a
    ((add_comm _ _).trans ht)
  exact ⟨ha, hb⟩

end Fock

end OddSingularVector
