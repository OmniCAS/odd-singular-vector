/-
Transport of Verma modules along the isomorphisms `phiDk d : UD α → UD α'` of `D21/BorelIso.lean`.

For `σ k = k'` and `λ' ∘ σ = λ`, `phiDk d` maps the left ideal `vermaIdealDk α k λ` into
`vermaIdealDk α' k' λ'` (`vermaIdealDk_le_comap`): the positive generators of the Borel subalgebra
`k` go to multiples of positive generators of the Borel subalgebra `k'`, and `H i - λ(H i)` goes to
`H'(σ i) - λ'(H'(σ i))`. This gives the semilinear map `vermaMapDk : M_k(λ) → M_{k'}(λ')`,
`u v ↦ φ(u) v'`, with the left inverse given by the inverse data (`vermaMapDk_symm`).

* `isPrimitiveDk_of_map`, `isPrimitiveDk_map`, `hasWeightDk_of_map`, `hasWeightDk_map`: primitive
  vectors and weights (`μ' ∘ σ = μ`) correspond;
* `atypicalDk_iff_map`: the hyperplanes correspond (`rhoDk k i = rhoDk k' (σ i)`, and the sum is
  `∏ a` times the permuted one);
* `phiDk_WDk`: `φ(W_k(λ)) = τ_{-s} W_{k'}(λ')` for `s' = s ∘ σ⁻¹` (`φ(Ω_i) = Ω'_{σ i}`, and the two
  factors of the copies `≠ k'` commute);
* `vermaZeroDk` etc.: for `k = 0` the definitions are those of `Defs/D21.lean`.
-/
import OddSingularVector.D21.BorelIso
import OddSingularVector.Defs.D21Borel

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K]

/-! ### The Borel subalgebra `0` -/

section Zero

variable (α : K) (lam : Fin 3 → K)

theorem isPosDk_zero : IsPosDk 0 = IsPosD := by
  funext g
  cases g <;> rfl

theorem vermaIdealDk_zero : vermaIdealDk α 0 lam = vermaIdealD α lam := by
  unfold vermaIdealDk vermaIdealD
  rw [isPosDk_zero]

/-- `M_0(λ) = M(λ)`. -/
noncomputable def vermaZeroDk : VermaDk α 0 lam ≃ₗ[UD α] VermaD α lam :=
  Submodule.quotEquivOfEq _ _ (vermaIdealDk_zero α lam)

theorem vermaZeroDk_hwvDk : vermaZeroDk α lam (hwvDk α 0 lam) = hwvD α lam := rfl

theorem isPrimitiveDk_zero_iff (x : VermaDk α 0 lam) :
    IsPrimitiveDk α 0 x ↔ IsPrimitiveD α (vermaZeroDk α lam x) := by
  constructor
  · intro h g hg
    rw [← map_smul, h g (by rwa [isPosDk_zero]), map_zero]
  · intro h g hg
    apply (vermaZeroDk α lam).injective
    rw [map_smul, map_zero]
    exact h g (by rwa [← isPosDk_zero])

theorem hasWeightDk_zero_iff (mu : Fin 3 → K) (x : VermaDk α 0 lam) :
    HasWeightD α mu x ↔ HasWeightD α mu (vermaZeroDk α lam x) := by
  constructor
  · intro h i
    rw [← map_smul, h i, map_smul]
  · intro h i
    apply (vermaZeroDk α lam).injective
    rw [map_smul, map_smul]
    exact h i

theorem rhoDk_zero : rhoDk K 0 = rhoD K := by
  funext i
  fin_cases i <;> simp [rhoDk, rhoD]

theorem atypicalDk_zero_iff (s : Fin 3 → Bool) : AtypicalDk α 0 lam s ↔ AtypicalD α lam s := by
  unfold AtypicalDk AtypicalD
  rw [rhoDk_zero]

theorem WDk_zero (s : Fin 3 → Bool) : WDk α 0 lam s = WD α lam s := rfl

end Zero

/-! ### The transport -/

variable {α α' : K} (d : IsoDataDk α α')

/-- `phiDk d` as a semilinear map of `UD α` (over itself) to `UD α'`. -/
noncomputable def phiSlDk : UD α →ₛₗ[(phiDk d).toRingHom] UD α' where
  toFun := phiDk d
  map_add' := map_add (phiDk d)
  map_smul' r x := map_mul (phiDk d) r x

variable {k k' : Fin 3}

theorem isPosDk_perm (hk : d.σ k = k') {g : GenD} (hg : IsPosDk k g) :
    IsPosDk k' (permGDk d.σ g) := by
  cases g with
  | E i => trivial
  | F i => exact hg.elim
  | H i => exact hg.elim
  | V s =>
    show s (d.σ.symm k') = true
    rw [← hk, Equiv.symm_apply_apply]
    exact hg

variable {lam lam' : Fin 3 → K}

theorem vermaIdealDk_le_comap (hk : d.σ k = k') (hl : ∀ i, lam' (d.σ i) = lam i) :
    vermaIdealDk α k lam ≤ (vermaIdealDk α' k' lam').comap (phiSlDk d) := by
  conv_lhs => unfold vermaIdealDk
  rw [Submodule.span_le]
  rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
  · rw [SetLike.mem_coe, Submodule.mem_comap]
    change phiDk d (genD α g) ∈ vermaIdealDk α' k' lam'
    rw [phiDk_genD]
    exact Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span (Or.inl ⟨_, isPosDk_perm d hk hg, rfl⟩))
  · rw [SetLike.mem_coe, Submodule.mem_comap]
    change phiDk d (genD α (.H i) - algebraMap K (UD α) (lam i)) ∈ vermaIdealDk α' k' lam'
    rw [map_sub, phiDk_genD, AlgHom.commutes, ← hl i]
    simp only [chiDk, permGDk, one_smul]
    exact Submodule.subset_span (Or.inr ⟨d.σ i, rfl⟩)

/-- **The transport of Verma modules** `M_k(λ) → M_{k'}(λ')`, for `σ k = k'` and `λ' ∘ σ = λ`. -/
noncomputable def vermaMapDk (hk : d.σ k = k') (hl : ∀ i, lam' (d.σ i) = lam i) :
    VermaDk α k lam →ₛₗ[(phiDk d).toRingHom] VermaDk α' k' lam' :=
  Submodule.mapQ _ _ (phiSlDk d) (vermaIdealDk_le_comap d hk hl)

section Map

variable (hk : d.σ k = k') (hl : ∀ i, lam' (d.σ i) = lam i)

theorem vermaMapDk_mk (u : UD α) :
    vermaMapDk d hk hl (Submodule.Quotient.mk u) = Submodule.Quotient.mk (phiDk d u) := rfl

theorem vermaMapDk_smul (u : UD α) (x : VermaDk α k lam) :
    vermaMapDk d hk hl (u • x) = phiDk d u • vermaMapDk d hk hl x :=
  LinearMap.map_smulₛₗ _ _ _

theorem vermaMapDk_hwvDk : vermaMapDk d hk hl (hwvDk α k lam) = hwvDk α' k' lam' := by
  unfold hwvDk
  rw [vermaMapDk_mk, map_one]

include hk in
theorem IsoDataDk.symm_hk : d.symm.σ k' = k := by
  show d.σ.symm k' = k
  rw [← hk, Equiv.symm_apply_apply]

include hl in
theorem IsoDataDk.symm_hl : ∀ j, lam (d.symm.σ j) = lam' j := by
  intro j
  show lam (d.σ.symm j) = lam' j
  rw [← hl, Equiv.apply_symm_apply]

theorem vermaMapDk_symm (x : VermaDk α k lam) :
    vermaMapDk d.symm (d.symm_hk hk) (d.symm_hl hl) (vermaMapDk d hk hl x) = x := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [vermaMapDk_mk, vermaMapDk_mk, phiDk_symm_phiDk]

theorem vermaMapDk_injective : Function.Injective (vermaMapDk d hk hl) :=
  Function.LeftInverse.injective (vermaMapDk_symm d hk hl)

theorem isPrimitiveDk_of_map {x : VermaDk α k lam}
    (h : IsPrimitiveDk α' k' (vermaMapDk d hk hl x)) : IsPrimitiveDk α k x := by
  intro g hg
  apply vermaMapDk_injective d hk hl
  rw [vermaMapDk_smul, map_zero, phiDk_genD, smul_assoc, h _ (isPosDk_perm d hk hg), smul_zero]

theorem isPrimitiveDk_map {x : VermaDk α k lam} (h : IsPrimitiveDk α k x) :
    IsPrimitiveDk α' k' (vermaMapDk d hk hl x) := by
  apply isPrimitiveDk_of_map d.symm (d.symm_hk hk) (d.symm_hl hl)
  rwa [vermaMapDk_symm]

theorem hasWeightDk_of_map {mu mu' : Fin 3 → K} (hmu : ∀ i, mu' (d.σ i) = mu i)
    {x : VermaDk α k lam} (h : HasWeightD α' mu' (vermaMapDk d hk hl x)) : HasWeightD α mu x := by
  intro i
  apply vermaMapDk_injective d hk hl
  rw [vermaMapDk_smul, vermaMapDk_smul, phiDk_genD, AlgHom.commutes, ← hmu i, ← h (d.σ i)]
  simp only [chiDk, permGDk, one_smul]

theorem hasWeightDk_map {mu mu' : Fin 3 → K} (hmu : ∀ i, mu' (d.σ i) = mu i)
    {x : VermaDk α k lam} (h : HasWeightD α mu x) : HasWeightD α' mu' (vermaMapDk d hk hl x) := by
  apply hasWeightDk_of_map d.symm (d.symm_hk hk) (d.symm_hl hl) (d.symm_hl hmu)
  rwa [vermaMapDk_symm]

end Map

/-! ### The hyperplanes -/

theorem rhoDk_perm (hk : d.σ k = k') (i : Fin 3) : rhoDk K k i = rhoDk K k' (d.σ i) := by
  simp only [rhoDk, ← hk, EmbeddingLike.apply_eq_iff_eq]

theorem atypicalDk_iff_map (hk : d.σ k = k') (hl : ∀ i, lam' (d.σ i) = lam i)
    (s : Fin 3 → Bool) : AtypicalDk α k lam s ↔ AtypicalDk α' k' lam' (s ∘ d.σ.symm) := by
  have e : ∑ i, cD K α i * (lam i + rhoDk K k i) * sgnD K (s i)
      = (∏ j, d.a j) * ∑ j, cD K α' j * (lam' j + rhoDk K k' j) * sgnD K ((s ∘ d.σ.symm) j) := by
    conv_rhs => rw [← Equiv.sum_comp d.σ]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [d.hc i, hl i, rhoDk_perm d hk i, Function.comp_apply, Equiv.symm_apply_apply]
    ring
  unfold AtypicalDk
  rw [e]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left d.prod_ne_zero, fun h => by rw [h, mul_zero]⟩

/-! ### The element of Definition 8.6 -/

theorem phiDk_casD (i : Fin 3) : phiDk d (casD α i) = casD α' (d.σ i) := by
  unfold casD
  simp only [map_add, map_mul, map_smul, phiDk_genD, chiDk, permGDk, smul_mul_smul_comm,
    one_smul, mul_inv_cancel₀ (d.ha i), inv_mul_cancel₀ (d.ha i)]

theorem phiDk_facD (hl : ∀ i, lam' (d.σ i) = lam i) (s : Fin 3 → Bool) (i : Fin 3) :
    phiDk d (facD α lam s i) = facD α' lam' (s ∘ d.σ.symm) (d.σ i) := by
  unfold facD
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  split_ifs
  · rw [map_sub, phiDk_casD, AlgHom.commutes, hl]
  · exact map_one _

theorem pair_Dk : ∀ k p q : Fin 3, p ≠ q → p ≠ k → q ≠ k →
    (p = k + 1 ∧ q = k + 2) ∨ (p = k + 2 ∧ q = k + 1) := by
  decide

theorem add_one_ne_add_two_Dk : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide

theorem add_one_ne_Dk : ∀ k : Fin 3, k + 1 ≠ k := by decide

theorem add_two_ne_Dk : ∀ k : Fin 3, k + 2 ≠ k := by decide

theorem facD_mul_perm_Dk (hk : d.σ k = k') (lam : Fin 3 → K) (s : Fin 3 → Bool) :
    facD α' lam s (d.σ (k + 1)) * facD α' lam s (d.σ (k + 2))
      = facD α' lam s (k' + 1) * facD α' lam s (k' + 2) := by
  have h1 : d.σ (k + 1) ≠ k' := by rw [← hk]; exact d.σ.injective.ne (add_one_ne_Dk k)
  have h2 : d.σ (k + 2) ≠ k' := by rw [← hk]; exact d.σ.injective.ne (add_two_ne_Dk k)
  rcases pair_Dk k' _ _ (d.σ.injective.ne (add_one_ne_add_two_Dk k)) h1 h2 with
    ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [e1, e2]
    exact (commute_facD_facD α' lam s (add_one_ne_add_two_Dk k')).eq

/-- **`φ(W_k(λ)) = τ_{-s} W_{k'}(λ')`.** -/
theorem phiDk_WDk (hk : d.σ k = k') (hl : ∀ i, lam' (d.σ i) = lam i) (s : Fin 3 → Bool) :
    phiDk d (WDk α k lam s) = tauDk d.a (fun i => !s i) • WDk α' k' lam' (s ∘ d.σ.symm) := by
  unfold WDk
  rw [map_mul, map_mul, phiDk_facD d hl, phiDk_facD d hl, phiDk_genD, facD_mul_perm_Dk d hk,
    mul_smul_comm]
  rfl

end OddSingularVector
