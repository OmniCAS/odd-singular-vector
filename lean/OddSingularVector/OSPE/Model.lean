/-
The Fock space model for the Borel subalgebra (II) of `osp(2M|2N)` (the `ε`'s first).

The basis of `V` is ordered as in `Defs/OSPEps.lean`:

  `ε_1, …, ε_M, δ_1, …, δ_N, δ̄_N, …, δ̄_1, ε̄_M, …, ε̄_1`

at the positions `0, …, 2(N + M) - 1` (`posE`); the vector of weight `0`, which does not occur in
`osp(2M|2N)`, is put at the last position `2(N + M)`. The positive root vectors of (II) are strictly
upper triangular in this order, so the vacuum of the Fock space model of `gl(V)` (`Model/`, which
works for every parity sequence) is a highest weight vector for (II). The positions of the `δ`'s and
`δ̄`'s, `M, …, M + 2N - 1`, are odd.

This file is `OSP/Model.lean` with the order `posV` replaced by `posE`: `ThetaE` sends a matrix to
an operator, super brackets go to super brackets (`ThetaE_bracket`), so the matrices of the
generators give a representation `repE` of `U(osp(2M|2N))`, and the Verma module `VermaE λ` maps to
it (`vermaEToModel`).
-/
import OddSingularVector.OSP.Model
import OddSingularVector.Defs.OSPEps

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

theorem diteE_pos {α : Sort*} {c : Prop} [Decidable c] (h : c) (a : c → α) (b : ¬c → α) :
    dite c a b = a h := by simp [h]

theorem diteE_neg {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) (a : c → α) (b : ¬c → α) :
    dite c a b = b h := by simp [h]

/-! ### The space `V` as a sequence of positions, in the order (II) -/

/-- The number of positions of `V` (one more than `2(N + M)`: the unused vector of weight `0` is
put at the end). A `def`, so that its parity sequence is not the one of `DV N M`. -/
def DVE (N M : ℕ) : ℕ := 2 * (N + M) + 1

theorem DVE_eq : DVE N M = 2 * (N + M) + 1 := rfl

/-- The parity sequence of `V` in the order (II): the positions `M, …, M + 2N - 1` of the `δ`'s and
`δ̄`'s are odd. -/
instance (priority := high) epsParity (N M : ℕ) : Parity (DVE N M) 0 :=
  ⟨fun i => decide (M ≤ (i : ℕ) ∧ (i : ℕ) < M + 2 * N)⟩

theorem ordE_lt (a : Idx N M) : ordE a < N + M := by
  have ha := a.isLt
  unfold ordE
  split_ifs <;> omega

theorem posE_lt (x : IdxO N M) : posE x < DVE N M + 0 := by
  rw [DVE_eq]
  rcases x with _ | ⟨_ | _, a⟩
  · show 2 * (N + M) < _
    omega
  · have := ordE_lt a
    show ordE a < _
    omega
  · show 2 * (N + M) - 1 - ordE a < _
    omega

/-- The position of a basis vector of `V` in the order (II). -/
def posVE (x : IdxO N M) : Idx (DVE N M) 0 := ⟨posE x, posE_lt x⟩

theorem posVE_val (x : IdxO N M) : ((posVE x : Idx (DVE N M) 0) : ℕ) = posE x := rfl

theorem posE_false (a : Idx N M) : posE (some (false, a) : IdxO N M) = ordE a := rfl

theorem posE_true (a : Idx N M) :
    posE (some (true, a) : IdxO N M) = 2 * (N + M) - 1 - ordE a := rfl

theorem posE_none : posE (none : IdxO N M) = 2 * (N + M) := rfl

theorem ordE_injective : Function.Injective (ordE (N := N) (M := M)) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  unfold ordE at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem posE_injective : Function.Injective (posE (N := N) (M := M)) := by
  intro i j h
  rcases i with _ | ⟨_ | _, a⟩ <;> rcases j with _ | ⟨_ | _, b⟩ <;>
    simp only [posE_false, posE_true, posE_none] at h <;>
    first
    | rfl
    | (have ha := ordE_lt a; have hb := ordE_lt b; exfalso; omega)
    | (have ha := ordE_lt a; exfalso; omega)
    | (have hb := ordE_lt b; exfalso; omega)
    | (rw [ordE_injective h])
    | (have ha := ordE_lt a; have hb := ordE_lt b
       rw [ordE_injective (by omega : ordE a = ordE b)])

theorem posVE_injective : Function.Injective (posVE (N := N) (M := M)) := by
  intro i j h
  exact posE_injective (congrArg (fun x : Idx (DVE N M) 0 => (x : ℕ)) h)

theorem ordE_lt_N (a : Idx N M) (h : (a : ℕ) < N) : ordE a = M + a := by
  unfold ordE
  rw [ite_pos' h]

theorem ordE_ge_N (a : Idx N M) (h : N ≤ (a : ℕ)) : ordE a = (a : ℕ) - N := by
  unfold ordE
  rw [ite_neg' (not_lt.mpr h)]

theorem pr_posVE_some (b : Bool) (a : Idx N M) :
    pr (posVE (some (b, a)) : Idx (DVE N M) 0) = decide ((a : ℕ) < N) := by
  have ha := a.isLt
  show decide (M ≤ posE (some (b, a)) ∧ posE (some (b, a)) < M + 2 * N) = _
  by_cases h : (a : ℕ) < N
  · have e := ordE_lt_N a h
    cases b
    · rw [posE_false, e]
      exact decide_eq_decide.mpr ⟨fun _ => h, fun _ => ⟨by omega, by omega⟩⟩
    · rw [posE_true, e]
      exact decide_eq_decide.mpr ⟨fun _ => h, fun _ => ⟨by omega, by omega⟩⟩
  · have e := ordE_ge_N a (not_lt.mp h)
    cases b
    · rw [posE_false, e]
      exact decide_eq_decide.mpr ⟨fun h' => by omega, fun h' => absurd h' h⟩
    · rw [posE_true, e]
      exact decide_eq_decide.mpr ⟨fun h' => by omega, fun h' => absurd h' h⟩

theorem pr_posVE_none : pr (posVE (none : IdxO N M) : Idx (DVE N M) 0) = false := by
  show decide (M ≤ posE (none : IdxO N M) ∧ posE (none : IdxO N M) < M + 2 * N) = false
  rw [posE_none]
  exact decide_eq_false (by omega)

/-- `posE` inverts `atE` on the positions `0, …, 2(N + M)`. -/
theorem posE_atE {n : ℕ} (hn : n ≤ 2 * (N + M)) : posE (atE n : IdxO N M) = n := by
  unfold atE
  by_cases h₁ : n < M
  · rw [diteE_pos h₁, posE_false, ordE_ge_N _ (by simp)]
    simp
  · rw [diteE_neg h₁]
    by_cases h₂ : n < M + N
    · rw [diteE_pos h₂, posE_false, ordE_lt_N _ (by simp; omega)]
      simp
      omega
    · rw [diteE_neg h₂]
      by_cases h₃ : n < M + 2 * N
      · rw [diteE_pos h₃, posE_true, ordE_lt_N _ (by simp; omega)]
        simp
        omega
      · rw [diteE_neg h₃]
        by_cases h₄ : n < 2 * (N + M)
        · rw [diteE_pos h₄, posE_true, ordE_ge_N _ (by simp)]
          simp
          omega
        · rw [diteE_neg h₄, posE_none]
          omega

/-- `atE` inverts `posE`. -/
theorem atE_posE (x : IdxO N M) : atE (posE x) = x := by
  refine posE_injective (posE_atE ?_)
  have := posE_lt x
  rw [DVE_eq] at this
  omega

/-! ### From matrices to operators -/

/-- The highest weight of the model of `gl(V)`: `λ` on the positions of the vectors `(0,a)`, zero
elsewhere. -/
def LamE (lam : Idx N M → K) : Idx (DVE N M) 0 → K :=
  fun i => match atE (i : ℕ) with
    | some (false, a) => lam a
    | _ => 0

/-- The operator of the matrix unit `E_{i,j}` of `gl(V)`. -/
noncomputable def rhoE (lam : Idx N M → K) (i j : IdxO N M) : Op K (DVE N M) 0 :=
  rho (LamE lam) (posVE i) (posVE j)

/-- The parity of the matrix unit `E_{i,j}`. -/
def pvE (i j : IdxO N M) : Bool := pv ((posVE i, posVE j) : Var (DVE N M) 0)

theorem rhoE_rel (lam : Idx N M → K) (i j k l : IdxO N M) :
    rhoE lam i j * rhoE lam k l - sg K (pvE i j) (pvE k l) • (rhoE lam k l * rhoE lam i j)
      = (if j = k then rhoE lam i l else 0)
        - sg K (pvE i j) (pvE k l) • (if l = i then rhoE lam k j else 0) := by
  have h := rho_rel' (LamE lam) (posVE i) (posVE j) (posVE k) (posVE l)
  simp only [posVE_injective.eq_iff] at h
  exact h

/-- The operator of a matrix: `X ↦ ∑ X i j • E_{i,j}`. -/
noncomputable def ThetaE (lam : Idx N M → K) :
    Matrix (IdxO N M) (IdxO N M) K →ₗ[K] Op K (DVE N M) 0 where
  toFun X := ∑ i, ∑ j, X i j • rhoE lam i j
  map_add' X Y := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem ThetaE_single (lam : Idx N M → K) (i j : IdxO N M) (c : K) :
    ThetaE lam (Matrix.single i j c) = c • rhoE lam i j := by
  show ∑ i', ∑ j', (Matrix.single i j c) i' j' • rhoE lam i' j' = _
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · rw [Matrix.single_apply_same]
  · intro b _ hb
    rw [Matrix.single_apply, ite_neg' (fun h => hb h.2.symm), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero (fun j' _ => ?_)
    rw [Matrix.single_apply, ite_neg' (fun h => hb h.1.symm), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem ThetaE_bracket_single (lam : Idx N M → K) (p q : Bool) (i j k l : IdxO N M) (a b : K)
    (ha : a ≠ 0 → pvE i j = p) (hb : b ≠ 0 → pvE k l = q) :
    ThetaE lam (Matrix.single i j a) * ThetaE lam (Matrix.single k l b)
        - sg K p q • (ThetaE lam (Matrix.single k l b) * ThetaE lam (Matrix.single i j a))
      = ThetaE lam (Matrix.single i j a * Matrix.single k l b
          - sg K p q • (Matrix.single k l b * Matrix.single i j a)) := by
  by_cases ha0 : a = 0
  · subst ha0
    simp
  by_cases hb0 : b = 0
  · subst hb0
    simp
  have e1 : Matrix.single i j a * Matrix.single k l b
      = if j = k then Matrix.single i l (a * b) else 0 := by
    split_ifs with h
    · subst h
      rw [Matrix.single_mul_single_same]
    · exact Matrix.single_mul_single_of_ne (c := a) i j k h b
  have e2 : Matrix.single k l b * Matrix.single i j a
      = if l = i then Matrix.single k j (b * a) else 0 := by
    split_ifs with h
    · subst h
      rw [Matrix.single_mul_single_same]
    · exact Matrix.single_mul_single_of_ne (c := b) k l i h a
  have h := rhoE_rel lam i j k l
  rw [ha ha0, hb hb0] at h
  rw [e1, e2, map_sub, map_smul, apply_ite (ThetaE lam), apply_ite (ThetaE lam), map_zero]
  simp only [ThetaE_single, smul_mul_smul_comm]
  have h' := congrArg (fun T : Op K (DVE N M) 0 => (a * b) • T) h
  simp only [smul_sub, smul_ite, smul_zero, smul_comm (a * b) (sg K p q)] at h'
  rw [mul_comm b a]
  simp only [smul_ite, smul_zero]
  exact h'

/-- **Super brackets of homogeneous matrices go to super brackets of operators.** -/
theorem ThetaE_bracket (lam : Idx N M → K) (p q : Bool) (X Y : Matrix (IdxO N M) (IdxO N M) K)
    (hX : ∀ i j, X i j ≠ 0 → pvE i j = p) (hY : ∀ i j, Y i j ≠ 0 → pvE i j = q) :
    ThetaE lam X * ThetaE lam Y - sg K p q • (ThetaE lam Y * ThetaE lam X)
      = ThetaE lam (X * Y - sg K p q • (Y * X)) := by
  have key : ∀ (i j : IdxO N M) (a : K), (a ≠ 0 → pvE i j = p) →
      ThetaE lam (Matrix.single i j a) * ThetaE lam Y
          - sg K p q • (ThetaE lam Y * ThetaE lam (Matrix.single i j a))
        = ThetaE lam (Matrix.single i j a * Y - sg K p q • (Y * Matrix.single i j a)) := by
    intro i j a ha
    let G : Matrix (IdxO N M) (IdxO N M) K →ₗ[K] Op K (DVE N M) 0 :=
      (LinearMap.mulLeft K (ThetaE lam (Matrix.single i j a))) ∘ₗ ThetaE lam
        - sg K p q • ((LinearMap.mulRight K (ThetaE lam (Matrix.single i j a))) ∘ₗ ThetaE lam)
        - ThetaE lam ∘ₗ (LinearMap.mulLeft K (Matrix.single i j a)
            - sg K p q • LinearMap.mulRight K (Matrix.single i j a))
    have hG : G Y = 0 := by
      rw [Matrix.matrix_eq_sum_single Y, map_sum]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [map_sum]
      refine Finset.sum_eq_zero (fun l _ => ?_)
      exact sub_eq_zero.mpr (ThetaE_bracket_single lam p q i j k l a (Y k l) ha (hY k l))
    exact sub_eq_zero.mp hG
  let F : Matrix (IdxO N M) (IdxO N M) K →ₗ[K] Op K (DVE N M) 0 :=
    (LinearMap.mulRight K (ThetaE lam Y)) ∘ₗ ThetaE lam
      - sg K p q • ((LinearMap.mulLeft K (ThetaE lam Y)) ∘ₗ ThetaE lam)
      - ThetaE lam ∘ₗ (LinearMap.mulRight K Y - sg K p q • LinearMap.mulLeft K Y)
  have hF : F X = 0 := by
    rw [Matrix.matrix_eq_sum_single X, map_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    exact sub_eq_zero.mpr (key i j (X i j) (hX i j))
  exact sub_eq_zero.mp hF

/-! ### The matrices of the generators are homogeneous -/

theorem pvE_eq_pvV (i j : IdxO N M) : pvE i j = pvV i j := by
  unfold pvE pvV pv
  rcases i with _ | ⟨b, a⟩ <;> rcases j with _ | ⟨b', a'⟩ <;>
    simp only [pr_posVE_some, pr_posVE_none, pr_posV_some, pr_posV_none]

/-- Every non-zero entry of the matrix of a generator has the parity of the generator. -/
theorem mat_parityE (odd : Bool) (x : Gen N M) (i j : IdxO N M) (h : mat K odd x i j ≠ 0) :
    pvE i j = gpar x := by
  rw [pvE_eq_pvV]
  exact mat_parity odd x i j h

/-! ### The representation of `U(osp(2M|2N))` -/

theorem repE_rel (lam : Idx N M → K) :
    ∀ ⦃x y : FreeAlgebra K (Gen N M)⦄, RelO K false N M x y →
      FreeAlgebra.lift K (fun g : Gen N M => ThetaE lam (mat K false g)) x
        = FreeAlgebra.lift K (fun g : Gen N M => ThetaE lam (mat K false g)) y := by
  intro x y hxy
  have e : ∀ c : Gen N M →₀ K, ThetaE lam (Finsupp.linearCombination K (mat K false) c)
      = Finsupp.linearCombination K (fun g : Gen N M => ThetaE lam (mat K false g)) c :=
    fun c => Finsupp.apply_linearCombination K (ThetaE lam) (mat K false) c
  cases hxy with
  | lin c h =>
    rw [lift_linearCombination, map_zero, ← e c, h, map_zero]
  | bracket x y c h =>
    rw [lift_linearCombination, ← e c, ← h]
    have t := ThetaE_bracket lam (gpar x) (gpar y) _ _ (mat_parityE false x) (mat_parityE false y)
    simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply] at t ⊢
    exact t

/-- The representation of `U(osp(2M|2N))` on the Fock space of `gl(V)` in the order (II). -/
noncomputable def repE (lam : Idx N M → K) : UO K false N M →ₐ[K] Op K (DVE N M) 0 :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (fun g : Gen N M => ThetaE lam (mat K false g)), repE_rel lam⟩

theorem repE_gen (lam : Idx N M → K) (g : Gen N M) :
    repE lam (gen K false g) = ThetaE lam (mat K false g) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K
    (FreeAlgebra.lift K (fun g : Gen N M => ThetaE lam (mat K false g))) (repE_rel lam)
    (FreeAlgebra.ι K g)).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The module over `U(osp(2M|2N))`: the Fock space, with the generators acting by `ThetaE`. -/
def ModelE (_lam : Idx N M → K) : Type u := Fock K (DVE N M) 0

noncomputable instance (lam : Idx N M → K) : AddCommGroup (ModelE lam) :=
  inferInstanceAs (AddCommGroup (Fock K (DVE N M) 0))

noncomputable instance (lam : Idx N M → K) : Module K (ModelE lam) :=
  inferInstanceAs (Module K (Fock K (DVE N M) 0))

noncomputable instance (lam : Idx N M → K) : Module (UO K false N M) (ModelE lam) :=
  Module.compHom (Fock K (DVE N M) 0) (repE lam).toRingHom

/-- The identification of the Fock space with the module. -/
noncomputable def toModelE (lam : Idx N M → K) : Fock K (DVE N M) 0 ≃ₗ[K] ModelE lam :=
  LinearEquiv.refl K (Fock K (DVE N M) 0)

theorem smul_toModelE (lam : Idx N M → K) (x : UO K false N M) (u : Fock K (DVE N M) 0) :
    x • toModelE lam u = toModelE lam (repE lam x u) := rfl

instance (lam : Idx N M → K) : IsScalarTower K (UO K false N M) (ModelE lam) := by
  refine ⟨fun c x u => ?_⟩
  obtain ⟨u, rfl⟩ := (toModelE lam).surjective u
  rw [smul_toModelE, smul_toModelE, map_smul (repE lam) c x, LinearMap.smul_apply,
    (toModelE lam).map_smul]

theorem gen_smul_toModelE (lam : Idx N M → K) (g : Gen N M) (u : Fock K (DVE N M) 0) :
    gen K false g • toModelE lam u = toModelE lam (ThetaE lam (mat K false g) u) := by
  rw [smul_toModelE, repE_gen]

/-! ### The vacuum -/

theorem rhoE_vac_of_lt (lam : Idx N M → K) {i j : IdxO N M} (h : posE i < posE j) :
    rhoE lam i j vac = 0 :=
  (stageHyp_rho (LamE lam)).vacU (posVE i) (posVE j) (posVE j).isLt (Fin.lt_def.mpr h)

theorem rhoE_vac_diag (lam : Idx N M → K) (i : IdxO N M) :
    rhoE lam i i vac = LamE lam (posVE i) • vac :=
  (stageHyp_rho (LamE lam)).vacD (posVE i) (posVE i).isLt

theorem LamE_false (lam : Idx N M → K) (a : Idx N M) :
    LamE lam (posVE (some (false, a))) = lam a := by
  unfold LamE
  rw [posVE_val, atE_posE]

theorem LamE_true (lam : Idx N M → K) (a : Idx N M) :
    LamE lam (posVE (some (true, a))) = 0 := by
  unfold LamE
  rw [posVE_val, atE_posE]

theorem posE_lt_ff {a b : Idx N M} (h : ordE a < ordE b) :
    posE (some (false, a) : IdxO N M) < posE (some (false, b)) := h

theorem posE_lt_tt {a b : Idx N M} (h : ordE a < ordE b) :
    posE (some (true, b) : IdxO N M) < posE (some (true, a)) := by
  have := ordE_lt b
  rw [posE_true, posE_true]
  omega

theorem posE_lt_ft (a b : Idx N M) :
    posE (some (false, a) : IdxO N M) < posE (some (true, b)) := by
  have := ordE_lt a
  have := ordE_lt b
  rw [posE_false, posE_true]
  omega

/-- The vacuum is annihilated by the positive root vectors of (II). -/
theorem isPrimitiveE_vacE (lam : Idx N M → K) :
    IsPrimitiveE K N M (toModelE lam vac) := by
  intro g hg
  rw [gen_smul_toModelE]
  cases g with
  | T a b =>
    have hab : ordE a < ordE b := hg
    simp only [mat, map_add, map_smul, ThetaE_single, one_smul, LinearMap.add_apply,
      LinearMap.smul_apply]
    rw [rhoE_vac_of_lt lam (posE_lt_ff hab), rhoE_vac_of_lt lam (posE_lt_tt hab), map_zero,
      smul_zero, add_zero]
  | P a b =>
    simp only [mat, map_add, map_smul, ThetaE_single, one_smul, LinearMap.add_apply,
      LinearMap.smul_apply]
    rw [rhoE_vac_of_lt lam (posE_lt_ft a b), rhoE_vac_of_lt lam (posE_lt_ft b a), map_zero,
      smul_zero, add_zero]
  | Q a b => exact False.elim hg
  | Rp a => exact False.elim hg
  | Rm a => exact False.elim hg

/-- The vacuum has weight `λ`. -/
theorem hasWeightO_vacE (lam : Idx N M → K) : HasWeightO K false lam (toModelE lam vac) := by
  intro a
  rw [gen_smul_toModelE, algebraMap_smul]
  simp only [mat, map_add, map_smul, ThetaE_single, one_smul, LinearMap.add_apply,
    LinearMap.smul_apply]
  rw [rhoE_vac_diag, rhoE_vac_diag, LamE_false, LamE_true, zero_smul, map_zero, smul_zero,
    add_zero, map_smul]

/-! ### From the Verma module to the model -/

/-- The homomorphism from the Verma module of (II) sending the highest weight vector to the
vacuum. -/
noncomputable def vermaEToModel (lam : Idx N M → K) :
    VermaE lam →ₗ[UO K false N M] ModelE lam :=
  (vermaIdealE lam).liftQ
    (LinearMap.toSpanSingleton (UO K false N M) (ModelE lam) (toModelE lam vac)) (by
      unfold vermaIdealE
      rw [Submodule.span_le]
      rintro x (⟨g, hg, rfl⟩ | ⟨a, rfl⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        exact isPrimitiveE_vacE lam g hg
      · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
          sub_eq_zero]
        exact hasWeightO_vacE lam a)

theorem vermaEToModel_hwvE (lam : Idx N M → K) :
    vermaEToModel lam (hwvE lam) = toModelE lam vac := by
  unfold vermaEToModel hwvE
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

theorem vermaEToModel_smul_hwvE (lam : Idx N M → K) (u : UO K false N M) :
    vermaEToModel lam (u • hwvE lam) = toModelE lam (repE lam u vac) := by
  rw [map_smul, vermaEToModel_hwvE, smul_toModelE]

/-- The Verma module of (II) is not zero. -/
theorem hwvE_ne_zero (lam : Idx N M → K) : hwvE lam ≠ 0 := by
  intro h
  have e := vermaEToModel_hwvE lam
  rw [h, map_zero] at e
  exact vac_ne_zero ((toModelE lam).injective (e.symm.trans (map_zero _).symm))

end OddSingularVector
