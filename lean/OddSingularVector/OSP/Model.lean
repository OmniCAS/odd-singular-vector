/-
A module over `U(osp)` with a highest weight vector of every weight: the Fock space model of a
general linear Lie superalgebra, restricted to `osp`.

The matrices of the generators of `osp` act on the space `V` with basis `IdxO N M`. Order this basis
as

  `(0,0) < (0,1) < ⋯ < (0,r-1) < z < (1,r-1) < ⋯ < (1,0)`,   `r = N + M`

(`posV`). Then the positive root vectors of `osp` are strictly upper triangular, so the Borel
subalgebra of `osp` lies in the Borel subalgebra of `gl(V)` of this order. The parity sequence of `V`
in this order is not the standard one (the odd vectors, those of weight `±δ_i`, are at both ends):
this is why the model of `Model/` is built for an arbitrary parity sequence.

`rho (LamV lam)` is the model of the Verma module of `gl(V)` whose highest weight is `λ` on the
positions `(0,a)` and `0` elsewhere. Sending a matrix `X` to `∑ X i j • rho (posV i) (posV j)`
(`Theta`) turns super brackets of homogeneous matrices into super brackets of operators
(`Theta_bracket`). Since the relations of `UO` are exactly the linear relations and the super
brackets of the matrices `mat x`, this gives a representation `repO` of `U(osp)` on the Fock space,
without computing any bracket of `osp`.

The vacuum is annihilated by the positive root vectors and has weight `λ`, so the Verma module of
`osp` maps to this module (`vermaOToModel`) and is not zero (`hwvO_ne_zero'`).
-/
import OddSingularVector.OSP.Prop9
import OddSingularVector.Model.Stages

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The space `V` as a sequence of positions -/

/-- The number of positions of `V`. -/
abbrev DV (N M : ℕ) : ℕ := 2 * (N + M) + 1

/-- The parity sequence of `V`: the positions of the vectors of weight `±δ_i` are odd. -/
instance (priority := high) ospParity (N M : ℕ) : Parity (DV N M) 0 :=
  ⟨fun i => decide ((i : ℕ) < N ∨ 2 * (N + M) - N < (i : ℕ))⟩

/-- The position of a basis vector of `V`: `(0,a) ↦ a`, the vector of weight zero `↦ N + M`,
`(1,a) ↦ 2(N+M) - a`. -/
def posV : IdxO N M → Idx (DV N M) 0
  | some (false, a) => ⟨(a : ℕ), by have := a.isLt; simp only [DV]; omega⟩
  | none => ⟨N + M, by simp only [DV]; omega⟩
  | some (true, a) => ⟨2 * (N + M) - (a : ℕ), by simp only [DV]; omega⟩

theorem posV_false (a : Idx N M) : ((posV (some (false, a)) : Idx (DV N M) 0) : ℕ) = a := rfl

theorem posV_true (a : Idx N M) :
    ((posV (some (true, a)) : Idx (DV N M) 0) : ℕ) = 2 * (N + M) - (a : ℕ) := rfl

theorem posV_none : ((posV (none : IdxO N M) : Idx (DV N M) 0) : ℕ) = N + M := rfl

theorem posV_injective : Function.Injective (posV (N := N) (M := M)) := by
  intro i j h
  have h' := congrArg (fun x : Idx (DV N M) 0 => (x : ℕ)) h
  rcases i with _ | ⟨_ | _, a⟩ <;> rcases j with _ | ⟨_ | _, b⟩ <;>
    simp only [posV_false, posV_true, posV_none] at h' <;>
    first
    | rfl
    | (have ha := a.isLt; have hb := b.isLt
       exact congrArg (fun c => some (_, c)) (Fin.ext (by omega)))
    | (have ha := a.isLt; exfalso; omega)
    | (have hb := b.isLt; exfalso; omega)

theorem pr_posV_some (b : Bool) (a : Idx N M) :
    pr (posV (some (b, a)) : Idx (DV N M) 0) = decide ((a : ℕ) < N) := by
  have ha := a.isLt
  cases b
  · show decide (_ ∨ _) = decide _
    rw [posV_false]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => Or.inl h⟩
  · show decide (_ ∨ _) = decide _
    rw [posV_true]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => Or.inr (by omega)⟩

theorem pr_posV_none : pr (posV (none : IdxO N M) : Idx (DV N M) 0) = false := by
  show decide (_ ∨ _) = false
  rw [posV_none]
  exact decide_eq_false (by omega)

/-! ### From matrices to operators -/

/-- The highest weight of the model of `gl(V)`: `λ` on the positions `(0,a)`, zero elsewhere. -/
def LamV (lam : Idx N M → K) : Idx (DV N M) 0 → K :=
  fun i => if h : (i : ℕ) < N + M then lam ⟨i, h⟩ else 0

/-- The operator of the matrix unit `E_{i,j}` of `gl(V)`. -/
noncomputable def rhoV (lam : Idx N M → K) (i j : IdxO N M) : Op K (DV N M) 0 :=
  rho (LamV lam) (posV i) (posV j)

/-- The parity of the matrix unit `E_{i,j}`. -/
def pvV (i j : IdxO N M) : Bool := pv ((posV i, posV j) : Var (DV N M) 0)

theorem rhoV_rel (lam : Idx N M → K) (i j k l : IdxO N M) :
    rhoV lam i j * rhoV lam k l - sg K (pvV i j) (pvV k l) • (rhoV lam k l * rhoV lam i j)
      = (if j = k then rhoV lam i l else 0)
        - sg K (pvV i j) (pvV k l) • (if l = i then rhoV lam k j else 0) := by
  have h := rho_rel' (LamV lam) (posV i) (posV j) (posV k) (posV l)
  simp only [posV_injective.eq_iff] at h
  exact h

/-- The operator of a matrix: `X ↦ ∑ X i j • E_{i,j}`. -/
noncomputable def Theta (lam : Idx N M → K) :
    Matrix (IdxO N M) (IdxO N M) K →ₗ[K] Op K (DV N M) 0 where
  toFun X := ∑ i, ∑ j, X i j • rhoV lam i j
  map_add' X Y := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem Theta_single (lam : Idx N M → K) (i j : IdxO N M) (c : K) :
    Theta lam (Matrix.single i j c) = c • rhoV lam i j := by
  show ∑ i', ∑ j', (Matrix.single i j c) i' j' • rhoV lam i' j' = _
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

/-- The bracket of two matrix units with coefficients, when the declared parities are those of the
matrix units with a non-zero coefficient. -/
theorem Theta_bracket_single (lam : Idx N M → K) (p q : Bool) (i j k l : IdxO N M) (a b : K)
    (ha : a ≠ 0 → pvV i j = p) (hb : b ≠ 0 → pvV k l = q) :
    Theta lam (Matrix.single i j a) * Theta lam (Matrix.single k l b)
        - sg K p q • (Theta lam (Matrix.single k l b) * Theta lam (Matrix.single i j a))
      = Theta lam (Matrix.single i j a * Matrix.single k l b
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
  have h := rhoV_rel lam i j k l
  rw [ha ha0, hb hb0] at h
  rw [e1, e2, map_sub, map_smul, apply_ite (Theta lam), apply_ite (Theta lam), map_zero]
  simp only [Theta_single, smul_mul_smul_comm]
  have h' := congrArg (fun T : Op K (DV N M) 0 => (a * b) • T) h
  simp only [smul_sub, smul_ite, smul_zero, smul_comm (a * b) (sg K p q)] at h'
  rw [mul_comm b a]
  simp only [smul_ite, smul_zero]
  exact h'

/-- **Super brackets of homogeneous matrices go to super brackets of operators.** -/
theorem Theta_bracket (lam : Idx N M → K) (p q : Bool) (X Y : Matrix (IdxO N M) (IdxO N M) K)
    (hX : ∀ i j, X i j ≠ 0 → pvV i j = p) (hY : ∀ i j, Y i j ≠ 0 → pvV i j = q) :
    Theta lam X * Theta lam Y - sg K p q • (Theta lam Y * Theta lam X)
      = Theta lam (X * Y - sg K p q • (Y * X)) := by
  -- the difference of the two sides is linear in `X` and in `Y`
  have key : ∀ (i j : IdxO N M) (a : K), (a ≠ 0 → pvV i j = p) →
      Theta lam (Matrix.single i j a) * Theta lam Y
          - sg K p q • (Theta lam Y * Theta lam (Matrix.single i j a))
        = Theta lam (Matrix.single i j a * Y - sg K p q • (Y * Matrix.single i j a)) := by
    intro i j a ha
    let G : Matrix (IdxO N M) (IdxO N M) K →ₗ[K] Op K (DV N M) 0 :=
      (LinearMap.mulLeft K (Theta lam (Matrix.single i j a))) ∘ₗ Theta lam
        - sg K p q • ((LinearMap.mulRight K (Theta lam (Matrix.single i j a))) ∘ₗ Theta lam)
        - Theta lam ∘ₗ (LinearMap.mulLeft K (Matrix.single i j a)
            - sg K p q • LinearMap.mulRight K (Matrix.single i j a))
    have hG : G Y = 0 := by
      rw [Matrix.matrix_eq_sum_single Y, map_sum]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [map_sum]
      refine Finset.sum_eq_zero (fun l _ => ?_)
      exact sub_eq_zero.mpr (Theta_bracket_single lam p q i j k l a (Y k l) ha (hY k l))
    exact sub_eq_zero.mp hG
  let F : Matrix (IdxO N M) (IdxO N M) K →ₗ[K] Op K (DV N M) 0 :=
    (LinearMap.mulRight K (Theta lam Y)) ∘ₗ Theta lam
      - sg K p q • ((LinearMap.mulLeft K (Theta lam Y)) ∘ₗ Theta lam)
      - Theta lam ∘ₗ (LinearMap.mulRight K Y - sg K p q • LinearMap.mulLeft K Y)
  have hF : F X = 0 := by
    rw [Matrix.matrix_eq_sum_single X, map_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    exact sub_eq_zero.mpr (key i j (X i j) (hX i j))
  exact sub_eq_zero.mp hF

/-! ### The matrices of the generators are homogeneous -/

theorem single_apply_ne_zero {i0 j0 i j : IdxO N M} (h : Matrix.single i0 j0 (1 : K) i j ≠ 0) :
    i0 = i ∧ j0 = j := by
  by_contra hne
  exact h (by rw [Matrix.single_apply, ite_neg' hne])

theorem pvV_some (b b' : Bool) (a a' : Idx N M) :
    pvV (some (b, a)) (some (b', a')) = xor (decide ((a : ℕ) < N)) (decide ((a' : ℕ) < N)) := by
  unfold pvV pv
  rw [pr_posV_some, pr_posV_some]

theorem pvV_some_none (b : Bool) (a : Idx N M) :
    pvV (some (b, a)) (none : IdxO N M) = decide ((a : ℕ) < N) := by
  unfold pvV pv
  rw [pr_posV_some, pr_posV_none, Bool.xor_false]

theorem pvV_none_some (b : Bool) (a : Idx N M) :
    pvV (none : IdxO N M) (some (b, a)) = decide ((a : ℕ) < N) := by
  unfold pvV pv
  rw [pr_posV_some, pr_posV_none, Bool.false_xor]

/-- Every non-zero entry of the matrix of a generator has the parity of the generator. -/
theorem mat_parity (odd : Bool) (x : Gen N M) (i j : IdxO N M) (h : mat K odd x i j ≠ 0) :
    pvV i j = gpar x := by
  have two : ∀ {A B : Matrix (IdxO N M) (IdxO N M) K} {c : K}, (A + c • B) i j ≠ 0 →
      A i j ≠ 0 ∨ B i j ≠ 0 := by
    intro A B c hne
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hne (by rw [Matrix.add_apply, Matrix.smul_apply, hcon.1, hcon.2, smul_zero, add_zero])
  cases x with
  | T a b =>
    rcases two h with h1 | h1 <;> obtain ⟨rfl, rfl⟩ := single_apply_ne_zero h1 <;>
      rw [pvV_some] <;> show _ = (decide ((a : ℕ) < N) != decide ((b : ℕ) < N)) <;>
      generalize decide ((a : ℕ) < N) = x <;> generalize decide ((b : ℕ) < N) = y <;>
      cases x <;> cases y <;> rfl
  | P a b =>
    rcases two h with h1 | h1 <;> obtain ⟨rfl, rfl⟩ := single_apply_ne_zero h1 <;>
      rw [pvV_some] <;> show _ = (decide ((a : ℕ) < N) != decide ((b : ℕ) < N)) <;>
      generalize decide ((a : ℕ) < N) = x <;> generalize decide ((b : ℕ) < N) = y <;>
      cases x <;> cases y <;> rfl
  | Q a b =>
    rcases two h with h1 | h1 <;> obtain ⟨rfl, rfl⟩ := single_apply_ne_zero h1 <;>
      rw [pvV_some] <;> show _ = (decide ((a : ℕ) < N) != decide ((b : ℕ) < N)) <;>
      generalize decide ((a : ℕ) < N) = x <;> generalize decide ((b : ℕ) < N) = y <;>
      cases x <;> cases y <;> rfl
  | Rp a =>
    cases odd
    · exact absurd rfl h
    · rcases two h with h1 | h1 <;> obtain ⟨rfl, rfl⟩ := single_apply_ne_zero h1
      · rw [pvV_some_none]; rfl
      · rw [pvV_none_some]; rfl
  | Rm a =>
    cases odd
    · exact absurd rfl h
    · have h' : (Matrix.single (some (true, a)) none (1 : K)
          + (-1 : K) • Matrix.single none (some (false, a)) 1 :
            Matrix (IdxO N M) (IdxO N M) K) i j ≠ 0 := by
        rw [neg_one_smul, ← sub_eq_add_neg]
        exact h
      rcases two h' with h1 | h1 <;> obtain ⟨rfl, rfl⟩ := single_apply_ne_zero h1
      · rw [pvV_some_none]; rfl
      · rw [pvV_none_some]; rfl

/-! ### The representation of `U(osp)` -/

theorem lift_linearCombination {A : Type*} [Ring A] [Algebra K A] (f : Gen N M → A)
    (c : Gen N M →₀ K) :
    FreeAlgebra.lift K f (Finsupp.linearCombination K (FreeAlgebra.ι K) c)
      = Finsupp.linearCombination K f c := by
  have e := Finsupp.apply_linearCombination K (FreeAlgebra.lift K f).toLinearMap
    (FreeAlgebra.ι K) c
  have e' : (FreeAlgebra.lift K f).toLinearMap ∘ FreeAlgebra.ι K = f :=
    funext fun x => FreeAlgebra.lift_ι_apply f x
  rw [e'] at e
  exact e

theorem repO_rel (odd : Bool) (lam : Idx N M → K) :
    ∀ ⦃x y : FreeAlgebra K (Gen N M)⦄, RelO K odd N M x y →
      FreeAlgebra.lift K (fun g : Gen N M => Theta lam (mat K odd g)) x
        = FreeAlgebra.lift K (fun g : Gen N M => Theta lam (mat K odd g)) y := by
  intro x y hxy
  have e : ∀ c : Gen N M →₀ K, Theta lam (Finsupp.linearCombination K (mat K odd) c)
      = Finsupp.linearCombination K (fun g : Gen N M => Theta lam (mat K odd g)) c :=
    fun c => Finsupp.apply_linearCombination K (Theta lam) (mat K odd) c
  cases hxy with
  | lin c h =>
    rw [lift_linearCombination, map_zero, ← e c, h, map_zero]
  | bracket x y c h =>
    rw [lift_linearCombination, ← e c, ← h]
    have t := Theta_bracket lam (gpar x) (gpar y) _ _ (mat_parity odd x) (mat_parity odd y)
    simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply] at t ⊢
    exact t

/-- The representation of `U(osp)` on the Fock space of `gl(V)`. -/
noncomputable def repO (odd : Bool) (lam : Idx N M → K) :
    UO K odd N M →ₐ[K] Op K (DV N M) 0 :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (fun g : Gen N M => Theta lam (mat K odd g)), repO_rel odd lam⟩

theorem repO_gen (odd : Bool) (lam : Idx N M → K) (g : Gen N M) :
    repO odd lam (gen K odd g) = Theta lam (mat K odd g) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K
    (FreeAlgebra.lift K (fun g : Gen N M => Theta lam (mat K odd g))) (repO_rel odd lam)
    (FreeAlgebra.ι K g)).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The module over `U(osp)`: the Fock space of `gl(V)`, with the generators acting by `Theta`. -/
def ModelO (_odd : Bool) (_lam : Idx N M → K) : Type u := Fock K (DV N M) 0

noncomputable instance (odd : Bool) (lam : Idx N M → K) : AddCommGroup (ModelO odd lam) :=
  inferInstanceAs (AddCommGroup (Fock K (DV N M) 0))

noncomputable instance (odd : Bool) (lam : Idx N M → K) : Module K (ModelO odd lam) :=
  inferInstanceAs (Module K (Fock K (DV N M) 0))

noncomputable instance (odd : Bool) (lam : Idx N M → K) :
    Module (UO K odd N M) (ModelO odd lam) :=
  Module.compHom (Fock K (DV N M) 0) (repO odd lam).toRingHom

/-- The identification of the Fock space with the module. -/
noncomputable def toModelO (odd : Bool) (lam : Idx N M → K) :
    Fock K (DV N M) 0 ≃ₗ[K] ModelO odd lam := LinearEquiv.refl K (Fock K (DV N M) 0)

theorem smul_toModelO (odd : Bool) (lam : Idx N M → K) (x : UO K odd N M)
    (u : Fock K (DV N M) 0) :
    x • toModelO odd lam u = toModelO odd lam (repO odd lam x u) := rfl

instance (odd : Bool) (lam : Idx N M → K) : IsScalarTower K (UO K odd N M) (ModelO odd lam) := by
  refine ⟨fun c x u => ?_⟩
  obtain ⟨u, rfl⟩ := (toModelO odd lam).surjective u
  rw [smul_toModelO, smul_toModelO, map_smul (repO odd lam) c x, LinearMap.smul_apply,
    (toModelO odd lam).map_smul]

theorem gen_smul_toModelO (odd : Bool) (lam : Idx N M → K) (g : Gen N M)
    (u : Fock K (DV N M) 0) :
    gen K odd g • toModelO odd lam u = toModelO odd lam (Theta lam (mat K odd g) u) := by
  rw [smul_toModelO, repO_gen]

/-! ### The vacuum -/

theorem rhoV_vac_of_lt (lam : Idx N M → K) {i j : IdxO N M}
    (h : ((posV i : Idx (DV N M) 0) : ℕ) < (posV j : Idx (DV N M) 0)) : rhoV lam i j vac = 0 :=
  (stageHyp_rho (LamV lam)).vacU (posV i) (posV j) (posV j).isLt (Fin.lt_def.mpr h)

theorem rhoV_vac_diag (lam : Idx N M → K) (i : IdxO N M) :
    rhoV lam i i vac = LamV lam (posV i) • vac :=
  (stageHyp_rho (LamV lam)).vacD (posV i) (posV i).isLt

theorem LamV_false (lam : Idx N M → K) (a : Idx N M) :
    LamV lam (posV (some (false, a))) = lam a := by
  unfold LamV
  split_ifs with h
  · rfl
  · exact absurd (by rw [posV_false]; exact a.isLt) h

theorem LamV_true (lam : Idx N M → K) (a : Idx N M) :
    LamV lam (posV (some (true, a))) = 0 := by
  unfold LamV
  split_ifs with h
  · exfalso
    rw [posV_true] at h
    have := a.isLt
    omega
  · rfl

/-- The vacuum is annihilated by the positive root vectors. -/
theorem isPrimitiveO_vacO (odd : Bool) (lam : Idx N M → K) :
    IsPrimitiveO K odd N M (toModelO odd lam vac) := by
  intro g hg
  rw [gen_smul_toModelO]
  cases g with
  | T a b =>
    have hab : (a : ℕ) < b := Fin.lt_def.mp hg
    have hb := b.isLt
    simp only [mat, map_add, map_smul, Theta_single, one_smul, LinearMap.add_apply,
      LinearMap.smul_apply]
    rw [rhoV_vac_of_lt lam (by rw [posV_false, posV_false]; exact hab),
      rhoV_vac_of_lt lam (by rw [posV_true, posV_true]; omega), map_zero, smul_zero, add_zero]
  | P a b =>
    have ha := a.isLt
    have hb := b.isLt
    simp only [mat, map_add, map_smul, Theta_single, one_smul, LinearMap.add_apply,
      LinearMap.smul_apply]
    rw [rhoV_vac_of_lt lam (by rw [posV_false, posV_true]; omega),
      rhoV_vac_of_lt lam (by rw [posV_false, posV_true]; omega), map_zero, smul_zero, add_zero]
  | Q a b => exact False.elim hg
  | Rp a =>
    have ha := a.isLt
    cases odd
    · simp [mat]
    · simp only [mat, ite_true, map_add, map_smul, Theta_single, one_smul, LinearMap.add_apply,
        LinearMap.smul_apply]
      rw [rhoV_vac_of_lt lam (by rw [posV_false, posV_none]; omega),
        rhoV_vac_of_lt lam (by rw [posV_none, posV_true]; omega), map_zero, smul_zero, add_zero]
  | Rm a => exact False.elim hg

/-- The vacuum has weight `λ`. -/
theorem hasWeightO_vacO (odd : Bool) (lam : Idx N M → K) :
    HasWeightO K odd lam (toModelO odd lam vac) := by
  intro a
  rw [gen_smul_toModelO, algebraMap_smul]
  simp only [mat, map_add, map_smul, Theta_single, one_smul, LinearMap.add_apply,
    LinearMap.smul_apply]
  rw [rhoV_vac_diag, rhoV_vac_diag, LamV_false, LamV_true, zero_smul, map_zero, smul_zero,
    add_zero, map_smul]

/-! ### From the Verma module of `osp` to the model -/

/-- The homomorphism from the Verma module of `osp` sending the highest weight vector to the
vacuum. -/
noncomputable def vermaOToModel (odd : Bool) (lam : Idx N M → K) :
    VermaO odd lam →ₗ[UO K odd N M] ModelO odd lam :=
  (vermaIdealO odd lam).liftQ
    (LinearMap.toSpanSingleton (UO K odd N M) (ModelO odd lam) (toModelO odd lam vac)) (by
      unfold vermaIdealO
      rw [Submodule.span_le]
      rintro x (⟨g, hg, rfl⟩ | ⟨a, rfl⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        exact isPrimitiveO_vacO odd lam g hg
      · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
          sub_eq_zero]
        exact hasWeightO_vacO odd lam a)

theorem vermaOToModel_hwvO (odd : Bool) (lam : Idx N M → K) :
    vermaOToModel odd lam (hwvO odd lam) = toModelO odd lam vac := by
  unfold vermaOToModel hwvO
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-- **The Verma module of `osp` is not zero.** -/
theorem hwvO_ne_zero' (odd : Bool) (lam : Idx N M → K) : hwvO odd lam ≠ 0 := by
  intro h
  have e := vermaOToModel_hwvO odd lam
  rw [h, map_zero] at e
  exact vac_ne_zero ((toModelO odd lam).injective (e.symm.trans (map_zero _).symm))

end OddSingularVector
