/-
The model of the Verma module `M(λ)` of `gl(m|n)`.

Iterating `step` over the positions `0, 1, …, m + n - 1` gives operators `rho lam i j` on the Fock
space satisfying the relations of `gl(m|n)` (`rho_rel`), hence a `U(gl(m|n))`-module `Model lam`
in which the vacuum is annihilated by `n⁺` and has weight `λ`. By the universal property of the
quotient there is a homomorphism `vermaToModel : M(λ) → Model lam` sending `v_λ⁺` to the vacuum.

Consequences proved here, for every field `K`:

* `hwv_ne_zero'`: the Verma module is not zero;
* `S_smul_hwv_ne_zero'`: the vector `S_{-β} v_λ⁺` is not zero (for every weight `λ`).
-/
import OddSingularVector.Model.Induct
import OddSingularVector.Singular

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {m n : ℕ}

/-! ### All stages -/

/-- The operators of the stage `k` (they represent `gl` of the positions `< k`). -/
noncomputable def Rst (lam : Idx m n → K) : ℕ → Idx m n → Idx m n → Op K m n
  | 0 => fun _ _ => 0
  | k + 1 => if h : k < m + n then step lam ⟨k, h⟩ (Rst lam k) else Rst lam k

theorem stageHyp_Rst (lam : Idx m n → K) : ∀ k, k ≤ m + n → StageHyp lam k (Rst lam k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun a _ _ _ ha => absurd ha (Nat.not_lt_zero _),
      fun a _ ha => absurd ha (Nat.not_lt_zero _), fun a _ ha => absurd ha (Nat.not_lt_zero _),
      fun _ b hb => absurd hb (Nat.not_lt_zero _), fun a ha => absurd ha (Nat.not_lt_zero _),
      fun a _ ha => absurd ha (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    have h : k < m + n := by omega
    have e : Rst lam (k + 1) = step lam ⟨k, h⟩ (Rst lam k) := by simp [Rst, h]
    rw [e]
    exact stageHyp_step (κ := ⟨k, h⟩) rfl (ih (by omega))

/-- The operator representing `E_{i,j}`. -/
noncomputable def rho (lam : Idx m n → K) (i j : Idx m n) : Op K m n := Rst lam (m + n) i j

theorem stageHyp_rho (lam : Idx m n → K) : StageHyp lam (m + n) (rho lam) :=
  stageHyp_Rst lam (m + n) le_rfl

/-- The operators `rho lam i j` satisfy the defining relations of `U(gl(m|n))`. -/
theorem rho_rel (lam : Idx m n → K) (i j k l : Idx m n) :
    rho lam i j * rho lam k l - sgn K i j k l • (rho lam k l * rho lam i j)
      = (if j = k then rho lam i l else 0) - sgn K i j k l • (if l = i then rho lam k j else 0) := by
  have h := (stageHyp_rho lam).rel i j k l i.isLt j.isLt k.isLt l.isLt
  rw [Df_Mu] at h
  rw [sgn_eq_sg]
  exact sub_eq_zero.mp h

theorem rho_lift_rel (lam : Idx m n → K) :
    ∀ ⦃x y : FreeAlgebra K (Idx m n × Idx m n)⦄, Rel K m n x y →
      FreeAlgebra.lift K (fun ij : Idx m n × Idx m n => rho lam ij.1 ij.2) x
        = FreeAlgebra.lift K (fun ij : Idx m n × Idx m n => rho lam ij.1 ij.2) y := by
  intro x y hxy
  cases hxy with
  | bracket i j k l =>
    simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift K (fun ij : Idx m n × Idx m n => rho lam ij.1 ij.2)), map_zero]
    exact rho_rel lam i j k l

/-- The representation of `U(gl(m|n))` on the Fock space. -/
noncomputable def repHom (lam : Idx m n → K) : U K m n →ₐ[K] Op K m n :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (fun ij : Idx m n × Idx m n => rho lam ij.1 ij.2), rho_lift_rel lam⟩

theorem repHom_E (lam : Idx m n → K) (i j : Idx m n) : repHom lam (E K i j) = rho lam i j :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K
    (FreeAlgebra.lift K (fun ij : Idx m n × Idx m n => rho lam ij.1 ij.2)) (rho_lift_rel lam)
    (FreeAlgebra.ι K (i, j))).trans (FreeAlgebra.lift_ι_apply _ _)

/-! ### The model as a module -/

/-- The model of the Verma module: the Fock space, with `E_{i,j}` acting by `rho lam i j`. -/
def Model (_lam : Idx m n → K) : Type u := Fock K m n

noncomputable instance (lam : Idx m n → K) : AddCommGroup (Model lam) :=
  inferInstanceAs (AddCommGroup (Fock K m n))

noncomputable instance (lam : Idx m n → K) : Module K (Model lam) :=
  inferInstanceAs (Module K (Fock K m n))

noncomputable instance (lam : Idx m n → K) : Module (U K m n) (Model lam) :=
  Module.compHom (Fock K m n) (repHom lam).toRingHom

/-- The identification of the Fock space with the model. -/
noncomputable def toModel (lam : Idx m n → K) : Fock K m n ≃ₗ[K] Model lam := LinearEquiv.refl K (Fock K m n)

theorem smul_toModel (lam : Idx m n → K) (x : U K m n) (u : Fock K m n) :
    x • toModel lam u = toModel lam (repHom lam x u) := rfl

instance (lam : Idx m n → K) : IsScalarTower K (U K m n) (Model lam) := by
  refine ⟨fun c x u => ?_⟩
  obtain ⟨u, rfl⟩ := (toModel lam).surjective u
  rw [smul_toModel, smul_toModel, map_smul, LinearMap.smul_apply, map_smul]

theorem E_smul_toModel (lam : Idx m n → K) (i j : Idx m n) (u : Fock K m n) :
    E K i j • toModel lam u = toModel lam (rho lam i j u) := by
  rw [smul_toModel, repHom_E]

theorem isPrimitive_vacM (lam : Idx m n → K) : IsPrimitive K m n (toModel lam vac) := by
  intro i j hij
  rw [E_smul_toModel, (stageHyp_rho lam).vacU i j j.isLt hij, map_zero]

theorem hasWeight_vacM (lam : Idx m n → K) : HasWeight K lam (toModel lam vac) := by
  rw [hasWeight_iff]
  intro i
  rw [E_smul_toModel, (stageHyp_rho lam).vacD i i.isLt, map_smul]

/-- A lowering operator `E_{a,b}` (`a > b`) acts as the creation operator `y (a, b)` on vectors
without variables `(x, a)`, `x > a`. -/
theorem E_smul_toModel_low (lam : Idx m n → K) {a b : Idx m n} (hba : b < a) {u : Fock K m n}
    (hu : ∀ x : Idx m n, a < x → d (x, a) u = 0) :
    E K a b • toModel lam u = toModel lam (y (a, b) u) := by
  rw [E_smul_toModel, (stageHyp_rho lam).low a b a.isLt hba u hu]

/-! ### From the Verma module to the model -/

/-- The homomorphism `M(λ) → Model lam` sending the highest weight vector to the vacuum. -/
noncomputable def vermaToModel (lam : Idx m n → K) : Verma lam →ₗ[U K m n] Model lam :=
  (vermaIdeal lam).liftQ (LinearMap.toSpanSingleton (U K m n) (Model lam) (toModel lam vac)) (by
    unfold vermaIdeal
    rw [Submodule.span_le]
    rintro x (⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact isPrimitive_vacM lam i j hij
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
        sub_eq_zero]
      exact hasWeight_vacM lam i)

theorem vermaToModel_hwv (lam : Idx m n → K) : vermaToModel lam (hwv lam) = toModel lam vac := by
  unfold vermaToModel hwv
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-- **The Verma module is not zero.** -/
theorem hwv_ne_zero' (lam : Idx m n → K) : hwv lam ≠ 0 := by
  intro h
  have e := vermaToModel_hwv lam
  rw [h, map_zero] at e
  exact vac_ne_zero ((toModel lam).injective (e.symm.trans (map_zero _).symm))

/-! ### The vector `S v` in the model -/

section Nonvanishing

variable (lam : Idx m n → K) (p q : Idx m n)

/-- The recursion of `Singular.lean` in the Fock space, with creation operators. -/
noncomputable def fvec : ℕ → Idx m n → Fock K m n
  | 0, x => y (x, p) vac
  | k + 1, x =>
    cCoeff lam p q (posOr p ((p : ℕ) + k + 1)) • fvec k x
      + y (x, posOr p ((p : ℕ) + k + 1)) (fvec k (posOr p ((p : ℕ) + k + 1)))

theorem d_y_apply (v v' : Var m n) (u : Fock K m n) :
    d v (y v' u) = sg K (pv v) (pv v') • y v' (d v u) + (if v = v' then u else 0) := by
  have e := congrArg (fun T : Op K m n => T u) (d_mul_y (K := K) v v')
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, ite_op_apply,
    Module.End.one_apply] at e
  exact e

theorem d_y_apply_of_ne {v v' : Var m n} (h : v ≠ v') {u : Fock K m n} (hu : d v u = 0) :
    d v (y v' u) = 0 := by
  rw [d_y_apply, hu, map_zero, smul_zero, ite_neg' h, add_zero]

/-- `fvec k x` has no variables in the rows `> x`. -/
theorem fvec_row : ∀ (k : ℕ) (x a b : Idx m n), x < a → (p : ℕ) + k < x →
    d (a, b) (fvec lam p q k x) = 0 := by
  intro k
  induction k with
  | zero =>
    intro x a b hxa _
    exact d_y_apply_of_ne (fun e => (ne_of_gt hxa) (congrArg Prod.fst e)) (d_vac _)
  | succ k ih =>
    intro x a b hxa hx
    have hlt : (p : ℕ) + k + 1 < m + n := by have := x.isLt; omega
    have hr : ((posOr p ((p : ℕ) + k + 1) : Idx m n) : ℕ) = (p : ℕ) + k + 1 := posOr_val hlt
    have hrx : posOr p ((p : ℕ) + k + 1) < x := by rw [Fin.lt_def, hr]; omega
    simp only [fvec, map_add, map_smul]
    rw [ih x a b hxa (by omega),
      d_y_apply_of_ne (fun e => (ne_of_gt hxa) (congrArg Prod.fst e))
        (ih _ a b (lt_trans hrx hxa) (by rw [hr]; omega)),
      smul_zero, add_zero]

/-- `fvec k x` has no variables in the columns `> p + k`. -/
theorem fvec_col : ∀ (k : ℕ) (x a b : Idx m n), (p : ℕ) + k < b → (p : ℕ) + k < x →
    d (a, b) (fvec lam p q k x) = 0 := by
  intro k
  induction k with
  | zero =>
    intro x a b hb _
    refine d_y_apply_of_ne (fun e => ?_) (d_vac _)
    have := congrArg (fun v : Var m n => (v.2 : ℕ)) e
    simp only at this
    omega
  | succ k ih =>
    intro x a b hb hx
    have hlt : (p : ℕ) + k + 1 < m + n := by have := x.isLt; omega
    have hr : ((posOr p ((p : ℕ) + k + 1) : Idx m n) : ℕ) = (p : ℕ) + k + 1 := posOr_val hlt
    simp only [fvec, map_add, map_smul]
    rw [ih x a b (by omega) (by omega), d_y_apply_of_ne (fun e => ?_)
      (ih _ a b (by omega) (by rw [hr]; omega)), smul_zero, add_zero]
    have := congrArg (fun v : Var m n => (v.2 : ℕ)) e
    simp only [hr] at this
    omega

/-- The composition of annihilation operators that extracts the coefficient of the longest chain. -/
noncomputable def extr : ℕ → Idx m n → Op K m n
  | 0, x => d (x, p)
  | k + 1, x => extr k (posOr p ((p : ℕ) + k + 1)) * d (x, posOr p ((p : ℕ) + k + 1))

theorem extr_fvec : ∀ (k : ℕ) (x : Idx m n), (p : ℕ) + k < x →
    extr p k x (fvec lam p q k x) = vac := by
  intro k
  induction k with
  | zero =>
    intro x _
    simp only [extr, fvec]
    rw [d_y_apply, d_vac, map_zero, smul_zero, ite_pos' rfl, zero_add]
  | succ k ih =>
    intro x hx
    have hlt : (p : ℕ) + k + 1 < m + n := by have := x.isLt; omega
    have hr : ((posOr p ((p : ℕ) + k + 1) : Idx m n) : ℕ) = (p : ℕ) + k + 1 := posOr_val hlt
    have hrx : posOr p ((p : ℕ) + k + 1) < x := by rw [Fin.lt_def, hr]; omega
    simp only [extr, fvec, Module.End.mul_apply, map_add, map_smul]
    rw [fvec_col lam p q k x x _ (by rw [hr]; omega) (by omega), d_y_apply,
      fvec_row lam p q k _ x _ hrx (by rw [hr]; omega), map_zero, smul_zero, ite_pos' rfl,
      zero_add, map_zero, smul_zero, zero_add]
    exact ih _ (by rw [hr]; omega)

/-- The vectors of the recursion, computed in the model. -/
theorem hvec_eq_fvec : ∀ (k : ℕ) (x : Idx m n), (p : ℕ) + k < x →
    hvec lam p q (toModel lam vac) k x = toModel lam (fvec lam p q k x) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [hvec_zero]
    exact E_smul_toModel_low lam (by rw [Fin.lt_def]; omega) (fun _ _ => d_vac _)
  | succ k ih =>
    intro x hx
    have hlt : (p : ℕ) + k + 1 < m + n := by have := x.isLt; omega
    have hr : ((posOr p ((p : ℕ) + k + 1) : Idx m n) : ℕ) = (p : ℕ) + k + 1 := posOr_val hlt
    have hrx : posOr p ((p : ℕ) + k + 1) < x := by rw [Fin.lt_def, hr]; omega
    rw [hvec_succ lam p q (toModel lam vac) k x _ hr, ih x (by omega), ih _ (by rw [hr]; omega),
      E_smul_toModel_low lam hrx
        (fun x' hx' => fvec_row lam p q k _ x' x (lt_trans hrx hx') (by rw [hr]; omega))]
    simp only [fvec, map_add, map_smul]

end Nonvanishing

/-- **The vector `S_{-β} v` is not zero in the model.** -/
theorem S_smul_vacM_ne_zero (lam : Idx m n → K) {p q : Idx m n} (hpq : (p : ℕ) < q) :
    S lam p q • toModel lam vac ≠ 0 := by
  rw [S_smul_eq_hvec hpq, hvec_eq_fvec lam p q _ q (by omega)]
  intro h
  have h0 : fvec lam p q ((q : ℕ) - p - 1) q = 0 :=
    (toModel lam).injective (h.trans (map_zero _).symm)
  have e := extr_fvec lam p q ((q : ℕ) - p - 1) q (by omega)
  rw [h0, map_zero] at e
  exact vac_ne_zero e.symm

/-- **Theorem 1, the vector is not zero** (for every field and every weight). -/
theorem S_smul_hwv_ne_zero' (lam : Idx m n → K) {p q : Idx m n} (hpq : (p : ℕ) < q) :
    S lam p q • hwv lam ≠ 0 := by
  intro h
  have e : vermaToModel lam (S lam p q • hwv lam) = S lam p q • toModel lam vac := by
    rw [map_smul, vermaToModel_hwv]
  rw [h, map_zero] at e
  exact S_smul_vacM_ne_zero lam hpq e.symm

end OddSingularVector
