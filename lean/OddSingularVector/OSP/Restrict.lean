/-
Restriction from the Fock space of `gl(V)` to the Fock space of `gl(N|M)`.

The positions `(0,a)` of `V` form a block that is a copy of the positions of `gl(N|M)` (`uV`), with
the same parities of the matrix units. `Phi` is the map between the Fock spaces that keeps the
variables of this block and sends every other variable to zero. It is compatible with the creation
and annihilation operators of the block (`Phi_y`, `Phi_d`) and kills the creation operators of the
other variables (`Phi_y_out`).
-/
import OddSingularVector.OSP.Model
import OddSingularVector.Model.Unique

namespace OddSingularVector

open TensorProduct

universe u

variable {K : Type u} [Field K] {N M : ℕ}

attribute [local instance] stdParity

local notation:100 p " ⊗ᶠ " w:101 => Fock.tmul p w

/-! ### The block of the positions `(0,a)` -/

/-- A position of `gl(N|M)` as a position of `V`. -/
def uV (a : Idx N M) : Idx (DV N M) 0 := posV (some (false, a))

theorem uV_val (a : Idx N M) : ((uV a : Idx (DV N M) 0) : ℕ) = a := rfl

theorem uV_injective : Function.Injective (uV (N := N) (M := M)) := by
  intro a b h
  exact Fin.ext (by have := congrArg (fun x : Idx (DV N M) 0 => (x : ℕ)) h; simpa [uV_val] using this)

/-- A variable of `gl(N|M)` as a variable of `V`. -/
def vV (v : Var N M) : Var (DV N M) 0 := (uV v.1, uV v.2)

theorem vV_injective : Function.Injective (vV (N := N) (M := M)) := by
  intro v w h
  exact Prod.ext (uV_injective (congrArg Prod.fst h)) (uV_injective (congrArg Prod.snd h))

/-- The parities of the variables agree. -/
theorem pv_vV (v : Var N M) : pv (vV v) = pv v := by
  unfold pv vV
  show xor (pr (posV (some (false, v.1)))) (pr (posV (some (false, v.2)))) = xor (pr v.1) (pr v.2)
  rw [pr_posV_some, pr_posV_some]
  show _ = xor (decide (N ≤ (v.1 : ℕ))) (decide (N ≤ (v.2 : ℕ)))
  by_cases h1 : (v.1 : ℕ) < N <;> by_cases h2 : (v.2 : ℕ) < N <;>
    simp [h1, h2, Nat.not_le.mpr, Nat.not_lt.mp]

/-- A variable of `V` lies in the block. -/
def InB (w : Var (DV N M) 0) : Prop := (w.1 : ℕ) < N + M ∧ (w.2 : ℕ) < N + M

instance (w : Var (DV N M) 0) : Decidable (InB (N := N) (M := M) w) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A variable of the block, as a variable of `gl(N|M)`. -/
def blk (w : Var (DV N M) 0) (h : InB (N := N) (M := M) w) : Var N M := (⟨w.1, h.1⟩, ⟨w.2, h.2⟩)

theorem inB_vV (v : Var N M) : InB (vV v) := ⟨v.1.isLt, v.2.isLt⟩

theorem blk_vV (v : Var N M) (h : InB (vV v)) : blk (vV v) h = v := rfl

theorem vV_blk (w : Var (DV N M) 0) (h : InB (N := N) (M := M) w) : vV (blk w h) = w :=
  Prod.ext (Fin.ext rfl) (Fin.ext rfl)

theorem not_inB_of_ne_vV {w : Var (DV N M) 0} (h : ∀ v : Var N M, vV v ≠ w) :
    ¬ InB (N := N) (M := M) w := fun hw => h (blk w hw) (vV_blk w hw)

/-! ### The map `Phi` -/

/-- An even variable of `gl(N|M)` as an even variable of `V`. -/
def embB (b : BVar N M) : BVar (DV N M) 0 := ⟨vV b.1, by rw [pv_vV]; exact b.2⟩

/-- An odd variable of `gl(N|M)` as an odd variable of `V`. -/
def embF (f : FVar N M) : FVar (DV N M) 0 := ⟨vV f.1, by rw [pv_vV]; exact f.2⟩

theorem embF_injective : Function.Injective (embF (N := N) (M := M)) := by
  intro f g h
  exact Subtype.ext (vV_injective (congrArg Subtype.val h))

/-- The polynomial part: the even variables outside the block go to zero. -/
noncomputable def PhiB :
    MvPolynomial (BVar (DV N M) 0) K →ₐ[K] MvPolynomial (BVar N M) K :=
  MvPolynomial.aeval (fun w : BVar (DV N M) 0 =>
    if h : InB (N := N) (M := M) w.1 then
      MvPolynomial.X (⟨blk w.1 h, by rw [← pv_vV, vV_blk]; exact w.2⟩ : BVar N M)
    else 0)

/-- The exterior part: the odd variables outside the block go to zero. -/
noncomputable def PhiF :
    ExteriorAlgebra K (FVar (DV N M) 0 → K) →ₐ[K] ExteriorAlgebra K (FVar N M → K) :=
  ExteriorAlgebra.map (LinearMap.funLeft K K (embF (N := N) (M := M)))

/-- The restriction to the block. -/
noncomputable def Phi : Fock K (DV N M) 0 →ₗ[K] Fock K N M :=
  (TensorProduct.map (PhiB (K := K) (N := N) (M := M)).toLinearMap
    (PhiF (K := K) (N := N) (M := M)).toLinearMap :
      FockT K (DV N M) 0 →ₗ[K] FockT K N M)

theorem Phi_tmul (p : MvPolynomial (BVar (DV N M) 0) K)
    (w : ExteriorAlgebra K (FVar (DV N M) 0 → K)) :
    Phi (p ⊗ᶠ w) = (PhiB p) ⊗ᶠ (PhiF w) := rfl

theorem Phi_ext {A : Type*} [AddCommGroup A] [Module K A]
    {f g : Fock K (DV N M) 0 →ₗ[K] A} (h : ∀ p w, f (p ⊗ᶠ w) = g (p ⊗ᶠ w)) : f = g :=
  TensorProduct.ext' (R := K) (g := (f : FockT K (DV N M) 0 →ₗ[K] A)) (h := g) h

theorem Phi_vac : Phi (vac : Fock K (DV N M) 0) = (vac : Fock K N M) := by
  unfold vac
  rw [Phi_tmul, map_one, map_one]

theorem PhiB_X_embB (b : BVar N M) : PhiB (K := K) (MvPolynomial.X (embB b)) = MvPolynomial.X b := by
  unfold PhiB
  rw [MvPolynomial.aeval_X]
  split_ifs with h
  · rfl
  · exact absurd (inB_vV b.1) h

theorem PhiB_X_out (w : BVar (DV N M) 0) (h : ¬ InB (N := N) (M := M) w.1) :
    PhiB (K := K) (N := N) (M := M) (MvPolynomial.X w) = 0 := by
  unfold PhiB
  rw [MvPolynomial.aeval_X]
  split_ifs
  rfl

theorem funLeft_single_embF (f : FVar N M) :
    LinearMap.funLeft K K (embF (N := N) (M := M)) (Pi.single (embF f) 1) = Pi.single f 1 := by
  funext g
  rw [LinearMap.funLeft_apply, Pi.single_apply, Pi.single_apply]
  simp only [embF_injective.eq_iff]

theorem funLeft_single_out (w : FVar (DV N M) 0) (h : ¬ InB (N := N) (M := M) w.1) :
    LinearMap.funLeft K K (embF (N := N) (M := M)) (Pi.single w 1) = 0 := by
  funext g
  rw [LinearMap.funLeft_apply, Pi.single_apply, ite_neg']
  · rfl
  · intro e
    exact h (e ▸ inB_vV g.1)

/-! ### Compatibility with the creation operators -/

/-- `Phi` commutes with the creation operators of the block. -/
theorem Phi_y (v : Var N M) (u : Fock K (DV N M) 0) : Phi (y (vV v) u) = y v (Phi u) := by
  have key : (Phi (K := K) (N := N) (M := M)) ∘ₗ (y (vV v) : Op K (DV N M) 0)
      = (y v : Op K N M) ∘ₗ Phi := by
    apply Phi_ext
    intro p w
    cases h : pv v
    · have h' : pv (vV v) = false := by rw [pv_vV, h]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, y_of_even h', y_of_even h, yB_tmul,
        Phi_tmul, Phi_tmul, yB_tmul, map_mul]
      congr 2
      exact PhiB_X_embB (⟨v, h⟩ : BVar N M)
    · have h' : pv (vV v) = true := by rw [pv_vV, h]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, y_of_odd h', y_of_odd h, yF_tmul,
        Phi_tmul, Phi_tmul, yF_tmul, map_mul]
      congr 2
      unfold PhiF
      rw [ExteriorAlgebra.map_apply_ι]
      congr 1
      exact funLeft_single_embF (⟨v, h⟩ : FVar N M)
  exact congrArg (fun T : Fock K (DV N M) 0 →ₗ[K] Fock K N M => T u) key

/-- `Phi` kills the creation operators of the variables outside the block. -/
theorem Phi_y_out (w : Var (DV N M) 0) (hw : ¬ InB (N := N) (M := M) w)
    (u : Fock K (DV N M) 0) : Phi (K := K) (N := N) (M := M) (y w u) = 0 := by
  have key : (Phi (K := K) (N := N) (M := M)) ∘ₗ (y w : Op K (DV N M) 0) = 0 := by
    apply Phi_ext
    intro p x
    cases h : pv w
    · rw [LinearMap.comp_apply, y_of_even h, yB_tmul, Phi_tmul, map_mul,
        PhiB_X_out (⟨w, h⟩ : BVar (DV N M) 0) hw, zero_mul, Fock.zero_tmul, LinearMap.zero_apply]
    · rw [LinearMap.comp_apply, y_of_odd h, yF_tmul, Phi_tmul, map_mul]
      unfold PhiF
      rw [ExteriorAlgebra.map_apply_ι, funLeft_single_out (⟨w, h⟩ : FVar (DV N M) 0) hw, map_zero,
        zero_mul, Fock.tmul_zero, LinearMap.zero_apply]
  exact congrArg (fun T : Fock K (DV N M) 0 →ₗ[K] Fock K N M => T u) key

/-! ### Compatibility with the annihilation operators of the block -/

theorem PhiB_pderiv_X (b : BVar N M) (k : BVar (DV N M) 0) :
    PhiB (K := K) (MvPolynomial.pderiv (embB b) (MvPolynomial.X k))
      = MvPolynomial.pderiv b (PhiB (K := K) (N := N) (M := M) (MvPolynomial.X k)) := by
  by_cases hk : k = embB b
  · subst hk
    rw [MvPolynomial.pderiv_X_self, PhiB_X_embB, MvPolynomial.pderiv_X_self, map_one]
  · rw [MvPolynomial.pderiv_X_of_ne hk, map_zero]
    by_cases hin : InB (N := N) (M := M) k.1
    · have e : PhiB (K := K) (N := N) (M := M) (MvPolynomial.X k)
          = MvPolynomial.X (⟨blk k.1 hin, by rw [← pv_vV, vV_blk]; exact k.2⟩ : BVar N M) := by
        unfold PhiB
        rw [MvPolynomial.aeval_X]
        split_ifs
        rfl
      rw [e, MvPolynomial.pderiv_X_of_ne]
      intro e'
      apply hk
      apply Subtype.ext
      have e'' := congrArg (fun c : BVar N M => vV c.1) e'
      simp only [vV_blk] at e''
      exact e''
    · rw [PhiB_X_out k hin, map_zero]

theorem PhiB_pderiv (b : BVar N M) (p : MvPolynomial (BVar (DV N M) 0) K) :
    PhiB (K := K) (MvPolynomial.pderiv (embB b) p)
      = MvPolynomial.pderiv b (PhiB (K := K) (N := N) (M := M) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : PhiB (K := K) (N := N) (M := M) (MvPolynomial.C a) = MvPolynomial.C a :=
      (PhiB (K := K) (N := N) (M := M)).commutes a
    rw [MvPolynomial.pderiv_C, map_zero, e, MvPolynomial.pderiv_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [Derivation.leibniz, map_add, map_mul, Derivation.leibniz]
    simp only [smul_eq_mul, map_mul, hp, PhiB_pderiv_X]

theorem contractLeft_map {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂]
    [Module K M₂] (L : M₁ →ₗ[K] M₂) (d' : Module.Dual K M₂) (x : ExteriorAlgebra K M₁) :
    CliffordAlgebra.contractLeft d' (ExteriorAlgebra.map L x)
      = ExteriorAlgebra.map L (CliffordAlgebra.contractLeft (d'.comp L) x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | ι_mul x m hx =>
    rw [map_mul, CliffordAlgebra.contractLeft_ι_mul]
    have e : ExteriorAlgebra.map L (CliffordAlgebra.ι (0 : QuadraticForm K M₁) m)
        = CliffordAlgebra.ι (0 : QuadraticForm K M₂) (L m) := ExteriorAlgebra.map_apply_ι L m
    rw [e, CliffordAlgebra.contractLeft_ι_mul, hx, map_sub, map_smul, map_mul, e]
    rfl

/-- `Phi` commutes with the annihilation operators of the block. -/
theorem Phi_d (v : Var N M) (u : Fock K (DV N M) 0) : Phi (d (vV v) u) = d v (Phi u) := by
  have key : (Phi (K := K) (N := N) (M := M)) ∘ₗ (d (vV v) : Op K (DV N M) 0)
      = (d v : Op K N M) ∘ₗ Phi := by
    apply Phi_ext
    intro p w
    cases h : pv v
    · have h' : pv (vV v) = false := by rw [pv_vV, h]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, d_of_even h', d_of_even h, dB_tmul,
        Phi_tmul, Phi_tmul, dB_tmul]
      congr 1
      exact PhiB_pderiv (⟨v, h⟩ : BVar N M) p
    · have h' : pv (vV v) = true := by rw [pv_vV, h]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, d_of_odd h', d_of_odd h, dF_tmul,
        Phi_tmul, Phi_tmul, dF_tmul]
      congr 1
      unfold PhiF
      rw [contractLeft_map]
      rfl
  exact congrArg (fun T : Fock K (DV N M) 0 →ₗ[K] Fock K N M => T u) key

end OddSingularVector
