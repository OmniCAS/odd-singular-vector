/-
The super Fock space used to build a model of the Verma module of `gl(m|n)`.

Variables are pairs `v = (r, c)` of positions; `v` is odd when `r` and `c` have different parities.
The parity of the positions is a parameter (the class `Parity`): for `gl(m|n)` with its standard
Borel subalgebra the positions `≥ m` are odd (`stdParity`), and other parity sequences are used for
the Lie superalgebras that are embedded in a general linear one (see `OSP/`).
The space is `K[even variables] ⊗ Λ(odd variables)`. For every variable there is a creation operator
`y v` (multiplication by the variable) and an annihilation operator `d v` (the left derivative).
They satisfy the canonical (anti)commutation relations

  `d v * y v' = ε • (y v' * d v) + δ_{v,v'}`,  `y v * y v' = ε • (y v' * y v)`,
  `d v * d v' = ε • (d v' * d v)`,

with `ε = -1` if `v` and `v'` are both odd and `ε = 1` otherwise; the vacuum `vac` is annihilated
by every `d v`, is not zero, and generates the space under the creation operators (`fock_span`).
Nothing else about the space is used afterwards.
-/
import OddSingularVector.Defs.GL
import OddSingularVector.Util
import Mathlib.Tactic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

namespace OddSingularVector

open TensorProduct

universe u

/-! ### Parities and signs -/

/-- A parity sequence on the positions `0, …, m + n - 1`: `par i = true` when the position `i` is
odd. -/
class Parity (m n : ℕ) where
  /-- the parity of a position -/
  par : Idx m n → Bool

/-- The parity sequence of `gl(m|n)` with its standard Borel subalgebra: the positions `≥ m` are
odd. It is not a global instance; the files about `gl(m|n)` make it a local one. -/
@[reducible] def stdParity (m n : ℕ) : Parity m n := ⟨fun i => decide (m ≤ (i : ℕ))⟩

variable {K : Type u} [Field K] {m n : ℕ} [Parity m n]

/-- The parity of a position. -/
def pr (i : Idx m n) : Bool := Parity.par i

/-- A variable: a pair of positions. -/
abbrev Var (m n : ℕ) : Type := Idx m n × Idx m n

/-- The parity of the variable `(r, c)`, which is also the parity of `E_{r,c}`. -/
def pv (v : Var m n) : Bool := xor (pr v.1) (pr v.2)

variable (K) in
/-- The sign `(-1)^{pq}`. -/
def sg (p q : Bool) : K := if p && q then -1 else 1

@[simp] theorem sg_false_left (q : Bool) : sg K false q = 1 := by simp [sg]

@[simp] theorem sg_false_right (p : Bool) : sg K p false = 1 := by simp [sg]

theorem sg_comm (p q : Bool) : sg K p q = sg K q p := by
  cases p <;> cases q <;> simp [sg]

@[simp] theorem sg_mul_self (p q : Bool) : sg K p q * sg K p q = 1 := by
  cases p <;> cases q <;> simp [sg]

theorem sg_xor_left (p p' q : Bool) : sg K (xor p p') q = sg K p q * sg K p' q := by
  cases p <;> cases p' <;> cases q <;> simp [sg]

theorem sg_xor_right (p q q' : Bool) : sg K p (xor q q') = sg K p q * sg K p q' := by
  cases p <;> cases q <;> cases q' <;> simp [sg]

omit [Parity m n] in
theorem stdParity_par (i : Idx m n) :
    @Parity.par m n (stdParity m n) i = decide (m ≤ (i : ℕ)) := rfl

omit [Parity m n] in
/-- The sign of `Defs/GL.lean` in terms of parities, for the standard parity sequence. -/
theorem sgn_eq_sg (i j k l : Idx m n) :
    sgn K i j k l
      = sg K (@pv m n (stdParity m n) (i, j)) (@pv m n (stdParity m n) (k, l)) := by
  unfold sgn sg pv pr
  simp only [stdParity_par]
  by_cases a : (i : ℕ) < m <;> by_cases b : (j : ℕ) < m <;> by_cases c : (k : ℕ) < m <;>
    by_cases e : (l : ℕ) < m <;> simp [a, b, c, e, Nat.not_le.mpr, Nat.not_lt.mp]

/-! ### The space and its operators -/

variable (m n) in
/-- The even variables. -/
abbrev BVar : Type := {v : Var m n // pv v = false}

variable (m n) in
/-- The odd variables. -/
abbrev FVar : Type := {v : Var m n // pv v = true}

variable (K m n) in
/-- The underlying tensor product. -/
abbrev FockT : Type u :=
  MvPolynomial (BVar m n) K ⊗[K] ExteriorAlgebra K (FVar m n → K)

variable (K m n) in
/-- The super Fock space: polynomials in the even variables tensor the exterior algebra on the odd
variables. It is a definition and not an abbreviation, with one `AddCommGroup` and one `Module`
instance, so that the ring of its endomorphisms carries a single set of instances. -/
def Fock : Type u := FockT K m n

noncomputable instance : AddCommGroup (Fock K m n) := inferInstanceAs (AddCommGroup (FockT K m n))

noncomputable instance : Module K (Fock K m n) := inferInstanceAs (Module K (FockT K m n))

/-- A pure tensor of the Fock space. -/
noncomputable def Fock.tmul (p : MvPolynomial (BVar m n) K) (w : ExteriorAlgebra K (FVar m n → K)) : Fock K m n :=
  p ⊗ₜ[K] w

local notation:100 p " ⊗ᶠ " w:101 => Fock.tmul p w

theorem Fock.ext' {f g : Module.End K (Fock K m n)} (h : ∀ p w, f (p ⊗ᶠ w) = g (p ⊗ᶠ w)) : f = g :=
  TensorProduct.ext' (R := K) (g := (f : FockT K m n →ₗ[K] FockT K m n)) (h := g) h

theorem Fock.induction_on {P : Fock K m n → Prop} (u : Fock K m n) (h1 : ∀ p w, P (p ⊗ᶠ w))
    (h2 : ∀ a b, P a → P b → P (a + b)) : P u :=
  TensorProduct.inductionOn (R := K) (motive := fun x : FockT K m n => P x) u h1 h2

theorem Fock.tmul_add (p : MvPolynomial (BVar m n) K) (w w' : ExteriorAlgebra K (FVar m n → K)) :
    p ⊗ᶠ (w + w') = p ⊗ᶠ w + p ⊗ᶠ w' := TensorProduct.tmul_add p w w'

theorem Fock.add_tmul (p p' : MvPolynomial (BVar m n) K) (w : ExteriorAlgebra K (FVar m n → K)) :
    (p + p') ⊗ᶠ w = p ⊗ᶠ w + p' ⊗ᶠ w := TensorProduct.add_tmul p p' w

theorem Fock.tmul_smul (a : K) (p : MvPolynomial (BVar m n) K)
    (w : ExteriorAlgebra K (FVar m n → K)) : p ⊗ᶠ (a • w) = a • (p ⊗ᶠ w) :=
  TensorProduct.tmul_smul a p w

theorem Fock.smul_tmul (a : K) (p : MvPolynomial (BVar m n) K)
    (w : ExteriorAlgebra K (FVar m n → K)) : (a • p) ⊗ᶠ w = a • (p ⊗ᶠ w) :=
  (TensorProduct.smul_tmul' a p w).symm

theorem Fock.tmul_zero (p : MvPolynomial (BVar m n) K) :
    p ⊗ᶠ (0 : ExteriorAlgebra K (FVar m n → K)) = 0 := TensorProduct.tmul_zero _ p

theorem Fock.zero_tmul (w : ExteriorAlgebra K (FVar m n → K)) :
    (0 : MvPolynomial (BVar m n) K) ⊗ᶠ w = 0 := TensorProduct.zero_tmul _ w

theorem Fock.tmul_neg (p : MvPolynomial (BVar m n) K) (w : ExteriorAlgebra K (FVar m n → K)) :
    p ⊗ᶠ (-w) = -(p ⊗ᶠ w) := TensorProduct.tmul_neg p w

theorem Fock.tmul_sub (p : MvPolynomial (BVar m n) K) (w w' : ExteriorAlgebra K (FVar m n → K)) :
    p ⊗ᶠ (w - w') = p ⊗ᶠ w - p ⊗ᶠ w' := TensorProduct.tmul_sub p w w'

theorem Fock.tmul_sum {ι : Type*} (s : Finset ι) (p : MvPolynomial (BVar m n) K)
    (f : ι → ExteriorAlgebra K (FVar m n → K)) :
    p ⊗ᶠ (∑ i ∈ s, f i) = ∑ i ∈ s, p ⊗ᶠ f i := TensorProduct.tmul_sum p s f

/-- Multiplication by an even variable. -/
noncomputable def yB (b : BVar m n) : Module.End K (Fock K m n) :=
  (TensorProduct.map (LinearMap.mulLeft K (MvPolynomial.X b)) LinearMap.id :
    FockT K m n →ₗ[K] FockT K m n)

/-- Derivative with respect to an even variable. -/
noncomputable def dB (b : BVar m n) : Module.End K (Fock K m n) :=
  (TensorProduct.map (MvPolynomial.pderiv b).toLinearMap LinearMap.id :
    FockT K m n →ₗ[K] FockT K m n)

/-- Left multiplication by an odd variable. -/
noncomputable def yF (f : FVar m n) : Module.End K (Fock K m n) :=
  (TensorProduct.map LinearMap.id
    (LinearMap.mulLeft K (ExteriorAlgebra.ι K (Pi.single f (1 : K)))) :
    FockT K m n →ₗ[K] FockT K m n)

/-- Left derivative (contraction) with respect to an odd variable. -/
noncomputable def dF (f : FVar m n) : Module.End K (Fock K m n) :=
  (TensorProduct.map LinearMap.id (CliffordAlgebra.contractLeft (LinearMap.proj f)) :
    FockT K m n →ₗ[K] FockT K m n)

/-- The vacuum. -/
noncomputable def vac : Fock K m n :=
  (1 : MvPolynomial (BVar m n) K) ⊗ᶠ (1 : ExteriorAlgebra K (FVar m n → K))

theorem yB_tmul (b : BVar m n) (p : MvPolynomial (BVar m n) K)
    (w : ExteriorAlgebra K (FVar m n → K)) :
    yB b (p ⊗ᶠ w) = (MvPolynomial.X b * p) ⊗ᶠ w := rfl

theorem dB_tmul (b : BVar m n) (p : MvPolynomial (BVar m n) K)
    (w : ExteriorAlgebra K (FVar m n → K)) :
    dB b (p ⊗ᶠ w) = (MvPolynomial.pderiv b p) ⊗ᶠ w := rfl

theorem yF_tmul (f : FVar m n) (p : MvPolynomial (BVar m n) K)
    (w : ExteriorAlgebra K (FVar m n → K)) :
    yF f (p ⊗ᶠ w) = p ⊗ᶠ (ExteriorAlgebra.ι K (Pi.single f (1 : K)) * w) := rfl

theorem dF_tmul (f : FVar m n) (p : MvPolynomial (BVar m n) K)
    (w : ExteriorAlgebra K (FVar m n → K)) :
    dF f (p ⊗ᶠ w) = p ⊗ᶠ (CliffordAlgebra.contractLeft (LinearMap.proj f) w) := rfl

/-! ### Relations among the even and the odd operators -/

theorem yB_mul_yB (b b' : BVar m n) : (yB b * yB b' : Module.End K (Fock K m n)) = yB b' * yB b := by
  apply Fock.ext'
  intro p w
  simp only [Module.End.mul_apply, yB_tmul]
  rw [mul_left_comm]

theorem pderiv_comm' (b b' : BVar m n) (p : MvPolynomial (BVar m n) K) :
    MvPolynomial.pderiv b (MvPolynomial.pderiv b' p) = MvPolynomial.pderiv b' (MvPolynomial.pderiv b p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, map_add, smul_eq_mul, hp]
    by_cases h1 : k = b <;> by_cases h2 : k = b'
    · subst h1; subst h2; ring
    · subst h1
      simp [MvPolynomial.pderiv_X_of_ne h2]
      ring
    · subst h2
      simp [MvPolynomial.pderiv_X_of_ne h1]
      ring
    · simp [MvPolynomial.pderiv_X_of_ne h1, MvPolynomial.pderiv_X_of_ne h2]

theorem dB_mul_dB (b b' : BVar m n) : (dB b * dB b' : Module.End K (Fock K m n)) = dB b' * dB b := by
  apply Fock.ext'
  intro p w
  simp only [Module.End.mul_apply, dB_tmul]
  rw [pderiv_comm']

theorem dB_mul_yB (b b' : BVar m n) :
    (dB b * yB b' : Module.End K (Fock K m n)) = yB b' * dB b + (if b = b' then 1 else 0) := by
  apply Fock.ext'
  intro p w
  simp only [Module.End.mul_apply, yB_tmul, dB_tmul, LinearMap.add_apply]
  rw [Derivation.leibniz]
  by_cases h : b = b'
  · subst h
    simp only [MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one, ite_true, Module.End.one_apply]
    rw [Fock.add_tmul, add_comm]
  · have h' : b' ≠ b := fun e => h e.symm
    simp only [MvPolynomial.pderiv_X_of_ne h', smul_eq_mul, mul_zero, add_zero, ite_neg' h,
      LinearMap.zero_apply]

theorem yF_mul_yF (f f' : FVar m n) :
    (yF f * yF f' : Module.End K (Fock K m n)) = -(yF f' * yF f : Module.End K (Fock K m n)) := by
  apply Fock.ext'
  intro p w
  simp only [Module.End.mul_apply, yF_tmul, LinearMap.neg_apply]
  rw [← mul_assoc, ← mul_assoc, ← Fock.tmul_neg, ← neg_mul]
  congr 2
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

theorem dF_mul_dF (f f' : FVar m n) :
    (dF f * dF f' : Module.End K (Fock K m n)) = -(dF f' * dF f : Module.End K (Fock K m n)) := by
  apply Fock.ext'
  intro p w
  simp only [Module.End.mul_apply, dF_tmul, LinearMap.neg_apply]
  rw [CliffordAlgebra.contractLeft_comm, Fock.tmul_neg]

theorem dF_mul_yF (f f' : FVar m n) :
    (dF f * yF f' : Module.End K (Fock K m n))
      = (if f = f' then 1 else 0) - (yF f' * dF f : Module.End K (Fock K m n)) := by
  apply Fock.ext'
  intro p w
  simp only [Module.End.mul_apply, yF_tmul, dF_tmul, LinearMap.sub_apply]
  rw [CliffordAlgebra.contractLeft_ι_mul, Fock.tmul_sub]
  congr 1
  by_cases h : f = f'
  · subst h
    simp only [LinearMap.proj_apply, Pi.single_eq_same, one_smul, ite_true, Module.End.one_apply]
  · have h' : f' ≠ f := fun e => h e.symm
    simp only [LinearMap.proj_apply, Pi.single_eq_of_ne h, zero_smul, ite_neg' h,
      LinearMap.zero_apply, Fock.tmul_zero]

theorem yB_mul_yF (b : BVar m n) (f : FVar m n) :
    (yB b * yF f : Module.End K (Fock K m n)) = yF f * yB b := by
  apply Fock.ext'; intro p w; rfl

theorem yB_mul_dF (b : BVar m n) (f : FVar m n) :
    (yB b * dF f : Module.End K (Fock K m n)) = dF f * yB b := by
  apply Fock.ext'; intro p w; rfl

theorem dB_mul_yF (b : BVar m n) (f : FVar m n) :
    (dB b * yF f : Module.End K (Fock K m n)) = yF f * dB b := by
  apply Fock.ext'; intro p w; rfl

theorem dB_mul_dF (b : BVar m n) (f : FVar m n) :
    (dB b * dF f : Module.End K (Fock K m n)) = dF f * dB b := by
  apply Fock.ext'; intro p w; rfl

theorem dB_vac (b : BVar m n) : dB b (vac : Fock K m n) = 0 := by
  rw [vac, dB_tmul, MvPolynomial.pderiv_one, Fock.zero_tmul]

theorem dF_vac (f : FVar m n) : dF f (vac : Fock K m n) = 0 := by
  rw [vac, dF_tmul, CliffordAlgebra.contractLeft_one, Fock.tmul_zero]

theorem vac_ne_zero : (vac : Fock K m n) ≠ 0 := by
  intro h
  let φ : FockT K m n →ₗ[K] K :=
    (TensorProduct.lid K K).toLinearMap ∘ₗ
      TensorProduct.map (MvPolynomial.aeval (fun _ : BVar m n => (0 : K))).toLinearMap
        (ExteriorAlgebra.algebraMapInv (R := K) (M := FVar m n → K)).toLinearMap
  have h1 : φ ((1 : MvPolynomial (BVar m n) K) ⊗ₜ[K] (1 : ExteriorAlgebra K (FVar m n → K))) = 1 := by
    simp [φ]
  have h2 : ((1 : MvPolynomial (BVar m n) K) ⊗ₜ[K] (1 : ExteriorAlgebra K (FVar m n → K))) = 0 := h
  rw [h2, map_zero] at h1
  exact zero_ne_one h1

/-! ### Operators indexed by all variables -/

/-- The creation operator of the variable `v`. -/
noncomputable def y (v : Var m n) : Module.End K (Fock K m n) :=
  if h : pv v = true then yF ⟨v, h⟩ else yB ⟨v, by simpa using h⟩

/-- The annihilation operator of the variable `v`. -/
noncomputable def d (v : Var m n) : Module.End K (Fock K m n) :=
  if h : pv v = true then dF ⟨v, h⟩ else dB ⟨v, by simpa using h⟩

theorem y_of_odd {v : Var m n} (h : pv v = true) : (y v : Module.End K (Fock K m n)) = yF ⟨v, h⟩ := by
  simp [y, h]

theorem y_of_even {v : Var m n} (h : pv v = false) :
    (y v : Module.End K (Fock K m n)) = yB ⟨v, h⟩ := by
  simp [y, h]

theorem d_of_odd {v : Var m n} (h : pv v = true) : (d v : Module.End K (Fock K m n)) = dF ⟨v, h⟩ := by
  simp [d, h]

theorem d_of_even {v : Var m n} (h : pv v = false) :
    (d v : Module.End K (Fock K m n)) = dB ⟨v, h⟩ := by
  simp [d, h]

/-- The canonical relations between annihilation and creation operators. -/
theorem d_mul_y (v v' : Var m n) :
    (d v * y v' : Module.End K (Fock K m n))
      = sg K (pv v) (pv v') • (y v' * d v) + (if v = v' then 1 else 0) := by
  cases h : pv v <;> cases h' : pv v'
  · rw [d_of_even h, y_of_even h', dB_mul_yB]
    simp [sg, Subtype.ext_iff]
  · rw [d_of_even h, y_of_odd h', dB_mul_yF]
    have hne : v ≠ v' := fun e => by rw [e, h'] at h; exact Bool.noConfusion h
    simp [sg, hne]
  · rw [d_of_odd h, y_of_even h', ← yB_mul_dF]
    have hne : v ≠ v' := fun e => by rw [e, h'] at h; exact Bool.noConfusion h
    simp [sg, hne]
  · rw [d_of_odd h, y_of_odd h', dF_mul_yF]
    simp only [sg, Bool.and_self, ite_true, Subtype.mk.injEq]
    module

theorem y_mul_y (v v' : Var m n) :
    (y v * y v' : Module.End K (Fock K m n)) = sg K (pv v) (pv v') • (y v' * y v) := by
  cases h : pv v <;> cases h' : pv v'
  · rw [y_of_even h, y_of_even h', yB_mul_yB]
    simp [sg]
  · rw [y_of_even h, y_of_odd h', yB_mul_yF]
    simp [sg]
  · rw [y_of_odd h, y_of_even h', ← yB_mul_yF]
    simp [sg]
  · rw [y_of_odd h, y_of_odd h', yF_mul_yF]
    simp only [sg, Bool.and_self, ite_true]
    module

theorem d_mul_d (v v' : Var m n) :
    (d v * d v' : Module.End K (Fock K m n)) = sg K (pv v) (pv v') • (d v' * d v) := by
  cases h : pv v <;> cases h' : pv v'
  · rw [d_of_even h, d_of_even h', dB_mul_dB]
    simp [sg]
  · rw [d_of_even h, d_of_odd h', dB_mul_dF]
    simp [sg]
  · rw [d_of_odd h, d_of_even h', ← dB_mul_dF]
    simp [sg]
  · rw [d_of_odd h, d_of_odd h', dF_mul_dF]
    simp only [sg, Bool.and_self, ite_true]
    module

theorem d_vac (v : Var m n) : d v (vac : Fock K m n) = 0 := by
  cases h : pv v
  · rw [d_of_even h, dB_vac]
  · rw [d_of_odd h, dF_vac]

/-- The Fock space is generated by the vacuum under the creation operators. -/
theorem fock_span (Z : Submodule K (Fock K m n)) (hvac : (vac : Fock K m n) ∈ Z)
    (hy : ∀ (v : Var m n) (u : Fock K m n), u ∈ Z → y v u ∈ Z) : Z = ⊤ := by
  have h1 : ∀ w : ExteriorAlgebra K (FVar m n → K),
      (1 : MvPolynomial (BVar m n) K) ⊗ᶠ w ∈ Z := by
    intro w
    induction w using CliffordAlgebra.left_induction with
    | algebraMap r =>
      have : (1 : MvPolynomial (BVar m n) K) ⊗ᶠ (algebraMap K (ExteriorAlgebra K (FVar m n → K)) r)
          = r • (vac : Fock K m n) := by
        rw [Algebra.algebraMap_eq_smul_one, Fock.tmul_smul]; rfl
      rw [this]
      exact Z.smul_mem r hvac
    | add x x' hx hx' =>
      rw [Fock.tmul_add]
      exact Z.add_mem hx hx'
    | ι_mul x v hx =>
      have hv : v = ∑ f : FVar m n, v f • Pi.single f (1 : K) := by
        ext g
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum, Finset.sum_mul, Fock.tmul_sum]
      refine Z.sum_mem fun f _ => ?_
      rw [map_smul, smul_mul_assoc, Fock.tmul_smul]
      refine Z.smul_mem _ ?_
      have := hy f.1 _ hx
      rwa [y_of_odd f.2, yF_tmul] at this
  have h2 : ∀ (p : MvPolynomial (BVar m n) K) (w : ExteriorAlgebra K (FVar m n → K)),
      p ⊗ᶠ w ∈ Z := by
    intro p w
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : (MvPolynomial.C a : MvPolynomial (BVar m n) K) ⊗ᶠ w
          = a • ((1 : MvPolynomial (BVar m n) K) ⊗ᶠ w) := by
        rw [← Fock.smul_tmul, MvPolynomial.smul_eq_C_mul, mul_one]
      rw [this]
      exact Z.smul_mem a (h1 w)
    | add p q hp hq =>
      rw [Fock.add_tmul]
      exact Z.add_mem hp hq
    | mul_X p b hp =>
      have := hy b.1 _ hp
      rwa [y_of_even b.2, yB_tmul, mul_comm] at this
  have h3 : ∀ u : Fock K m n, u ∈ Z := fun u =>
    Fock.induction_on u h2 fun a b ha hb => Z.add_mem ha hb
  exact eq_top_iff.mpr fun u _ => h3 u

end OddSingularVector
