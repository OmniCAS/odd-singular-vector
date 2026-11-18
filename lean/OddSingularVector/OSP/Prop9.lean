/-
Proposition 9 of the paper, first part: for `osp(2M|2N)` and `osp(2M+1|2N)`, an odd root
`β = δ_s - ε_t` and a `β`-atypical weight `λ`, the vector `S_{-β} v` is annihilated by `n⁺` and has
weight `λ - β`.

The generators `T a b` span a copy of `gl(N|M)`: there is a homomorphism
`glToOsp : U(gl(N|M)) → U(osp)`, `E_{a,b} ↦ T a b`, and it sends the element `S` of formula (7) to
`SO`. A module over `U(osp)` becomes a module over `U(gl(N|M))`, and the first half of Theorem 1
(`Singular.lean`, proved for every module) gives that `SO v` is annihilated by the `T a b`, `a < b`,
and has the right weight.

The other positive root vectors, `P c d` and `Rp c`, span a subspace `u` with `[u, gl] ⊆ u`
(`gen_P_T`, `gen_Rp_T`). So if they annihilate `v` they annihilate `x v` for every `x` in the image
of `U(gl(N|M))` (`pos_kill`), in particular `SO v`.
-/
import OddSingularVector.OSP.Basic
import OddSingularVector.Span
import OddSingularVector.Singular

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The subalgebra `gl(N|M)` -/

theorem genT_lift_rel (odd : Bool) :
    ∀ ⦃x y : FreeAlgebra K (Idx N M × Idx N M)⦄, Rel K N M x y →
      FreeAlgebra.lift K (fun ij : Idx N M × Idx N M => gen K odd (.T ij.1 ij.2)) x
        = FreeAlgebra.lift K (fun ij : Idx N M × Idx N M => gen K odd (.T ij.1 ij.2)) y := by
  intro x y hxy
  cases hxy with
  | bracket i j k l =>
    simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift K (fun ij : Idx N M × Idx N M => gen K odd (.T ij.1 ij.2))),
      map_zero]
    exact gen_T_T odd i j k l

/-- The homomorphism `U(gl(N|M)) → U(osp)`, `E_{a,b} ↦ T a b`. -/
noncomputable def glToOsp (odd : Bool) : U K N M →ₐ[K] UO K odd N M :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (fun ij : Idx N M × Idx N M => gen K odd (.T ij.1 ij.2)),
      genT_lift_rel odd⟩

theorem glToOsp_E (odd : Bool) (i j : Idx N M) : glToOsp odd (E K i j) = gen K odd (.T i j) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K
    (FreeAlgebra.lift K (fun ij : Idx N M × Idx N M => gen K odd (.T ij.1 ij.2)))
    (genT_lift_rel odd) (FreeAlgebra.ι K (i, j))).trans (FreeAlgebra.lift_ι_apply _ _)

theorem glToOsp_chainProd (odd : Bool) :
    ∀ l : List (Idx N M), glToOsp odd (chainProd K l) = chainProdO K odd l
  | [] => by simp [chainProd, chainProdO]
  | [_] => by simp [chainProd, chainProdO]
  | a :: b :: l => by
    rw [chainProd, chainProdO, map_mul, glToOsp_E, glToOsp_chainProd odd (b :: l)]

/-- The formula of Proposition 9 is the image of formula (7). -/
theorem glToOsp_S (odd : Bool) (lam : Idx N M → K) (p q : Idx N M) :
    glToOsp odd (S lam p q) = SO odd lam p q := by
  unfold S SO EJ EJO
  rw [map_sum]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [map_smul, glToOsp_chainProd]

/-! ### Modules over `U(osp)` as modules over `U(gl(N|M))` -/

section Module

variable {V : Type v} [AddCommGroup V] [Module K V]

/-- Scalars commute with the action of an algebra. -/
theorem smul_alg_comm {A : Type*} [Ring A] [Algebra K A] [Module A V] [IsScalarTower K A V]
    (a : K) (x : A) (w : V) : x • a • w = a • x • w := by
  rw [← algebraMap_smul A a w, ← mul_smul, ← Algebra.commutes, mul_smul, algebraMap_smul]

/-- A module over `U(osp)`, regarded as a module over `U(gl(N|M))` through `glToOsp`. -/
def ResO (_odd : Bool) (V : Type v) : Type v := V

instance (odd : Bool) : AddCommGroup (ResO odd V) := inferInstanceAs (AddCommGroup V)

instance (odd : Bool) : Module K (ResO odd V) := inferInstanceAs (Module K V)

noncomputable instance (odd : Bool) [Module (UO K odd N M) V] :
    Module (U K N M) (ResO odd V) :=
  Module.compHom V (glToOsp (K := K) (N := N) (M := M) odd).toRingHom

variable (K) in
/-- The identification of a module with its restriction. -/
def toRes (odd : Bool) : V ≃ₗ[K] ResO odd V := LinearEquiv.refl K V

variable (odd : Bool) [Module (UO K odd N M) V]

theorem smul_toRes (x : U K N M) (v : V) :
    x • toRes K odd v = toRes K odd (glToOsp odd x • v) := rfl

theorem E_smul_toRes (i j : Idx N M) (v : V) :
    E K i j • toRes K odd v = toRes K odd (gen K odd (.T i j) • v) := by
  rw [smul_toRes, glToOsp_E]

variable [IsScalarTower K (UO K odd N M) V]

instance : IsScalarTower K (U K N M) (ResO odd V) := by
  refine ⟨fun c x v => ?_⟩
  obtain ⟨v, rfl⟩ := (toRes K odd).surjective v
  rw [smul_toRes, smul_toRes, map_smul (glToOsp odd) c x, smul_assoc, (toRes K odd).map_smul]

omit [IsScalarTower K (UO K odd N M) V] in
theorem isPrimitive_toRes {v : V} (hv : IsPrimitiveO K odd N M v) :
    IsPrimitive K N M (toRes K odd v) := by
  intro i j hij
  rw [E_smul_toRes, hv (.T i j) hij, map_zero]

theorem hasWeight_toRes {lam : Idx N M → K} {v : V} (hw : HasWeightO K odd lam v) :
    HasWeight K lam (toRes K odd v) := by
  rw [hasWeight_iff]
  intro i
  rw [E_smul_toRes, hw i, algebraMap_smul, map_smul]

/-! ### The positive root vectors outside `gl(N|M)` -/

/-- If the `P c d` and the `Rp c` annihilate `w`, they annihilate `x w` for every `x` in the image of
`U(gl(N|M))`. -/
theorem pos_kill (x : U K N M) :
    ∀ w : V, (∀ c d : Idx N M, gen K odd (.P c d) • w = 0) →
      (∀ c : Idx N M, gen K odd (.Rp c) • w = 0) →
      (∀ c d : Idx N M, gen K odd (.P c d) • glToOsp odd x • w = 0) ∧
        (∀ c : Idx N M, gen K odd (.Rp c) • glToOsp odd x • w = 0) := by
  induction x using U_induction with
  | h0 k =>
    intro w hP hR
    rw [AlgHom.commutes, algebraMap_smul]
    exact ⟨fun c d => by rw [smul_alg_comm, hP, smul_zero],
      fun c => by rw [smul_alg_comm, hR, smul_zero]⟩
  | h1 a b =>
    intro w hP hR
    rw [glToOsp_E]
    constructor
    · intro c d
      have h := sub_eq_iff_eq_add.mp (gen_P_T (K := K) odd a b c d)
      rw [← mul_smul, h]
      simp only [add_smul, ite_smul, smul_assoc, mul_smul, zero_smul, hP, smul_zero, ite_self,
        add_zero]
    · intro c
      have h := sub_eq_iff_eq_add.mp (gen_Rp_T (K := K) odd a b c)
      rw [← mul_smul, h]
      simp only [add_smul, ite_smul, smul_assoc, mul_smul, zero_smul, hR, smul_zero, ite_self,
        add_zero]
  | hmul x y hx hy =>
    intro w hP hR
    obtain ⟨hP', hR'⟩ := hy w hP hR
    rw [map_mul, mul_smul]
    exact hx _ hP' hR'
  | hadd x y hx hy =>
    intro w hP hR
    obtain ⟨h1, h2⟩ := hx w hP hR
    obtain ⟨h3, h4⟩ := hy w hP hR
    rw [map_add, add_smul]
    exact ⟨fun c d => by rw [smul_add, h1, h3, add_zero],
      fun c => by rw [smul_add, h2, h4, add_zero]⟩

/-! ### Proposition 9 -/

variable {lam : Idx N M → K} {p q : Idx N M}

/-- **Proposition 9, the vector is annihilated by `n⁺`**, for a vector `v` of weight `λ` annihilated
by `n⁺` in any module over `U(osp)`. -/
theorem isPrimitiveO_SO_smul (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) (hat : Atypical lam p q)
    {v : V} (hv : IsPrimitiveO K odd N M v) (hw : HasWeightO K odd lam v) :
    IsPrimitiveO K odd N M (SO odd lam p q • v) := by
  have h1 : IsPrimitive K N M (S lam p q • toRes K odd v) :=
    isPrimitive_S_smul hp hq hat (isPrimitive_toRes odd hv) (hasWeight_toRes odd hw)
  have h2 := pos_kill odd (S lam p q) v (fun c d => hv (.P c d) trivial)
    (fun c => hv (.Rp c) trivial)
  rw [glToOsp_S] at h2
  intro g hg
  cases g with
  | T a b =>
    have h := h1 a b hg
    rw [smul_toRes, glToOsp_S, E_smul_toRes] at h
    exact (toRes K odd).injective (h.trans (map_zero _).symm)
  | P c d => exact h2.1 c d
  | Q c d => exact False.elim hg
  | Rp c => exact h2.2 c
  | Rm c => exact False.elim hg

/-- **Proposition 9, the weight.** -/
theorem hasWeightO_SO_smul (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) {v : V}
    (hw : HasWeightO K odd lam v) : HasWeightO K odd (shift lam p q) (SO odd lam p q • v) := by
  have h1 : HasWeight K (shift lam p q) (S lam p q • toRes K odd v) :=
    hasWeight_S_smul hp hq (hasWeight_toRes odd hw)
  rw [hasWeight_iff] at h1
  intro a
  have h := h1 a
  rw [smul_toRes, glToOsp_S, E_smul_toRes, ← map_smul] at h
  rw [algebraMap_smul]
  exact (toRes K odd).injective h

end Module

/-! ### The highest weight vector of the Verma module -/

theorem isPrimitiveO_hwvO (odd : Bool) (lam : Idx N M → K) :
    IsPrimitiveO K odd N M (hwvO odd lam) := by
  intro g hg
  unfold hwvO
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one]
  exact Submodule.subset_span (Or.inl ⟨g, hg, rfl⟩)

theorem hasWeightO_hwvO (odd : Bool) (lam : Idx N M → K) :
    HasWeightO K odd lam (hwvO odd lam) := by
  intro a
  unfold hwvO
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one, smul_eq_mul,
    mul_one]
  exact Submodule.subset_span (Or.inr ⟨a, rfl⟩)

end OddSingularVector
