/-
Families of polynomials whose vector of the model of (II) is annihilated by the positive part of
`g_0 = gl(M) ⊕ sp(2N)`.

This is `OSP/SingFam.lean` for the Borel subalgebra (II).

* `IsSingFamE`: the vector `WofE p = ∑_c f_c · QuE (p c) · vac` has weight `μ` and is annihilated
  by the transposes of the matrices of the even lowering generators of `g_0`.
* `IsSingFamE.hsym`, `IsSingFamE.hwt`: the equations satisfied by the components of top degree.
* `singFamE_of_primitive`: a primitive vector of `M(λ)` of weight `μ` with
  `∑_{a an ε} μ_a = ∑_{a an ε} λ_a - 1` (`ε`-degree `-1`) comes from such a family.
-/
import OddSingularVector.OSPE.Weights

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-- The vector of the family has weight `μ` and is annihilated by the positive part of `g_0`. -/
structure IsSingFamE (lam mu : Idx N M → K) (p : LOE N M → MvPolynomial (LEE N M) K) :
    Prop where
  wt : ∀ a, ThetaE lam (mat K false (.T a a)) (WofE lam p) = mu a • WofE lam p
  sing : ∀ h : LEE N M, ThetaE lam (mat K false h.1)ᵀ (WofE lam p) = 0

theorem IsSingFamE.add {lam mu : Idx N M → K}
    {p p' : LOE N M → MvPolynomial (LEE N M) K} (hp : IsSingFamE lam mu p)
    (hp' : IsSingFamE lam mu p') : IsSingFamE lam mu (fun c => p c + p' c) where
  wt := fun a => by rw [WofE_add, map_add, hp.wt a, hp'.wt a, smul_add]
  sing := fun h => by rw [WofE_add, map_add, hp.sing h, hp'.sing h, add_zero]

theorem IsSingFamE.smul {lam mu : Idx N M → K}
    {p : LOE N M → MvPolynomial (LEE N M) K} (hp : IsSingFamE lam mu p) (s : K) :
    IsSingFamE lam mu (fun c => s • p c) where
  wt := fun a => by rw [WofE_smul, map_smul, hp.wt a, smul_comm]
  sing := fun h => by rw [WofE_smul, map_smul, hp.sing h, smul_zero]

/-- The symbol equations of the positive part of `g_0` for the components of degree `k`. -/
theorem IsSingFamE.hsym [CharZero K] {lam mu : Idx N M → K}
    {p : LOE N M → MvPolynomial (LEE N M) K} (hs : IsSingFamE lam mu p) (k : ℕ)
    (hp : ∀ c, (p c).totalDegree ≤ k) (h : LEE N M) (c : LOE N M) :
    DEE (mat K false h.1)ᵀ (MvPolynomial.homogeneousComponent k (p c))
      + ∑ c', aEE (mat K false h.1)ᵀ c c' • MvPolynomial.homogeneousComponent k (p c') = 0 := by
  have h1 := symE_eq lam (isUp0E_transpose (K := K) h) k p hp 0 (by
    have := hs.sing h
    unfold WofE at this
    rw [this, zero_smul]) c
  rwa [chiEE_transpose, zero_smul, add_zero] at h1

/-- The weight equations for the components of degree `k`. -/
theorem IsSingFamE.hwt [CharZero K] {lam mu : Idx N M → K}
    {p : LOE N M → MvPolynomial (LEE N M) K} (hs : IsSingFamE lam mu p) (k : ℕ)
    (hp : ∀ c, (p c).totalDegree ≤ k) (a : Idx N M) (c : LOE N M) :
    DEE (mat K false (.T a a)) (MvPolynomial.homogeneousComponent k (p c))
      = (mu a - lam a - wtG K c.1 a) • MvPolynomial.homogeneousComponent k (p c) := by
  classical
  have h1 := symE_eq lam (isUp0E_Tdiag (K := K) a) k p hp (mu a) (by
    have := hs.wt a
    unfold WofE at this
    exact this) c
  have e : ∑ c', aEE (mat K false (.T a a)) c c' • MvPolynomial.homogeneousComponent k (p c')
      = wtG K c.1 a • MvPolynomial.homogeneousComponent k (p c) := by
    rw [Finset.sum_eq_single c]
    · rw [aEE_Tdiag, ite_pos' rfl]
    · intro c' _ hne
      rw [aEE_Tdiag, ite_neg' hne, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [chiEE_Tdiag, e] at h1
  rw [sub_smul, sub_smul, ← h1]
  abel

/-! ### From the Verma module to the families -/

/-- **A primitive vector of `ε`-degree `-1` comes from a family.** A vector of `M(λ)` annihilated
by the positive generators of (II), of weight `μ` with `∑_{a an ε} μ_a = ∑_{a an ε} λ_a - 1`, is
`∑_c f_c · QuE (P c) · v` for a family `P` whose vector of the model is annihilated by the
positive part of `g_0`. -/
theorem singFamE_of_primitive [CharZero K] (lam mu : Idx N M → K)
    (hmu : lamDE mu = lamDE lam - 1) {x : VermaE lam}
    (hx : IsPrimitiveE K N M x) (hw : HasWeightO K false mu x) :
    ∃ P : LOE N M → MvPolynomial (LEE N M) K,
      x = ∑ c, (gen K false c.1 * QuE K (P c)) • hwvE lam ∧ IsSingFamE lam mu P := by
  have hC : CdE K N M • x = (lamDE lam - 1) • x := by
    rw [CdE_smul_of_weight hw, hmu]
  obtain ⟨P, hP⟩ := verma_deg_neg_oneE lam hC
  refine ⟨P, hP, ?_, ?_⟩
  · intro a
    have h1 := congrArg (vermaEToModel lam) (hw a)
    rw [map_smul, map_smul, hP, vermaEToModel_familyE, gen_smul_toModelE, algebraMap_smul,
      ← map_smul] at h1
    exact (toModelE lam).injective h1
  · intro h
    obtain ⟨hε, hpos⟩ := transpose_matE (K := K) h.2
    have h1 := congrArg (vermaEToModel lam) (hx (dagG h.1) hpos)
    rw [map_smul, hP, vermaEToModel_familyE, gen_smul_toModelE, map_zero] at h1
    have h2 : ThetaE lam (mat K false (dagG h.1)) (WofE lam P) = 0 :=
      (toModelE lam).injective (h1.trans (map_zero _).symm)
    rw [hε, h2]

end OddSingularVector
