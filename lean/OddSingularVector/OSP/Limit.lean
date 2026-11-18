/-
Three tools for a passage to the limit along a line of weights.

* `lim_ker_of_infinite`: if `Φ₀ + τ Φ₁` has a non-zero kernel for infinitely many `τ`, so has `Φ₀`
  (the source is finite-dimensional).
* `lim_finite_Fle`: the vectors of degree at most `k` of the Fock space form a finite-dimensional
  space.
* `lim_Hval_sub`, `lim_Hval_congr`, `lim_hatv_add`: the scalars `Hval` along a line of weights.
* `lim_finite_zeros`: a product of affine functions with non-zero slopes vanishes at finitely many
  points.
-/
import OddSingularVector.OSP.Reduce
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

namespace OddSingularVector

open Finset

universe u

/-! ### A semicontinuity lemma -/

/-- If `Φ₀ + τ Φ₁` has a non-zero kernel for infinitely many `τ`, so has `Φ₀`. -/
theorem lim_ker_of_infinite {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [AddCommGroup V] [Module K V] (Φ₀ Φ₁ : W →ₗ[K] V)
    (h : {τ : K | ∃ w : W, w ≠ 0 ∧ Φ₀ w + τ • Φ₁ w = 0}.Infinite) :
    ∃ w : W, w ≠ 0 ∧ Φ₀ w = 0 := by
  by_contra hcon
  -- `Φ₀` is injective, so it has a left inverse `L`
  have hker : LinearMap.ker Φ₀ = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun w hw => ?_
    by_contra hne
    exact hcon ⟨w, hne, hw⟩
  obtain ⟨L, hL⟩ := Φ₀.exists_leftInverse_of_injective hker
  have hL' : ∀ w : W, L (Φ₀ w) = w := fun w => LinearMap.congr_fun hL w
  -- every such `τ` gives the eigenvalue `-τ⁻¹` of `A = L ∘ Φ₁`, and `A` has finitely many of them
  let A : Module.End K W := L ∘ₗ Φ₁
  have hinj : Set.InjOn (fun τ : K => -τ⁻¹)
      ((fun τ : K => -τ⁻¹) ⁻¹' {μ : K | A.HasEigenvalue μ}) :=
    fun a _ b _ hab => inv_injective (neg_injective hab)
  refine h (((Module.End.finite_hasEigenvalue A).preimage hinj).subset ?_)
  rintro τ ⟨w, hw, hτ⟩
  have h1 : w + τ • A w = 0 := by
    have h2 := congrArg L hτ
    rw [map_add, map_smul, hL', map_zero] at h2
    exact h2
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at h1
    exact hw h1
  have h3 : A w = (-τ⁻¹) • w := by
    have h4 : τ • A w = -w := (neg_eq_of_add_eq_zero_right h1).symm
    rw [neg_smul, ← smul_neg, ← h4, smul_smul, inv_mul_cancel₀ hτ0, one_smul]
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr h3, hw⟩

/-! ### The degree filtration of the Fock space is finite-dimensional -/

section Filtration

variable {K : Type u} [Field K] {m n : ℕ} [Parity m n]

/-- The vectors of degree at most `k` form a finite-dimensional space. -/
theorem lim_finite_Fle (k : ℤ) : Module.Finite K (Fle K m n k) := by
  -- the spanning set is the image of the lists of length at most `k`
  have hfin : {u : Fock K m n | ∃ L : List (Var m n), (L.length : ℤ) ≤ k ∧
      u = (L.map (fun v => (y v : Op K m n))).prod vac}.Finite := by
    refine ((List.finite_length_le (Var m n) k.toNat).image
      fun L : List (Var m n) => (L.map (fun v => (y v : Op K m n))).prod vac).subset ?_
    rintro u ⟨L, hL, rfl⟩
    exact ⟨L, (by omega : L.length ≤ k.toNat), rfl⟩
  exact Module.Finite.span_of_finite K hfin

end Filtration

/-! ### The scalars `Hval` along a line -/

section Scalars

variable {K : Type u} [Field K] {N M : ℕ}

/-- The difference of two values of `Hval` moves affinely along a common translation. -/
theorem lim_Hval_sub (S : Finset (IdxO N M)) (v v' u : IdxO N M → K) (τ : K) :
    Hval S (fun a => v a + τ * u a) - Hval S (fun a => v' a + τ * u a)
      = (Hval S v - Hval S v') + τ * (2 * ∑ a ∈ S, sgp K a * u a * (v a - v' a)) := by
  -- the quadratic part gives the slope
  have hQ : ∑ i ∈ S, sgp K i * (v i + τ * u i) * (v i + τ * u i)
        - ∑ i ∈ S, sgp K i * (v' i + τ * u i) * (v' i + τ * u i)
      = (∑ i ∈ S, sgp K i * v i * v i - ∑ i ∈ S, sgp K i * v' i * v' i)
        + τ * (2 * ∑ a ∈ S, sgp K a * u a * (v a - v' a)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  -- the part with `ccO` and `ssO` is linear, so the translation cancels
  have hL : (∑ i ∈ S, ∑ j ∈ S, if (posV i : Idx (DV N M) 0) < posV j then
          sgp K j * ccO K i j * ((v i + τ * u i) - ssO K i j * (v j + τ * u j)) else 0)
        - (∑ i ∈ S, ∑ j ∈ S, if (posV i : Idx (DV N M) 0) < posV j then
          sgp K j * ccO K i j * ((v' i + τ * u i) - ssO K i j * (v' j + τ * u j)) else 0)
      = (∑ i ∈ S, ∑ j ∈ S, if (posV i : Idx (DV N M) 0) < posV j then
          sgp K j * ccO K i j * (v i - ssO K i j * v j) else 0)
        - (∑ i ∈ S, ∑ j ∈ S, if (posV i : Idx (DV N M) 0) < posV j then
          sgp K j * ccO K i j * (v' i - ssO K i j * v' j) else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · ring
    · rfl
  unfold Hval
  linear_combination hQ + hL

/-- `Hval S` only depends on the values on `S`. -/
theorem lim_Hval_congr (S : Finset (IdxO N M)) (v v' : IdxO N M → K)
    (h : ∀ a ∈ S, v a = v' a) : Hval S v = Hval S v' := by
  unfold Hval
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_)
    (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_)
  · rw [h i hi]
  · rw [h i hi, h j hj]

/-- `hatv` along a line of weights. -/
theorem lim_hatv_add (lam bet : Idx N M → K) (τ : K) (a : IdxO N M) :
    hatv (fun b => lam b + τ * bet b) a = hatv lam a + τ * hatv bet a := by
  rcases a with _ | ⟨_ | _, a⟩
  · show (0 : K) = 0 + τ * 0
    rw [mul_zero, add_zero]
  · rfl
  · show -(lam a + τ * bet a) = -lam a + τ * -bet a
    ring

/-- A product of affine functions with non-zero slopes vanishes at finitely many points. -/
theorem lim_finite_zeros {ι : Type*} (s : Finset ι) (a b : ι → K) (hb : ∀ i ∈ s, b i ≠ 0) :
    {τ : K | ∏ i ∈ s, (a i + τ * b i) = 0}.Finite := by
  classical
  -- a zero of the product is one of the points `-a i / b i`
  refine (s.image fun i => -(a i) / b i).finite_toSet.subset ?_
  intro τ hτ
  obtain ⟨i, hi, h0⟩ := Finset.prod_eq_zero_iff.mp hτ
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, ?_⟩)
  rw [div_eq_iff (hb i hi)]
  linear_combination -h0

end Scalars

end OddSingularVector
