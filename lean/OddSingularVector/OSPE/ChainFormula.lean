/-
The Casimir candidate of the Borel subalgebra (II) is a non-zero multiple of the chain-sum vector.

`WE_eq_chainE`: `WE λ i₀ e = (-4)^{|R|} (-2)^{|C|} · chainE λ i₀ e · vac`, from the double chain
sum `WE_eq_sum` and the differences of the Casimir scalars `cspE_sub`, `cglE_sub`
(`-4 A(x)`, `-2 B(k)`). Hence the vector `chainE λ i₀ e · vac` of the model is annihilated by the
upper triangular matrices of `sp(2N)` and of `gl(M)`, for every weight `λ`
(`ThetaE_chainE_inner`, `ThetaE_chainE_outer`).
-/
import OddSingularVector.OSPE.ChainInv
import OddSingularVector.OSPE.BlockScalars

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

theorem prod_const_mul_sdiff {σ : Type*} [DecidableEq σ] (T I : Finset σ) (hI : I ⊆ T)
    (κ : K) (a : σ → K) :
    κ ^ I.card * ∏ x ∈ T \ I, (κ * a x) = κ ^ T.card * ∏ x ∈ T \ I, a x := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc, ← pow_add,
    Finset.card_sdiff_of_subset hI, Nat.add_sub_cancel' (Finset.card_le_card hI)]

/-- **The Casimir candidate is a multiple of the chain-sum vector.** -/
theorem WE_eq_chainE (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {e : Idx N M} (he : N ≤ (e : ℕ)) :
    WE lam i₀ e = ((-4 : K) ^ (rowsE M (posE i₀)).card * (-2 : K) ^ (colsE e).card)
      • repE lam (chainE lam i₀ e) vac := by
  classical
  rw [WE_eq_sum lam hi he]
  unfold chainE
  rw [map_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [map_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hI' := Finset.mem_powerset.mp hI
  have hJ' := Finset.mem_powerset.mp hJ
  have eA : ∏ x ∈ rowsE M (posE i₀) \ I, (cspE lam i₀ - cspE lam (atE x))
      = ∏ x ∈ rowsE M (posE i₀) \ I, ((-4 : K) * (ellE lam i₀ - ellE lam (atE x))) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hx' : x ∈ SeNE N M := by
      have h1 := (Finset.mem_sdiff.mp hx).1
      rw [rowsE_eq hi] at h1
      exact (Finset.mem_filter.mp h1).1
    exact cspE_sub lam hi (atE_mem_SeE hx')
  have eB : ∏ k ∈ colsE e \ J, (cglE lam (some (false, e)) - cglE lam (some (false, k)))
      = ∏ k ∈ colsE e \ J,
          ((-2 : K) * (lam e - lam k + (((k : ℕ) : K) - ((e : ℕ) : K)))) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : N ≤ (k : ℕ) := by
      have h1 := (Finset.mem_sdiff.mp hk).1
      rw [colsE, Finset.mem_filter] at h1
      have := Fin.lt_def.mp h1.2
      omega
    exact cglE_sub lam he hk'
  rw [eA, eB, prod_const_mul_sdiff _ _ hI', prod_const_mul_sdiff _ _ hJ', map_smul,
    LinearMap.smul_apply, smul_smul]
  unfold chainPairVecE
  congr 1
  ring

theorem chainE_const_ne_zero [CharZero K] (n m : ℕ) :
    ((-4 : K) ^ n * (-2 : K) ^ m) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))

/-- **The chain-sum vector is annihilated by the upper triangular matrices of `sp(2N)`.** -/
theorem ThetaE_chainE_inner [CharZero K] (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {e : Idx N M} (he : N ≤ (e : ℕ)) {q : Bool}
    {X : Matrix (IdxO N M) (IdxO N M) K} (hq : ∀ a b, X a b ≠ 0 → pvV a b = q)
    (hs : starM K X = -X) (hup : ∀ a b, X a b ≠ 0 → posE a < posE b)
    (hin : ∀ a b, X a b ≠ 0 → a ∈ (SeE : Finset (IdxO N M)) ∧ b ∈ (SeE : Finset (IdxO N M))) :
    ThetaE lam X (repE lam (chainE lam i₀ e) vac) = 0 := by
  have h := ThetaE_WE_inner lam hi he hq hs hup hin
  rw [WE_eq_chainE lam hi he, map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (chainE_const_ne_zero _ _)

/-- **The chain-sum vector is annihilated by the upper triangular matrices of `gl(M)`.** -/
theorem ThetaE_chainE_outer [CharZero K] (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {e : Idx N M} (he : N ≤ (e : ℕ)) {q : Bool}
    {X : Matrix (IdxO N M) (IdxO N M) K} (hq : ∀ a b, X a b ≠ 0 → pvV a b = q)
    (hs : starM K X = -X) (hup : ∀ a b, X a b ≠ 0 → posE a < posE b)
    (hout : ∀ a b, X a b ≠ 0 → a ∉ (SeE : Finset (IdxO N M)) ∧ b ∉ (SeE : Finset (IdxO N M)))
    (hblk : ∀ a b, X a b ≠ 0 → (a ∈ (SdE : Finset (IdxO N M)) ↔ b ∈ SdE)) :
    ThetaE lam X (repE lam (chainE lam i₀ e) vac) = 0 := by
  have h := ThetaE_WE_outer lam hi he hq hs hup hout hblk
  rw [WE_eq_chainE lam hi he, map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (chainE_const_ne_zero _ _)

end OddSingularVector
