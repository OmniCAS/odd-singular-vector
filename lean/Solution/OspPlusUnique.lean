/-
Solution file for `comparator`: the statements of `Challenge/OspPlusUnique.lean`, proved by the
development in `OddSingularVector/` (`OSP/UniqueB.lean`, `OSP/UniqueD.lean`).
-/
import OddSingularVector.OSP.UniqueB
import OddSingularVector.OSP.UniqueD
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Conjecture 8 for `osp(2M+1|2N)` and `β = δ_s + ε_t`, uniqueness.** For every weight `λ`,
two homomorphisms `M(λ - β) → M(λ)` are proportional: if `f ≠ 0`, every homomorphism is a scalar
multiple of `f`. -/
theorem conjecture_8_plus_unique_odd {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ)
    (f g : VermaO true (shiftPlus lam p q) →ₗ[UO ℂ true N M] VermaO true lam) (hf : f ≠ 0) :
    ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ true N M) c • f x := by
  obtain ⟨c, hc⟩ := hom_unique_plus_B lam hp hq f g hf
  exact ⟨c, fun x => by rw [algebraMap_smul]; exact hc x⟩

/-- **Conjecture 8 for `osp(2M|2N)` and `β = δ_s + ε_t`, uniqueness.** For every weight `λ`,
two homomorphisms `M(λ - β) → M(λ)` are proportional: if `f ≠ 0`, every homomorphism is a scalar
multiple of `f`. -/
theorem conjecture_8_plus_unique_even {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ)
    (f g : VermaO false (shiftPlus lam p q) →ₗ[UO ℂ false N M] VermaO false lam) (hf : f ≠ 0) :
    ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ false N M) c • f x := by
  obtain ⟨c, hc⟩ := hom_unique_plus_D lam hp hq f g hf
  exact ⟨c, fun x => by rw [algebraMap_smul]; exact hc x⟩

end OddSingularVector
