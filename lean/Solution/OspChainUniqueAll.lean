/-
Solution file for `comparator`: the statements of `Challenge/OspChainUniqueAll.lean`, proved by the
development in `OddSingularVector/` (`OSP/ChainUniqueAll.lean`: for `M = 0` the eliminations
leave only the symbol at the root vector of `-δ_1`; for `M ≥ 1`, `OSP/ChainUnique.lean`).
-/
import OddSingularVector.OSP.ChainUniqueAll
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **The chain-sum vector for `β = δ_s` spans, for every `M ≥ 0`.** -/
theorem chain_zero_unique_all {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalZero lam p) (w : VermaO true lam)
    (hw : IsPrimitiveO ℂ true N M w) (hwt : HasWeightO ℂ true (shiftZero lam p) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ true N M) c • (chainO true lam none p • hwvO true lam) := by
  obtain ⟨c, hc⟩ := chainO_zero_unique_all lam hp hlam w hw hwt
  exact ⟨c, by rw [algebraMap_smul]; exact hc⟩

/-- **`Hom_g(M(λ - δ_s), M(λ)) = ℂ` on the hyperplane, for every `M ≥ 0`.** -/
theorem hom_delta_all {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalZero lam p) :
    ∃ f : VermaO true (shiftZero lam p) →ₗ[UO ℂ true N M] VermaO true lam, f ≠ 0 ∧
      ∀ g : VermaO true (shiftZero lam p) →ₗ[UO ℂ true N M] VermaO true lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ true N M) c • f x := by
  obtain ⟨f, hf, huq⟩ := hom_zero_all lam hp hlam
  refine ⟨f, hf, fun g => ?_⟩
  obtain ⟨c, hc⟩ := huq g
  exact ⟨c, fun x => by rw [algebraMap_smul]; exact hc x⟩

end OddSingularVector
