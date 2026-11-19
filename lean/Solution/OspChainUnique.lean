/-
Solution file for `comparator`: the statements of `Challenge/OspChainUnique.lean`, proved by the
development in `OddSingularVector/` (`OSP/ChainUnique.lean`).
-/
import OddSingularVector.OSP.ChainUnique
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **The chain-sum vector for `β = δ_s - ε_t` spans.** For a `β`-atypical weight `λ`, every
vector of weight `λ - β` annihilated by `n⁺` is a scalar multiple of the chain-sum vector. -/
theorem chain_minus_unique {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : Atypical lam p q) (w : VermaO odd lam)
    (hw : IsPrimitiveO ℂ odd N M w) (hwt : HasWeightO ℂ odd (shift lam p q) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ odd N M) c
      • (chainO odd lam (some (false, q)) p • hwvO odd lam) := by
  obtain ⟨c, hc⟩ := chainO_minus_unique odd lam hp hq hlam w hw hwt
  exact ⟨c, by rw [algebraMap_smul]; exact hc⟩

/-- **The chain-sum vector for the root `β = δ_s` of `osp(2M+1|2N)`, `M ≥ 1`, spans.** When
`2 (λ + ρ, β) = (β, β)`, every vector of weight `λ - β` annihilated by `n⁺` is a scalar multiple
of the chain-sum vector. -/
theorem chain_zero_unique {N M : ℕ} (hM : 0 < M) (p : Idx N M) (hp : (p : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalZero lam p) (w : VermaO true lam)
    (hw : IsPrimitiveO ℂ true N M w) (hwt : HasWeightO ℂ true (shiftZero lam p) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ true N M) c • (chainO true lam none p • hwvO true lam) := by
  obtain ⟨c, hc⟩ := chainO_zero_unique hM lam hp hlam w hw hwt
  exact ⟨c, by rw [algebraMap_smul]; exact hc⟩

/-- **The non-isotropic odd root `β = δ_s` of `osp(2M+1|2N)`, `M ≥ 1`.** When
`2 (λ + ρ, β) = (β, β)`, `Hom_g(M(λ - β), M(λ)) = ℂ`: there is a non-zero homomorphism
`M(λ - β) → M(λ)`, and every homomorphism is a scalar multiple of it. -/
theorem hom_delta {N M : ℕ} (hM : 0 < M) (p : Idx N M) (hp : (p : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalZero lam p) :
    ∃ f : VermaO true (shiftZero lam p) →ₗ[UO ℂ true N M] VermaO true lam, f ≠ 0 ∧
      ∀ g : VermaO true (shiftZero lam p) →ₗ[UO ℂ true N M] VermaO true lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ true N M) c • f x := by
  obtain ⟨f, hf, huq⟩ := hom_zero hM lam hp hlam
  refine ⟨f, hf, fun g => ?_⟩
  obtain ⟨c, hc⟩ := huq g
  exact ⟨c, fun x => by rw [algebraMap_smul]; exact hc x⟩

end OddSingularVector
