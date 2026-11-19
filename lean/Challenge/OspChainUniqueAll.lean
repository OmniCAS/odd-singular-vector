/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, the statements of `Challenge/OspChainUnique.lean` for the
non-isotropic odd root `β = δ_s` of `osp(2M+1|2N)` without the hypothesis `M ≥ 1`; the new case is
`M = 0`, the Lie superalgebra `osp(1|2N)`. The setting and the element `chainO true lam none p`
are those of `Challenge/OspChain.lean` (position `p < N`, `s = N - p`).

* `chain_zero_unique_all`: if `2 (λ + ρ, β) = (β, β)`, every vector of weight `λ - δ_s`
  annihilated by `n⁺` is a scalar multiple of the chain-sum vector;
* `hom_delta_all`: then `Hom_g(M(λ - δ_s), M(λ)) = ℂ`.

`Solution/OspChainUniqueAll.lean` must prove the very same statements. Everything they depend on
is in `OddSingularVector/Defs/OSPChain.lean`, `OddSingularVector/Defs/OSP.lean`,
`OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.OSPChain
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **The chain-sum vector for `β = δ_s` spans, for every `M ≥ 0`.** -/
theorem chain_zero_unique_all {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalZero lam p) (w : VermaO true lam)
    (hw : IsPrimitiveO ℂ true N M w) (hwt : HasWeightO ℂ true (shiftZero lam p) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ true N M) c • (chainO true lam none p • hwvO true lam) := by
  sorry

/-- **`Hom_g(M(λ - δ_s), M(λ)) = ℂ` on the hyperplane, for every `M ≥ 0`.** -/
theorem hom_delta_all {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalZero lam p) :
    ∃ f : VermaO true (shiftZero lam p) →ₗ[UO ℂ true N M] VermaO true lam, f ≠ 0 ∧
      ∀ g : VermaO true (shiftZero lam p) →ₗ[UO ℂ true N M] VermaO true lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ true N M) c • f x := by
  sorry

end OddSingularVector
