/-
Solution file for `comparator`: the statement of `Challenge/OspConjecture.lean`, proved by the
development in `OddSingularVector/` (`OSP/Family.lean` for the existence, `OSP/UniqueB.lean` and
`OSP/UniqueD.lean` for the uniqueness).
-/
import OddSingularVector.OSP.Family
import OddSingularVector.OSP.UniqueB
import OddSingularVector.OSP.UniqueD
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Conjecture 8 for `osp` and `β = δ_s + ε_t`.** For a `β`-atypical weight `λ`,
`Hom_g(M(λ - β), M(λ)) = ℂ`: there is a non-zero homomorphism `M(λ - β) → M(λ)`, and every
homomorphism is a scalar multiple of it (`odd = true` is `osp(2M+1|2N)`, `odd = false` is
`osp(2M|2N)`). The proof of this statement does not use a formula for the singular vector; explicit
formulas are stated in `Challenge/OspChain.lean`, `Challenge/OspChainZero.lean` and
`Challenge/OspChainDeriv.lean`. -/
theorem conjecture_8_plus {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus odd lam p q) :
    ∃ f : VermaO odd (shiftPlus lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam, f ≠ 0 ∧
      ∀ g : VermaO odd (shiftPlus lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ odd N M) c • f x := by
  obtain ⟨f, hf⟩ := hom_exists_plus odd lam hp hq hlam
  refine ⟨f, hf, fun g => ?_⟩
  cases odd with
  | true =>
    obtain ⟨c, hc⟩ := hom_unique_plus_B lam hp hq f g hf
    exact ⟨c, fun x => by rw [algebraMap_smul]; exact hc x⟩
  | false =>
    obtain ⟨c, hc⟩ := hom_unique_plus_D lam hp hq f g hf
    exact ⟨c, fun x => by rw [algebraMap_smul]; exact hc x⟩

end OddSingularVector
