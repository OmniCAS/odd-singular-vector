/-
Solution file for `comparator`: the statements of `Challenge/OspPlus.lean`, proved by the
development in `OddSingularVector/` (`OSP/Family.lean` for the existence, `OSP/UniqueB.lean` for
the uniqueness).
-/
import OddSingularVector.OSP.Family
import OddSingularVector.OSP.UniqueB
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Conjecture 8 for `osp` and `β = δ_s + ε_t`, existence.** For a `β`-atypical weight `λ` there
is a non-zero homomorphism `M(λ - β) → M(λ)` (`odd = true` is `osp(2M+1|2N)`, `odd = false` is
`osp(2M|2N)`). -/
theorem conjecture_8_plus_exists {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus odd lam p q) :
    ∃ f : VermaO odd (shiftPlus lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam, f ≠ 0 :=
  hom_exists_plus odd lam hp hq hlam

/-- **Conjecture 8 for `osp(2M+1|2N)` and `β = δ_s + ε_t`.** For a `β`-atypical weight `λ`,
`Hom_g(M(λ - β), M(λ)) = ℂ`: there is a non-zero homomorphism `M(λ - β) → M(λ)`, and every
homomorphism is a scalar multiple of it. -/
theorem conjecture_8_plus_odd {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus true lam p q) :
    ∃ f : VermaO true (shiftPlus lam p q) →ₗ[UO ℂ true N M] VermaO true lam, f ≠ 0 ∧
      ∀ g : VermaO true (shiftPlus lam p q) →ₗ[UO ℂ true N M] VermaO true lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ true N M) c • f x := by
  obtain ⟨f, hf⟩ := hom_exists_plus true lam hp hq hlam
  refine ⟨f, hf, fun g => ?_⟩
  obtain ⟨c, hc⟩ := hom_unique_plus_B lam hp hq f g hf
  exact ⟨c, fun x => by rw [algebraMap_smul]; exact hc x⟩

end OddSingularVector
