/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, Conjecture 8 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

for the ortho-symplectic Lie superalgebras and the odd roots `δ_s + ε_t`, for the two series
`osp(2M+1|2N)` (`odd = true`) and `osp(2M|2N)` (`odd = false`). (For the roots `δ_s - ε_t` the
conjecture is Proposition 9 of the paper: see `Challenge/OspUnique.lean`.)

`Solution/OspConjecture.lean` must prove the very same statement. Everything it depends on is in
`OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.OSP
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
  sorry

end OddSingularVector
