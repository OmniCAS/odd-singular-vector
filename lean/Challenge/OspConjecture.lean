/-
A statement about `osp` that is NOT proved in this repository: there is no solution file for it.

It is Conjecture 8 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

for the ortho-symplectic Lie superalgebras and the odd roots `δ_s + ε_t`, for the two series
`osp(2M+1|2N)` (`odd = true`) and `osp(2M|2N)` (`odd = false`) together. (For the roots
`δ_s - ε_t` the conjecture is Proposition 9 of the paper: see `Challenge/OspUnique.lean`.)

Proved elsewhere: the case `odd = true`, and the existence of a non-zero homomorphism for both
series (`Challenge/OspPlus.lean`). What is missing is the uniqueness for `osp(2M|2N)`.

Everything the statement depends on is in `OddSingularVector/Defs/OSP.lean`,
`OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.OSP
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Conjecture 8 for `osp` and `β = δ_s + ε_t`** (not proved here for `odd = false`). For a
`β`-atypical weight `λ`, `Hom_g(M(λ - β), M(λ)) = ℂ`: there is a non-zero homomorphism
`M(λ - β) → M(λ)`, and every homomorphism is a scalar multiple of it. No formula for the singular
vector is known in general. -/
theorem conjecture_8_plus {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus odd lam p q) :
    ∃ f : VermaO odd (shiftPlus lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam, f ≠ 0 ∧
      ∀ g : VermaO odd (shiftPlus lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ odd N M) c • f x := by
  sorry

end OddSingularVector
