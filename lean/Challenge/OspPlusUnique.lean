/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, the uniqueness half of Conjecture 8 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

for `g = osp(2M+1|2N)` and the odd roots `β = δ_s + ε_t`: for every weight `λ` (atypical or not),
the space `Hom_g(M(λ - β), M(λ))` has dimension at most one.

The existence half (a non-zero homomorphism for a `β`-atypical weight) is in
`Challenge/OspPlus.lean`. The uniqueness for `osp(2M|2N)` is NOT proved: the statement for the two
series together is `Challenge/OspConjecture.lean`, which has no solution file.

`Solution/OspPlusUnique.lean` must prove the very same statement. Everything it depends on is in
`OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.OSP
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Conjecture 8 for `osp(2M+1|2N)` and `β = δ_s + ε_t`, uniqueness.** For every weight `λ`,
two homomorphisms `M(λ - β) → M(λ)` are proportional: if `f ≠ 0`, every homomorphism is a scalar
multiple of `f`. -/
theorem conjecture_8_plus_unique_odd {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ)
    (f g : VermaO true (shiftPlus lam p q) →ₗ[UO ℂ true N M] VermaO true lam) (hf : f ≠ 0) :
    ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ true N M) c • f x := by
  sorry

end OddSingularVector
