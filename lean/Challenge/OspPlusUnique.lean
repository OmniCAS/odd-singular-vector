/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, the uniqueness half of Conjecture 8 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

for the ortho-symplectic Lie superalgebras and the odd roots `β = δ_s + ε_t`, in a form that
does not use atypicality: for every weight `λ`, the space `Hom_g(M(λ - β), M(λ))` has dimension
at most one. There is one statement for `osp(2M+1|2N)` and one for `osp(2M|2N)`.

The existence half is in `Challenge/OspPlus.lean`, and the conjecture itself in
`Challenge/OspConjecture.lean`.

`Solution/OspPlusUnique.lean` must prove the very same statements. Everything they depend on is
in `OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean` and Mathlib.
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

/-- **Conjecture 8 for `osp(2M|2N)` and `β = δ_s + ε_t`, uniqueness.** For every weight `λ`,
two homomorphisms `M(λ - β) → M(λ)` are proportional: if `f ≠ 0`, every homomorphism is a scalar
multiple of `f`. -/
theorem conjecture_8_plus_unique_even {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ)
    (f g : VermaO false (shiftPlus lam p q) →ₗ[UO ℂ false N M] VermaO false lam) (hf : f ≠ 0) :
    ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ false N M) c • f x := by
  sorry

end OddSingularVector
