/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, two parts of Conjecture 8 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

for the ortho-symplectic Lie superalgebras and the odd roots `β = δ_s + ε_t`:

* `conjecture_8_plus_exists`: for `osp(2M+1|2N)` and for `osp(2M|2N)`, and a `β`-atypical weight
  `λ`, there is a non-zero homomorphism `M(λ - β) → M(λ)`;
* `conjecture_8_plus_odd`: the conjecture for `osp(2M+1|2N)`: for a `β`-atypical weight `λ`,
  `Hom_g(M(λ - β), M(λ)) = ℂ`.

The uniqueness for `osp(2M|2N)` is NOT proved here: the statement for the two series together is
`Challenge/OspConjecture.lean`, which has no solution file.

`Solution/OspPlus.lean` must prove the very same statements. Everything they depend on is in
`OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.OSP
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Conjecture 8 for `osp` and `β = δ_s + ε_t`, existence.** For a `β`-atypical weight `λ` there
is a non-zero homomorphism `M(λ - β) → M(λ)` (`odd = true` is `osp(2M+1|2N)`, `odd = false` is
`osp(2M|2N)`). -/
theorem conjecture_8_plus_exists {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus odd lam p q) :
    ∃ f : VermaO odd (shiftPlus lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam, f ≠ 0 := by
  sorry

/-- **Conjecture 8 for `osp(2M+1|2N)` and `β = δ_s + ε_t`.** For a `β`-atypical weight `λ`,
`Hom_g(M(λ - β), M(λ)) = ℂ`: there is a non-zero homomorphism `M(λ - β) → M(λ)`, and every
homomorphism is a scalar multiple of it. -/
theorem conjecture_8_plus_odd {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus true lam p q) :
    ∃ f : VermaO true (shiftPlus lam p q) →ₗ[UO ℂ true N M] VermaO true lam, f ≠ 0 ∧
      ∀ g : VermaO true (shiftPlus lam p q) →ₗ[UO ℂ true N M] VermaO true lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ true N M) c • f x := by
  sorry

end OddSingularVector
