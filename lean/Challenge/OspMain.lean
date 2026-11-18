/-
Statements about `osp` that are NOT proved in this repository: there is no solution file for them.

They are the uniqueness part of Proposition 9 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

and its Conjecture 8 for the ortho-symplectic Lie superalgebras and the odd roots `δ_s + ε_t`.
Everything they depend on is in `OddSingularVector/Defs/OSP.lean`,
`OddSingularVector/Defs/GL.lean` and Mathlib.

* `prop_9_unique` is a theorem of the paper (Proposition 9).
* `conjecture_8_plus` is an open conjecture.

That the vector of Proposition 9 is a singular vector is stated in `Challenge/Osp.lean` and
`Challenge/OspExistence.lean` (and proved).
-/
import OddSingularVector.Defs.OSP
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Proposition 9, uniqueness.** Every vector of `M(λ)` of weight `λ - β` annihilated by `n⁺`
is a scalar multiple of `S_{-β} v_λ⁺`. -/
theorem prop_9_unique {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : Atypical lam p q) (w : VermaO odd lam)
    (hw : IsPrimitiveO ℂ odd N M w) (hwt : HasWeightO ℂ odd (shift lam p q) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ odd N M) c • (SO odd lam p q • hwvO odd lam) := by
  sorry

/-- **Conjecture 8 for `osp` and `β = δ_s + ε_t`** (open). For a `β`-atypical weight `λ`,
`Hom_g(M(λ - β), M(λ)) = ℂ`: there is a non-zero homomorphism `M(λ - β) → M(λ)`, and every
homomorphism is a scalar multiple of it. No formula for the singular vector is known in general. -/
theorem conjecture_8_plus {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus odd lam p q) :
    ∃ f : VermaO odd (shiftPlus lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam, f ≠ 0 ∧
      ∀ g : VermaO odd (shiftPlus lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ odd N M) c • f x := by
  sorry

end OddSingularVector
