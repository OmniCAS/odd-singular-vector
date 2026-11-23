/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, the half of the dichotomy for `gl(m|n)` that is not in

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683:

for an odd positive root `β = δ_s - ε_t` (positions `p < m ≤ q`) and a weight `λ` that is not
`β`-atypical, the Verma module `M(λ)` has no non-zero vector of weight `λ - β` annihilated by
`n⁺`; equivalently, every homomorphism `M(λ - β) → M(λ)` is zero. (All odd roots of `gl(m|n)` are
isotropic, so the hyperplane `2 (λ + ρ, β) = (β, β)` is `(λ + ρ, β) = 0`, which is `Atypical`.)

Together with `Challenge/Existence.lean` and `Challenge/Main.lean` (Theorem 1 of the paper) this
says: the vectors of weight `λ - β` annihilated by `n⁺` form a space of dimension one on the
hyperplane and are zero off it.

`Solution/GlOffHyperplane.lean` must prove the very same statements. Everything they depend on is
in `OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.GL
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Off the hyperplane there is no singular vector of weight `λ - β`.** -/
theorem theorem_1_off {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : ¬ Atypical lam p q) (w : Verma lam)
    (hw : IsPrimitive ℂ m n w) (hwt : HasWeight ℂ (shift lam p q) w) : w = 0 := by
  sorry

/-- **Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0`.** -/
theorem theorem_1_hom_off {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : ¬ Atypical lam p q)
    (f : Verma (shift lam p q) →ₗ[U ℂ m n] Verma lam) : f = 0 := by
  sorry

end OddSingularVector
