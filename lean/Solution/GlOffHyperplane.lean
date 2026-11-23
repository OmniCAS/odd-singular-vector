/-
Solution file for `comparator`: the statements of `Challenge/GlOffHyperplane.lean` (for an odd
positive root `β = δ_s - ε_t` of `gl(m|n)` and a weight `λ` that is not `β`-atypical, no non-zero
vector of weight `λ - β` annihilated by `n⁺`, and `Hom_g(M(λ - β), M(λ)) = 0`), proved by the
Casimir argument of `OddSingularVector/GlOffHyperplane.lean`: the Casimir element
`Ω = ∑_{i,j} (-1)^{|j|} E_{i,j} E_{j,i}` is central, acts on `M(λ)` by `HvalGL λ` and on a vector of
weight `λ - β` annihilated by `n⁺` by `HvalGL (λ - β)`, and the difference is twice the left-hand
side of `Atypical`.
-/
import OddSingularVector.GlOffHyperplane
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Off the hyperplane there is no singular vector of weight `λ - β`.** -/
theorem theorem_1_off {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : ¬ Atypical lam p q) (w : Verma lam)
    (hw : IsPrimitive ℂ m n w) (hwt : HasWeight ℂ (shift lam p q) w) : w = 0 :=
  primitive_eq_zero_off lam hp hq hlam hw hwt

/-- **Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0`.** -/
theorem theorem_1_hom_off {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : ¬ Atypical lam p q)
    (f : Verma (shift lam p q) →ₗ[U ℂ m n] Verma lam) : f = 0 :=
  hom_eq_zero_off lam hp hq hlam f

end OddSingularVector
