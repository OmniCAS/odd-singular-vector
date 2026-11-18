/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states the existence part of Proposition 9 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

with `sorry` as proof: for `g = osp(2M|2N)` (`odd = false`) or `osp(2M+1|2N)` (`odd = true`), the
Verma module `M(λ)` is not zero, and for an odd root `β = δ_s - ε_t` and a `β`-atypical weight `λ`
the vector `S_{-β} v_λ⁺` is a singular vector (not zero, annihilated by `n⁺`) of weight `λ - β`.

`Solution/OspExistence.lean` must prove the very same statements. Everything they depend on is in
`OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.OSP
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- The Verma module of `osp` is not zero. -/
theorem hwvO_ne_zero {N M : ℕ} (odd : Bool) (lam : Idx N M → ℂ) : hwvO odd lam ≠ 0 := by
  sorry

/-- **Proposition 9, existence.** For `β = δ_s - ε_t` and a `β`-atypical weight `λ`, the vector
`S_{-β} v_λ⁺` is a singular vector of `M(λ)` of weight `λ - β`. -/
theorem prop_9_singular {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : Atypical lam p q) :
    IsSingularO ℂ odd N M (SO odd lam p q • hwvO odd lam) ∧
      HasWeightO ℂ odd (shift lam p q) (SO odd lam p q • hwvO odd lam) := by
  sorry

end OddSingularVector
