/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states the uniqueness part of Proposition 9 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

with `sorry` as proof: for `g = osp(2M|2N)` (`odd = false`) or `osp(2M+1|2N)` (`odd = true`), an
odd root `β = δ_s - ε_t` and a `β`-atypical weight `λ`, the vector `S_{-β} v_λ⁺` is the unique
(up to a scalar) vector of `M(λ)` of weight `λ - β` annihilated by `n⁺`; hence
`Hom_g(M(λ - β), M(λ)) = ℂ`, i.e. Conjecture 8 of the paper holds for these roots.

`Solution/OspUnique.lean` must prove the very same statements. Everything they depend on is in
`OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean` and Mathlib.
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

/-- **Conjecture 8 for `osp` and `β = δ_s - ε_t`** (the remark after Proposition 9). For a
`β`-atypical weight `λ`, `Hom_g(M(λ - β), M(λ)) = ℂ`: there is a non-zero homomorphism
`M(λ - β) → M(λ)`, and every homomorphism is a scalar multiple of it. -/
theorem prop_9_hom {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : Atypical lam p q) :
    ∃ f : VermaO odd (shift lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam, f ≠ 0 ∧
      ∀ g : VermaO odd (shift lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ odd N M) c • f x := by
  sorry

end OddSingularVector
