/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, that off the hyperplane `2 (λ + ρ, β) = (β, β)` the Verma module
`M(λ)` of the ortho-symplectic Lie superalgebras `osp(2M|2N)` (`odd = false`) and `osp(2M+1|2N)`
(`odd = true`) has no non-zero vector of weight `λ - β` annihilated by `n⁺`, for each of the three
kinds of odd positive roots `β` of the Borel subalgebra of Section 2.4 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683:

`β = δ_s + ε_t`, `β = δ_s - ε_t` and, for `osp(2M+1|2N)`, the non-isotropic root `β = δ_s`
(positions `p < N ≤ q`, `s = N - p`, `t = q - N + 1`). Equivalently, every homomorphism
`M(λ - β) → M(λ)` is zero. The conditions `2 (λ + ρ, β) = (β, β)` are `AtypicalPlus`
(`Defs/OSP.lean`), `Atypical` (`Defs/GL.lean`) and `AtypicalZero` (`Defs/OSPChain.lean`).

Together with `Challenge/OspConjecture.lean`, `Challenge/OspUnique.lean` and
`Challenge/OspChainUnique.lean` this says: the vectors of weight `λ - β` annihilated by `n⁺` form
a space of dimension one on the hyperplane and are zero off it.

`Solution/OspOffHyperplane.lean` must prove the very same statements. Everything they depend on is
in `OddSingularVector/Defs/OSPChain.lean`, `OddSingularVector/Defs/OSP.lean`,
`OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.OSPChain
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-! ### Vectors -/

/-- **Off the hyperplane there is no singular vector of weight `λ - (δ_s + ε_t)`.** -/
theorem sing_plus_off {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : ¬ AtypicalPlus odd lam p q)
    (w : VermaO odd lam) (hw : IsPrimitiveO ℂ odd N M w)
    (hwt : HasWeightO ℂ odd (shiftPlus lam p q) w) : w = 0 := by
  sorry

/-- **Off the hyperplane there is no singular vector of weight `λ - (δ_s - ε_t)`.** -/
theorem sing_minus_off {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : ¬ Atypical lam p q)
    (w : VermaO odd lam) (hw : IsPrimitiveO ℂ odd N M w)
    (hwt : HasWeightO ℂ odd (shift lam p q) w) : w = 0 := by
  sorry

/-- **Off the hyperplane there is no singular vector of weight `λ - δ_s`** (`osp(2M+1|2N)`,
every `M ≥ 0`). -/
theorem sing_zero_off {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N) (lam : Idx N M → ℂ)
    (hlam : ¬ AtypicalZero lam p) (w : VermaO true lam) (hw : IsPrimitiveO ℂ true N M w)
    (hwt : HasWeightO ℂ true (shiftZero lam p) w) : w = 0 := by
  sorry

/-! ### Homomorphisms -/

/-- **Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0` for `β = δ_s + ε_t`.** -/
theorem hom_plus_off {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : ¬ AtypicalPlus odd lam p q)
    (f : VermaO odd (shiftPlus lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam) : f = 0 := by
  sorry

/-- **Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0` for `β = δ_s - ε_t`.** -/
theorem hom_minus_off {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : ¬ Atypical lam p q)
    (f : VermaO odd (shift lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam) : f = 0 := by
  sorry

/-- **Off the hyperplane `Hom_g(M(λ - δ_s), M(λ)) = 0`** (`osp(2M+1|2N)`, every `M ≥ 0`). -/
theorem hom_zero_off {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N) (lam : Idx N M → ℂ)
    (hlam : ¬ AtypicalZero lam p)
    (f : VermaO true (shiftZero lam p) →ₗ[UO ℂ true N M] VermaO true lam) : f = 0 := by
  sorry

end OddSingularVector
