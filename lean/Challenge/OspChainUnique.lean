/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, uniqueness statements for the chain-sum vector of
`Challenge/OspChain.lean` and the roots that `Challenge/OspChainZero.lean` leaves out. The setting
is the same: the ortho-symplectic Lie superalgebras `osp(2M|2N)` (`odd = false`) and
`osp(2M+1|2N)` (`odd = true`) with the Borel subalgebra of Section 2.4 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

and the element `chainO odd lam i₀ p` of `OddSingularVector/Defs/OSPChain.lean`.

* `chain_minus_unique`: for `β = δ_s - ε_t` and a `β`-atypical weight `λ`, every vector of weight
  `λ - β` annihilated by `n⁺` is a scalar multiple of the chain-sum vector;
* `chain_zero_unique`: the same for the non-isotropic odd root `β = δ_s` of `osp(2M+1|2N)`,
  `M ≥ 1`, when `2 (λ + ρ, β) = (β, β)`;
* `hom_delta`: under the same condition, `Hom_g(M(λ - δ_s), M(λ)) = ℂ`.

`Solution/OspChainUnique.lean` must prove the very same statements. Everything they depend on is
in `OddSingularVector/Defs/OSPChain.lean`, `OddSingularVector/Defs/OSP.lean`,
`OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.OSPChain
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **The chain-sum vector for `β = δ_s - ε_t` spans.** For a `β`-atypical weight `λ`, every
vector of weight `λ - β` annihilated by `n⁺` is a scalar multiple of the chain-sum vector. -/
theorem chain_minus_unique {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : Atypical lam p q) (w : VermaO odd lam)
    (hw : IsPrimitiveO ℂ odd N M w) (hwt : HasWeightO ℂ odd (shift lam p q) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ odd N M) c
      • (chainO odd lam (some (false, q)) p • hwvO odd lam) := by
  sorry

/-- **The chain-sum vector for the root `β = δ_s` of `osp(2M+1|2N)`, `M ≥ 1`, spans.** When
`2 (λ + ρ, β) = (β, β)`, every vector of weight `λ - β` annihilated by `n⁺` is a scalar multiple
of the chain-sum vector. -/
theorem chain_zero_unique {N M : ℕ} (hM : 0 < M) (p : Idx N M) (hp : (p : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalZero lam p) (w : VermaO true lam)
    (hw : IsPrimitiveO ℂ true N M w) (hwt : HasWeightO ℂ true (shiftZero lam p) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ true N M) c • (chainO true lam none p • hwvO true lam) := by
  sorry

/-- **The non-isotropic odd root `β = δ_s` of `osp(2M+1|2N)`, `M ≥ 1`.** When
`2 (λ + ρ, β) = (β, β)`, `Hom_g(M(λ - β), M(λ)) = ℂ`: there is a non-zero homomorphism
`M(λ - β) → M(λ)`, and every homomorphism is a scalar multiple of it. -/
theorem hom_delta {N M : ℕ} (hM : 0 < M) (p : Idx N M) (hp : (p : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalZero lam p) :
    ∃ f : VermaO true (shiftZero lam p) →ₗ[UO ℂ true N M] VermaO true lam, f ≠ 0 ∧
      ∀ g : VermaO true (shiftZero lam p) →ₗ[UO ℂ true N M] VermaO true lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ true N M) c • f x := by
  sorry

end OddSingularVector
