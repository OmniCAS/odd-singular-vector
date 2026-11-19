/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, an explicit singular vector on the hyperplane where the chain-sum
vector of `Challenge/OspChain.lean` vanishes. The setting is that of `Challenge/OspChainZero.lean`:
the ortho-symplectic Lie superalgebra `osp(2M|2N)` with the Borel subalgebra of Section 2.4 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

the odd root `β = δ_s + ε_t` (positions `p < N ≤ q`, `s = N - p`, `t = q - N + 1`), and the
chain-sum element `chainO false lam (some (true, q)) p` of `OddSingularVector/Defs/OSPChain.lean`,
whose vector vanishes exactly when `λ_q + (N + M - 1 - q) = 0`
(`chain_plus_eq_zero_iff_even`). The element `dchainO odd lam p q` of
`OddSingularVector/Defs/OSPChainDeriv.lean` is the chain sum with the product of scalars of each
term replaced by its derivative along `β`, written out by the product rule.

* `dchain_plus_derivative` (both series): along the line `λ + τ β` (`linePlus`) the chain-sum
  element is a polynomial in `τ` with coefficients in the enveloping algebra, with constant term
  the chain-sum element at `λ` and with coefficient of `τ` equal to `dchainO`; that is, `dchainO`
  is the derivative of the chain-sum element along `β`;
* `dchain_plus_ne_zero`: for `osp(2M|2N)` the vector `dchainO • v_λ⁺` is not zero, for every
  weight `λ`;
* `dchain_plus_weight`, `dchain_plus_primitive`, `dchain_plus_singular`: for a `β`-atypical weight
  `λ` of `osp(2M|2N)` with `λ_q + (N + M - 1 - q) = 0` this vector has weight `λ - β`, is
  annihilated by `n⁺`, and is a singular vector;
* `dchain_plus_unique`: for such a weight every vector of weight `λ - β` annihilated by `n⁺` is a
  scalar multiple of it.

Together with `chain_plus_singular`, `chain_plus_eq_zero_iff_even` and `chain_plus_unique` this
gives an explicit spanning singular vector at every `β`-atypical weight of `osp(2M|2N)`.

`Solution/OspChainDeriv.lean` must prove the very same statements. Everything they depend on is in
`OddSingularVector/Defs/OSPChainDeriv.lean`, `OddSingularVector/Defs/OSPChain.lean`,
`OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.OSPChainDeriv
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **`dchainO` is the derivative of the chain-sum element along `β = δ_s + ε_t`**: the chain-sum
element at `λ + τ β` is the chain-sum element at `λ`, plus `τ` times `dchainO`, plus a polynomial
in `τ` divisible by `τ²` with coefficients in the enveloping algebra. -/
theorem dchain_plus_derivative {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    ∃ (n : ℕ) (c : ℕ → UO ℂ odd N M), ∀ τ : ℂ,
      chainO odd (linePlus lam p q τ) (some (true, q)) p
        = chainO odd lam (some (true, q)) p + τ • dchainO odd lam p q
          + ∑ k ∈ Finset.range n, τ ^ (k + 2) • c k := by
  sorry

/-- **For `osp(2M|2N)` the vector of `dchainO` is never zero.** -/
theorem dchain_plus_ne_zero {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    dchainO false lam p q • hwvO false lam ≠ 0 := by
  sorry

/-- **On `l_t = 0` the vector of `dchainO` has weight `λ - β`** (`osp(2M|2N)`, `β = δ_s + ε_t`,
`λ` a `β`-atypical weight with `λ_q + (N + M - 1 - q) = 0`). -/
theorem dchain_plus_weight {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus false lam p q)
    (h0 : lam q + ((N : ℂ) + (M : ℂ) - 1 - ((q : ℕ) : ℂ)) = 0) :
    HasWeightO ℂ false (shiftPlus lam p q) (dchainO false lam p q • hwvO false lam) := by
  sorry

/-- **On `l_t = 0` the vector of `dchainO` is annihilated by `n⁺`.** -/
theorem dchain_plus_primitive {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus false lam p q)
    (h0 : lam q + ((N : ℂ) + (M : ℂ) - 1 - ((q : ℕ) : ℂ)) = 0) :
    IsPrimitiveO ℂ false N M (dchainO false lam p q • hwvO false lam) := by
  sorry

/-- **On `l_t = 0` the vector of `dchainO` is a singular vector.** -/
theorem dchain_plus_singular {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus false lam p q)
    (h0 : lam q + ((N : ℂ) + (M : ℂ) - 1 - ((q : ℕ) : ℂ)) = 0) :
    IsSingularO ℂ false N M (dchainO false lam p q • hwvO false lam) := by
  sorry

/-- **On `l_t = 0` the vector of `dchainO` spans**: every vector of weight `λ - β` annihilated by
`n⁺` is a scalar multiple of it. -/
theorem dchain_plus_unique {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus false lam p q)
    (h0 : lam q + ((N : ℂ) + (M : ℂ) - 1 - ((q : ℕ) : ℂ)) = 0)
    (w : VermaO false lam) (hw : IsPrimitiveO ℂ false N M w)
    (hwt : HasWeightO ℂ false (shiftPlus lam p q) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ false N M) c
      • (dchainO false lam p q • hwvO false lam) := by
  sorry

end OddSingularVector
