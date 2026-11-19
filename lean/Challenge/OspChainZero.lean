/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, where the chain-sum vector of `Challenge/OspChain.lean` vanishes,
and that it spans the singular vectors. The setting is that of `Challenge/OspChain.lean`: the
ortho-symplectic Lie superalgebras `osp(2M|2N)` (`odd = false`) and `osp(2M+1|2N)` (`odd = true`)
with the Borel subalgebra of Section 2.4 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

and the element `chainO odd lam i₀ p` of `OddSingularVector/Defs/OSPChain.lean`. The positions are
`p < N ≤ q`, with `s = N - p`, `t = q - N + 1`. For every weight `λ` (no atypicality is assumed in
the first four statements):

* `chain_plus_ne_zero_odd`: for `osp(2M+1|2N)` and `β = δ_s + ε_t` the vector is not zero;
* `chain_plus_eq_zero_iff_even`: for `osp(2M|2N)` and `β = δ_s + ε_t` the vector is zero exactly
  when `λ_q + (N + M - 1 - q) = 0`, that is `l_t = (λ + ρ)(ε_t) = 0` for the half sum `ρ` of the
  positive roots of `so(2M)`;
* `chain_minus_ne_zero`: for `β = δ_s - ε_t` (the two series) the vector is not zero;
* `chain_zero_ne_zero`: for the root `β = δ_s` of `osp(2M+1|2N)` the vector is not zero;
* `chain_plus_unique`: for `β = δ_s + ε_t` and a `β`-atypical weight at which the vector is not
  zero, every vector of weight `λ - β` annihilated by `n⁺` is a scalar multiple of it.

`Solution/OspChainZero.lean` must prove the very same statements. Everything they depend on is in
`OddSingularVector/Defs/OSPChain.lean`, `OddSingularVector/Defs/OSP.lean`,
`OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.OSPChain
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **For `osp(2M+1|2N)` and `β = δ_s + ε_t` the chain-sum vector is never zero.** -/
theorem chain_plus_ne_zero_odd {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    chainO true lam (some (true, q)) p • hwvO true lam ≠ 0 := by
  sorry

/-- **For `osp(2M|2N)` and `β = δ_s + ε_t` the chain-sum vector vanishes exactly on the hyperplane
`λ_q + (N + M - 1 - q) = 0`.** -/
theorem chain_plus_eq_zero_iff_even {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    chainO false lam (some (true, q)) p • hwvO false lam = 0
      ↔ lam q + ((N : ℂ) + (M : ℂ) - 1 - ((q : ℕ) : ℂ)) = 0 := by
  sorry

/-- **For `β = δ_s - ε_t` the chain-sum vector is never zero.** -/
theorem chain_minus_ne_zero {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    chainO odd lam (some (false, q)) p • hwvO odd lam ≠ 0 := by
  sorry

/-- **For the root `β = δ_s` of `osp(2M+1|2N)` the chain-sum vector is never zero.** -/
theorem chain_zero_ne_zero {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N) (lam : Idx N M → ℂ) :
    chainO true lam none p • hwvO true lam ≠ 0 := by
  sorry

/-- **The chain-sum vector for `β = δ_s + ε_t` spans.** For a `β`-atypical weight `λ`, and
`λ_q + (N + M - 1 - q) ≠ 0` in the case of `osp(2M|2N)`, every vector of weight `λ - β` annihilated
by `n⁺` is a scalar multiple of the chain-sum vector. -/
theorem chain_plus_unique {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus odd lam p q)
    (hne : odd = true ∨ lam q + ((N : ℂ) + (M : ℂ) - 1 - ((q : ℕ) : ℂ)) ≠ 0)
    (w : VermaO odd lam) (hw : IsPrimitiveO ℂ odd N M w)
    (hwt : HasWeightO ℂ odd (shiftPlus lam p q) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ odd N M) c
      • (chainO odd lam (some (true, q)) p • hwvO odd lam) := by
  sorry

end OddSingularVector
