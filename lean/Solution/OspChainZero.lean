/-
Solution file for `comparator`: the statements of `Challenge/OspChainZero.lean`, proved by the
development in `OddSingularVector/` (`OSP/ChainTop.lean`, `OSP/ChainTopD.lean`,
`OSP/ChainZero.lean`).
-/
import OddSingularVector.OSP.ChainZero
import OddSingularVector.OSP.ChainTopD
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **For `osp(2M+1|2N)` and `β = δ_s + ε_t` the chain-sum vector is never zero.** -/
theorem chain_plus_ne_zero_odd {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    chainO true lam (some (true, q)) p • hwvO true lam ≠ 0 :=
  chainO_ne_zero_odd lam (q_mem_Se true true hq) hp

/-- **For `osp(2M|2N)` and `β = δ_s + ε_t` the chain-sum vector vanishes exactly on the hyperplane
`λ_q + (N + M - 1 - q) = 0`.** -/
theorem chain_plus_eq_zero_iff_even {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    chainO false lam (some (true, q)) p • hwvO false lam = 0
      ↔ lam q + ((N : ℂ) + (M : ℂ) - 1 - ((q : ℕ) : ℂ)) = 0 :=
  chainO_plus_eq_zero_iff_D lam hp hq (fun hN _ hm => wCas_top_D hN hm hq)

/-- **For `β = δ_s - ε_t` the chain-sum vector is never zero.** -/
theorem chain_minus_ne_zero {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    chainO odd lam (some (false, q)) p • hwvO odd lam ≠ 0 :=
  chainO_minus_ne_zero odd lam hp hq

/-- **For the root `β = δ_s` of `osp(2M+1|2N)` the chain-sum vector is never zero.** -/
theorem chain_zero_ne_zero {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N) (lam : Idx N M → ℂ) :
    chainO true lam none p • hwvO true lam ≠ 0 :=
  chainO_ne_zero_odd lam none_mem_Se_true hp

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
  have hne' : chainO odd lam (some (true, q)) p • hwvO odd lam ≠ 0 := by
    cases odd with
    | true => exact chainO_ne_zero_odd lam (q_mem_Se true true hq) hp
    | false =>
      rcases hne with h | h
      · exact absurd h (by decide)
      · exact fun h0 => h ((chainO_plus_eq_zero_iff_D lam hp hq
          (fun hN _ hm => wCas_top_D hN hm hq)).mp h0)
  obtain ⟨c, hc⟩ := chainO_plus_unique odd lam hp hq hlam hne' w hw hwt
  exact ⟨c, by rw [algebraMap_smul]; exact hc⟩

end OddSingularVector
