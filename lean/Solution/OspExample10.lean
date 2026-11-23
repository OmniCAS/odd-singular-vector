/-
Solution file for `comparator`: the statements of `Challenge/OspExample10.lean` (LLW Example 10, `osp(6|2)`,
`β = δ_1 + ε_1`, with the two misprinted monomials corrected), proved in `OddSingularVector/OSP/Example10.lean`:
the chain-sum element is `-2 (λ_1 + 2)` times the vector of Example 10 and its derivative `dchainO` is `-2` times
it where `λ_1 + 2 = 0` (identities in the enveloping algebra, by a generated normal-ordering certificate,
`OSP/Example10Br.lean`), so the certified properties of the chain-sum vector and of `dchainO` carry over.
-/
import OddSingularVector.OSP.Example10
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- `S_{-β} v_λ⁺` has weight `λ - β`. -/
theorem example_10_weight (lam : Idx 1 3 → ℂ) :
    HasWeightO ℂ false (shiftPlus lam 0 1) (ex10O ℂ lam • hwvO false lam) :=
  ex10_weight lam

/-- `S_{-β} v_λ⁺` is never zero. -/
theorem example_10_ne_zero (lam : Idx 1 3 → ℂ) : ex10O ℂ lam • hwvO false lam ≠ 0 :=
  ex10_ne_zero lam

/-- **Example 10.** On the hyperplane `a = b_1 + 4`, `S_{-β} v_λ⁺` is annihilated by `n⁺`. -/
theorem example_10_primitive (lam : Idx 1 3 → ℂ) (hlam : AtypicalPlus false lam 0 1) :
    IsPrimitiveO ℂ false 1 3 (ex10O ℂ lam • hwvO false lam) :=
  ex10_primitive lam hlam

/-- On the hyperplane `S_{-β} v_λ⁺` spans the vectors of weight `λ - β` annihilated by `n⁺`. -/
theorem example_10_unique (lam : Idx 1 3 → ℂ) (hlam : AtypicalPlus false lam 0 1)
    (w : VermaO false lam) (hw : IsPrimitiveO ℂ false 1 3 w)
    (hwt : HasWeightO ℂ false (shiftPlus lam 0 1) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ false 1 3) c • (ex10O ℂ lam • hwvO false lam) :=
  ex10_unique lam hlam w hw hwt

/-- **The chain-sum vector is `-2 l_1` times the vector of Example 10**, for every `λ`
(`l_1 = b_1 + 2`). -/
theorem example_10_chain (lam : Idx 1 3 → ℂ) :
    chainO false lam (some (true, 1)) 0 • hwvO false lam
      = algebraMap ℂ (UO ℂ false 1 3) (-(2 * (lam 1 + 2))) • (ex10O ℂ lam • hwvO false lam) :=
  ex10_chain lam

end OddSingularVector
