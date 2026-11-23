/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, Example 10 of
  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,
with the two misprinted monomials corrected (`ex10O`, `Defs/OSPExample10.lean`): for `osp(6|2)` and
`β = δ_1 + ε_1`, the vector `S_{-β} v_λ⁺` has weight `λ - β` and is never zero; on the hyperplane
`a = b_1 + 4` (`(λ + ρ, β) = 0`) it is annihilated by `n⁺` and spans the vectors of weight `λ - β`
annihilated by `n⁺` ("the unique singular vector up to a scalar").

It also states how this vector is related to the chain-sum vector of `Challenge/OspChain.lean`
(`chainO`, `Defs/OSPChain.lean`): for every `λ`, the chain-sum vector is `-2 l_1` times it, with
`l_1 = (λ + ρ_{so(6)})(ε_1) = b_1 + 2` (`example_10_chain`). So the corrected vector of Example 10 is the
chain-sum vector divided by `-2 l_1`.

Everything the statements depend on is in `OddSingularVector/Defs/OSPExample10.lean`,
`OddSingularVector/Defs/OSPChain.lean`, `OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean`
and Mathlib.
-/
import OddSingularVector.Defs.OSPExample10
import OddSingularVector.Defs.OSPChain
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- `S_{-β} v_λ⁺` has weight `λ - β`. -/
theorem example_10_weight (lam : Idx 1 3 → ℂ) :
    HasWeightO ℂ false (shiftPlus lam 0 1) (ex10O ℂ lam • hwvO false lam) := by
  sorry

/-- `S_{-β} v_λ⁺` is never zero. -/
theorem example_10_ne_zero (lam : Idx 1 3 → ℂ) : ex10O ℂ lam • hwvO false lam ≠ 0 := by
  sorry

/-- **Example 10.** On the hyperplane `a = b_1 + 4`, `S_{-β} v_λ⁺` is annihilated by `n⁺`. -/
theorem example_10_primitive (lam : Idx 1 3 → ℂ) (hlam : AtypicalPlus false lam 0 1) :
    IsPrimitiveO ℂ false 1 3 (ex10O ℂ lam • hwvO false lam) := by
  sorry

/-- On the hyperplane `S_{-β} v_λ⁺` spans the vectors of weight `λ - β` annihilated by `n⁺`. -/
theorem example_10_unique (lam : Idx 1 3 → ℂ) (hlam : AtypicalPlus false lam 0 1)
    (w : VermaO false lam) (hw : IsPrimitiveO ℂ false 1 3 w)
    (hwt : HasWeightO ℂ false (shiftPlus lam 0 1) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ false 1 3) c • (ex10O ℂ lam • hwvO false lam) := by
  sorry

/-- **The chain-sum vector is `-2 l_1` times the vector of Example 10**, for every `λ`
(`l_1 = b_1 + 2`). -/
theorem example_10_chain (lam : Idx 1 3 → ℂ) :
    chainO false lam (some (true, 1)) 0 • hwvO false lam
      = algebraMap ℂ (UO ℂ false 1 3) (-(2 * (lam 1 + 2))) • (ex10O ℂ lam • hwvO false lam) := by
  sorry

end OddSingularVector
