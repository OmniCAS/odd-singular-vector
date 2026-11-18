/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states a part of Proposition 9 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

with `sorry` as proof: for `g = osp(2M|2N)` (`odd = false`) or `osp(2M+1|2N)` (`odd = true`), an
odd root `β = δ_s - ε_t` and a `β`-atypical weight `λ`, the vector `S_{-β} v_λ⁺` of the Verma
module `M(λ)` is annihilated by `n⁺` and has weight `λ - β`. Here `S_{-β}` is the formula (7) of
the paper for `gl`, with the matrix units replaced by the root vectors of `osp`.

`Solution/Osp.lean` must prove the very same statements. Everything they depend on is in
`OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean` and Mathlib. That the vector is
not zero is stated in `Challenge/OspExistence.lean`, and that it is unique up to a scalar in
`Challenge/OspUnique.lean`.
-/
import OddSingularVector.Defs.OSP
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Proposition 9, the vector is annihilated by `n⁺`.**
Let `β = δ_s - ε_t` be given by the positions `p < N ≤ q` (`s = N - p`, `t = q - N + 1`), and let
`λ` be `β`-atypical. Then every positive root vector of `osp` annihilates `S_{-β} v_λ⁺`. -/
theorem prop_9_primitive {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : Atypical lam p q) :
    IsPrimitiveO ℂ odd N M (SO odd lam p q • hwvO odd lam) := by
  sorry

/-- **Proposition 9, the weight.** `S_{-β} v_λ⁺` has weight `λ - β` (for every weight `λ`). -/
theorem prop_9_weight {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    HasWeightO ℂ odd (shift lam p q) (SO odd lam p q • hwvO odd lam) := by
  sorry

end OddSingularVector
