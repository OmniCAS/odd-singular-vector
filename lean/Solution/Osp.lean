/-
Solution file for `comparator`: the statements of `Challenge/Osp.lean`, proved by the development
in `OddSingularVector/`.
-/
import OddSingularVector.OSP.Prop9
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Proposition 9, the vector is annihilated by `n⁺`.**
Let `β = δ_s - ε_t` be given by the positions `p < N ≤ q` (`s = N - p`, `t = q - N + 1`), and let
`λ` be `β`-atypical. Then every positive root vector of `osp` annihilates `S_{-β} v_λ⁺`. -/
theorem prop_9_primitive {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : Atypical lam p q) :
    IsPrimitiveO ℂ odd N M (SO odd lam p q • hwvO odd lam) :=
  isPrimitiveO_SO_smul odd hp hq hlam (isPrimitiveO_hwvO odd lam) (hasWeightO_hwvO odd lam)

/-- **Proposition 9, the weight.** `S_{-β} v_λ⁺` has weight `λ - β` (for every weight `λ`). -/
theorem prop_9_weight {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    HasWeightO ℂ odd (shift lam p q) (SO odd lam p q • hwvO odd lam) :=
  hasWeightO_SO_smul odd hp hq (hasWeightO_hwvO odd lam)

end OddSingularVector
