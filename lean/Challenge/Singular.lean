/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states the first half of Theorem 1 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

with `sorry` as proof: for a `β`-atypical weight `λ`, `β = δ_s - ε_t`, the vector `S_{-β} v_λ⁺` of
the Verma module `M(λ)` is annihilated by `n⁺` and has weight `λ - β`.

`Solution/Singular.lean` must prove the very same statement. Everything it depends on is in
`OddSingularVector/Defs/GL.lean` and Mathlib. That the vector is not zero is stated in
`Challenge/Existence.lean`, and that it is unique up to a scalar in `Challenge/Main.lean`.
-/
import OddSingularVector.Defs.GL
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Theorem 1 of the paper, the vector is annihilated by `n⁺`.**
Let `β = δ_s - ε_t` be the odd positive root given by the positions `p < m ≤ q`, and let `λ` be
`β`-atypical. Then `E_{i,j} S_{-β} v_λ⁺ = 0` for all `i < j`. -/
theorem primitive_S_smul_hwv {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical lam p q) :
    IsPrimitive ℂ m n (S lam p q • hwv lam) := by
  sorry

/-- **Theorem 1 of the paper, the weight.** The vector `S_{-β} v_λ⁺` has weight `λ - β`.
(This holds for every weight `λ`.) -/
theorem hasWeight_S_smul_hwv {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) :
    HasWeight ℂ (shift lam p q) (S lam p q • hwv lam) := by
  sorry

end OddSingularVector
