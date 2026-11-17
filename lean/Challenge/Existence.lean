/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states the existence half of Theorem 1 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

with `sorry` as proof: the Verma module `M(λ)` is not zero, and for a `β`-atypical weight `λ`,
`β = δ_s - ε_t`, the vector `S_{-β} v_λ⁺` is a singular vector of `M(λ)` (it is not zero and it is
annihilated by `n⁺`) of weight `λ - β`.

`Solution/Existence.lean` must prove the very same statements. Everything they depend on is in
`OddSingularVector/Defs/GL.lean` and Mathlib. Uniqueness is stated in `Challenge/Main.lean`.
-/
import OddSingularVector.Defs.GL
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- The Verma module is not zero: its highest weight vector is not zero. (Without this the other
statements could hold for trivial reasons.) -/
theorem hwv_ne_zero {m n : ℕ} (lam : Idx m n → ℂ) : hwv lam ≠ 0 := by
  sorry

/-- **Theorem 1, existence.** For a `β`-atypical weight `λ`, the vector `S_{-β} v_λ⁺` is a singular
vector of `M(λ)` (non-zero and annihilated by `n⁺`) of weight `λ - β`. -/
theorem theorem_1_singular {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical lam p q) :
    IsSingular ℂ m n (S lam p q • hwv lam) ∧ HasWeight ℂ (shift lam p q) (S lam p q • hwv lam) := by
  sorry

end OddSingularVector
