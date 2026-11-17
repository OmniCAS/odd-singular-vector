/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states Theorem 1 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683,

with `sorry` as proof. `Solution/Main.lean` must prove the very same statements. Everything they
depend on is in `OddSingularVector/Defs/GL.lean` and Mathlib.

Theorem 1 of the paper: let `β = δ_s - ε_t` and let `λ` be a `β`-atypical weight. Then
`S_{-β} v_λ⁺` is the unique (up to a non-zero scalar multiple) singular vector in `M(λ)` of weight
`λ - β`; in particular `Hom_g(M(λ - β), M(λ)) = ℂ`.

STATUS: stated, not proved. No `Solution/Main.lean` exists yet.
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

/-- **Theorem 1, uniqueness.** For a `β`-atypical weight `λ`, every vector of `M(λ)` of weight
`λ - β` that is annihilated by `n⁺` is a scalar multiple of `S_{-β} v_λ⁺`. -/
theorem theorem_1_unique {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical lam p q) (w : Verma lam)
    (hw : IsPrimitive ℂ m n w) (hwt : HasWeight ℂ (shift lam p q) w) :
    ∃ c : ℂ, w = algebraMap ℂ (U ℂ m n) c • (S lam p q • hwv lam) := by
  sorry

/-- **Theorem 1, the space of homomorphisms.** For a `β`-atypical weight `λ`,
`Hom_g(M(λ - β), M(λ)) = ℂ`: there is a non-zero homomorphism of `U(gl(m|n))`-modules
`M(λ - β) → M(λ)`, and every homomorphism is a scalar multiple of it. -/
theorem theorem_1_hom {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical lam p q) :
    ∃ f : Verma (shift lam p q) →ₗ[U ℂ m n] Verma lam, f ≠ 0 ∧
      ∀ g : Verma (shift lam p q) →ₗ[U ℂ m n] Verma lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (U ℂ m n) c • f x := by
  sorry

end OddSingularVector
