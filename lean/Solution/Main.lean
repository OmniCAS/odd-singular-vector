/-
Solution file for `comparator`: the statements of `Challenge/Main.lean`, proved by the development
in `OddSingularVector/`.
-/
import OddSingularVector.Model.Unique
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Theorem 1, uniqueness.** For a `β`-atypical weight `λ`, every vector of `M(λ)` of weight
`λ - β` that is annihilated by `n⁺` is a scalar multiple of `S_{-β} v_λ⁺`. -/
theorem theorem_1_unique {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical lam p q) (w : Verma lam)
    (hw : IsPrimitive ℂ m n w) (hwt : HasWeight ℂ (shift lam p q) w) :
    ∃ c : ℂ, w = algebraMap ℂ (U ℂ m n) c • (S lam p q • hwv lam) := by
  obtain ⟨c, hc⟩ := unique_of_primitive lam hp hq hlam hw hwt
  exact ⟨c, by rw [algebraMap_smul]; exact hc⟩

/-- **Theorem 1, the space of homomorphisms.** For a `β`-atypical weight `λ`,
`Hom_g(M(λ - β), M(λ)) = ℂ`: there is a non-zero homomorphism of `U(gl(m|n))`-modules
`M(λ - β) → M(λ)`, and every homomorphism is a scalar multiple of it. -/
theorem theorem_1_hom {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical lam p q) :
    ∃ f : Verma (shift lam p q) →ₗ[U ℂ m n] Verma lam, f ≠ 0 ∧
      ∀ g : Verma (shift lam p q) →ₗ[U ℂ m n] Verma lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (U ℂ m n) c • f x := by
  obtain ⟨f, hf, h⟩ := hom_unique lam hp hq hlam
  refine ⟨f, hf, fun g => ?_⟩
  obtain ⟨c, hc⟩ := h g
  exact ⟨c, fun x => by rw [algebraMap_smul]; exact hc x⟩

end OddSingularVector
