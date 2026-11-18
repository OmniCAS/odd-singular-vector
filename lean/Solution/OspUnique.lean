/-
Solution file for `comparator`: the statements of `Challenge/OspUnique.lean`, proved by the
development in `OddSingularVector/`.
-/
import OddSingularVector.OSP.Unique
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **Proposition 9, uniqueness.** Every vector of `M(λ)` of weight `λ - β` annihilated by `n⁺`
is a scalar multiple of `S_{-β} v_λ⁺`. -/
theorem prop_9_unique {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : Atypical lam p q) (w : VermaO odd lam)
    (hw : IsPrimitiveO ℂ odd N M w) (hwt : HasWeightO ℂ odd (shift lam p q) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ odd N M) c • (SO odd lam p q • hwvO odd lam) := by
  obtain ⟨c, hc⟩ := unique_of_primitiveO odd lam hp hq hlam hw hwt
  exact ⟨c, by rw [algebraMap_smul]; exact hc⟩

/-- **Conjecture 8 for `osp` and `β = δ_s - ε_t`** (the remark after Proposition 9). For a
`β`-atypical weight `λ`, `Hom_g(M(λ - β), M(λ)) = ℂ`: there is a non-zero homomorphism
`M(λ - β) → M(λ)`, and every homomorphism is a scalar multiple of it. -/
theorem prop_9_hom {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : Atypical lam p q) :
    ∃ f : VermaO odd (shift lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam, f ≠ 0 ∧
      ∀ g : VermaO odd (shift lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ odd N M) c • f x := by
  obtain ⟨f, hf, h⟩ := hom_uniqueO odd lam hp hq hlam
  refine ⟨f, hf, fun g => ?_⟩
  obtain ⟨c, hc⟩ := h g
  exact ⟨c, fun x => by rw [algebraMap_smul]; exact hc x⟩

end OddSingularVector
