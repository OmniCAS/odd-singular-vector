/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, Theorem 8.1 of the paper (`paper/main.tex`) for the exceptional
Lie superalgebra `G(3)` and the Borel subalgebra of the second row of Table 3 (simple roots
`δ + ε_3`, `ε_1`, `ε_2 - ε_1`).

The odd positive roots are `β = δ + μ`, `μ ∈ {0, ±ε_1, ±ε_2, ±ε_3}`; `β` is given by the index
`p : W7` of the basis vector of `ℂ⁷` of weight `μ`, and `λ - β` is `shiftG lam p`. The root
`β = δ` (`p = none`) is not isotropic; the hyperplane is written in the general form
`2 (λ + ρ, β) = (β, β)` (`AtypicalG`). For each of them:

* `g3_singular`: if `2 (λ + ρ, β) = (β, β)`, there is a non-zero vector of weight `λ - β`
  annihilated by `n⁺`, and every such vector is a multiple of it (Theorem 8.1 (b));
* `g3_hom`: then `Hom_g(M(λ - β), M(λ)) = ℂ`;
* `g3_off`, `g3_hom_off`: if `2 (λ + ρ, β) ≠ (β, β)`, there is no non-zero such vector
  (Theorem 8.1 (a)) and every homomorphism `M(λ - β) → M(λ)` is zero.

Everything the statements depend on is in `OddSingularVector/Defs/G3.lean`,
`OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.G3
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **On the hyperplane the singular vectors of weight `λ - β` form a line.** -/
theorem g3_singular (p : W7) (lam : Fin 3 → ℂ) (hlam : AtypicalG lam p) :
    ∃ w : VermaG lam, w ≠ 0 ∧ IsPrimitiveG ℂ w ∧ HasWeightG (shiftG lam p) w ∧
      ∀ w' : VermaG lam, IsPrimitiveG ℂ w' → HasWeightG (shiftG lam p) w' →
        ∃ c : ℂ, w' = algebraMap ℂ (UG ℂ) c • w := by
  sorry

/-- **`Hom_g(M(λ - β), M(λ)) = ℂ` on the hyperplane.** -/
theorem g3_hom (p : W7) (lam : Fin 3 → ℂ) (hlam : AtypicalG lam p) :
    ∃ f : VermaG (shiftG lam p) →ₗ[UG ℂ] VermaG lam, f ≠ 0 ∧
      ∀ g : VermaG (shiftG lam p) →ₗ[UG ℂ] VermaG lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UG ℂ) c • f x := by
  sorry

/-- Off the hyperplane there is no non-zero vector of weight `λ - β` annihilated by `n⁺`. -/
theorem g3_off (p : W7) (lam : Fin 3 → ℂ) (hlam : ¬ AtypicalG lam p) (w : VermaG lam)
    (hw : IsPrimitiveG ℂ w) (hwt : HasWeightG (shiftG lam p) w) : w = 0 := by
  sorry

/-- Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0`. -/
theorem g3_hom_off (p : W7) (lam : Fin 3 → ℂ) (hlam : ¬ AtypicalG lam p)
    (f : VermaG (shiftG lam p) →ₗ[UG ℂ] VermaG lam) : f = 0 := by
  sorry

end OddSingularVector
