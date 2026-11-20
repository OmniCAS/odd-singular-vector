/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, Theorem 8.1 of the paper (`paper/main.tex`) for the exceptional
Lie superalgebra `F(4)` and its distinguished Borel subalgebra, row (i) of Table 3 (simple roots
`½(δ - ε_1 - ε_2 - ε_3)`, `ε_1 - ε_2`, `ε_2 - ε_3`, `ε_3`).

The odd positive roots are `β = ½(δ ± ε_1 ± ε_2 ± ε_3)`; `β` is given by the basis vector
`s : SpinF` of the spin module of weight `½(±ε_1 ± ε_2 ± ε_3)` (`s a = true` for the signs `+`), and
`λ - β` is `shiftF lam s`. All eight are isotropic; the hyperplane is written, as for `G(3)`, in the
general form `2 (λ + ρ, β) = (β, β)` (`AtypicalF`). For each of them:

* `f4_singular`: if `2 (λ + ρ, β) = (β, β)`, there is a non-zero vector of weight `λ - β`
  annihilated by `n⁺`, and every such vector is a multiple of it (Theorem 8.1 (b));
* `f4_hom`: then `Hom_g(M(λ - β), M(λ)) = ℂ`;
* `f4_off`, `f4_hom_off`: if `2 (λ + ρ, β) ≠ (β, β)`, there is no non-zero such vector
  (Theorem 8.1 (a)) and every homomorphism `M(λ - β) → M(λ)` is zero.

Everything the statements depend on is in `OddSingularVector/Defs/F4.lean`,
`OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.F4
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **On the hyperplane the singular vectors of weight `λ - β` form a line.** -/
theorem f4_singular (s : SpinF) (lam : Fin 4 → ℂ) (hlam : AtypicalF lam s) :
    ∃ w : VermaF lam, w ≠ 0 ∧ IsPrimitiveF ℂ w ∧ HasWeightF (shiftF lam s) w ∧
      ∀ w' : VermaF lam, IsPrimitiveF ℂ w' → HasWeightF (shiftF lam s) w' →
        ∃ c : ℂ, w' = algebraMap ℂ (UF4 ℂ) c • w := by
  sorry

/-- **`Hom_g(M(λ - β), M(λ)) = ℂ` on the hyperplane.** -/
theorem f4_hom (s : SpinF) (lam : Fin 4 → ℂ) (hlam : AtypicalF lam s) :
    ∃ f : VermaF (shiftF lam s) →ₗ[UF4 ℂ] VermaF lam, f ≠ 0 ∧
      ∀ g : VermaF (shiftF lam s) →ₗ[UF4 ℂ] VermaF lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UF4 ℂ) c • f x := by
  sorry

/-- Off the hyperplane there is no non-zero vector of weight `λ - β` annihilated by `n⁺`. -/
theorem f4_off (s : SpinF) (lam : Fin 4 → ℂ) (hlam : ¬ AtypicalF lam s) (w : VermaF lam)
    (hw : IsPrimitiveF ℂ w) (hwt : HasWeightF (shiftF lam s) w) : w = 0 := by
  sorry

/-- Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0`. -/
theorem f4_hom_off (s : SpinF) (lam : Fin 4 → ℂ) (hlam : ¬ AtypicalF lam s)
    (f : VermaF (shiftF lam s) →ₗ[UF4 ℂ] VermaF lam) : f = 0 := by
  sorry

end OddSingularVector
