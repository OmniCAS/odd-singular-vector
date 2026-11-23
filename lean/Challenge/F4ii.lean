/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, Theorem 8.1 of the paper (`paper/main.tex`) for `F(4)` and the Borel
subalgebra of row (ii) of Table 3 (simple roots `½(ε_1 - ε_2 - ε_3 - δ)`, `δ`, `ε_2 - ε_3`, `ε_3`). The odd
positive roots are the eight `β = ½(ε_1 ± ε_2 ± ε_3 ± δ)`, given by `(s, d)` with `s 0 = true`
(`rootFii s d`); `λ - β` is `shiftFii lam s d`. For each of them, as in `Challenge/F4.lean`:

* `f4ii_singular`: on the hyperplane `2 (λ + ρ, β) = (β, β)` there is a non-zero vector of weight `λ - β`
  annihilated by `n⁺`, and every such vector is a multiple of it;
* `f4ii_hom`: then `Hom_g(M(λ - β), M(λ)) = ℂ`;
* `f4ii_off`, `f4ii_hom_off`: off the hyperplane there is no such vector and `Hom = 0`.

Everything the statements depend on is in `OddSingularVector/Defs/F4ii.lean`,
`OddSingularVector/Defs/F4.lean`, `OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean` and
Mathlib.
-/
import OddSingularVector.Defs.F4ii
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **On the hyperplane the singular vectors of weight `λ - β` form a line.** -/
theorem f4ii_singular (s : SpinF) (d : Bool) (hs : s 0 = true) (lam : Fin 4 → ℂ)
    (hlam : AtypicalFii lam s d) :
    ∃ w : VermaFii lam, w ≠ 0 ∧ IsPrimitiveFii ℂ w ∧ HasWeightF (shiftFii lam s d) w ∧
      ∀ w' : VermaFii lam, IsPrimitiveFii ℂ w' → HasWeightF (shiftFii lam s d) w' →
        ∃ c : ℂ, w' = algebraMap ℂ (UF4 ℂ) c • w := by
  sorry

/-- **`Hom_g(M(λ - β), M(λ)) = ℂ` on the hyperplane.** -/
theorem f4ii_hom (s : SpinF) (d : Bool) (hs : s 0 = true) (lam : Fin 4 → ℂ)
    (hlam : AtypicalFii lam s d) :
    ∃ f : VermaFii (shiftFii lam s d) →ₗ[UF4 ℂ] VermaFii lam, f ≠ 0 ∧
      ∀ g : VermaFii (shiftFii lam s d) →ₗ[UF4 ℂ] VermaFii lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UF4 ℂ) c • f x := by
  sorry

/-- Off the hyperplane there is no non-zero vector of weight `λ - β` annihilated by `n⁺`. -/
theorem f4ii_off (s : SpinF) (d : Bool) (hs : s 0 = true) (lam : Fin 4 → ℂ)
    (hlam : ¬ AtypicalFii lam s d) (w : VermaFii lam) (hw : IsPrimitiveFii ℂ w)
    (hwt : HasWeightF (shiftFii lam s d) w) : w = 0 := by
  sorry

/-- Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0`. -/
theorem f4ii_hom_off (s : SpinF) (d : Bool) (hs : s 0 = true) (lam : Fin 4 → ℂ)
    (hlam : ¬ AtypicalFii lam s d) (f : VermaFii (shiftFii lam s d) →ₗ[UF4 ℂ] VermaFii lam) :
    f = 0 := by
  sorry

end OddSingularVector
