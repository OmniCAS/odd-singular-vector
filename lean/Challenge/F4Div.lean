/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, Theorem 8.9(b) and Proposition 8.10(c) of the paper (`paper/main.tex`,
Section 8) for `F(4)` with its distinguished Borel subalgebra and the three odd positive roots
`β = ½(δ + ε_1 ± ε_2 ± ε_3)` other than `½(δ + ε_1 - ε_2 - ε_3)` (`s 0 = true` and `s 1 = true` or
`s 2 = true`), for which the vector `W(λ) v_λ⁺` of Definition 8.6 (`WF`, `Defs/F4Formula.lean`) vanishes on
the hyperplane `(λ + ρ_{so(7)}, β̄) = 0` (`linB7`; `f4W_eq_zero_iff` of `Challenge/F4Formula.lean`):

  `W(λ) v_λ⁺ = (λ + ρ_{so(7)}, β̄) · v(λ)`,

where `v(λ) = ∑_j P_j(λ) u_j v_λ⁺` for finitely many fixed elements `u_j` of `U(n⁻)` (`UminusF`,
`Defs/F4Div.lean`) and polynomials `P_j` in `λ`; `v(λ)` is never zero, has weight `λ - β`, and on the
hyperplane `2 (λ + ρ, β) = (β, β)` it is annihilated by `n⁺`, also where `W(λ) v_λ⁺ = 0`. So, by
`f4_singular` of `Challenge/F4.lean`, `v(λ)` spans the singular vectors of weight `λ - β` at every point of
that hyperplane.

Since the `u_j` lie in `U(n⁻)`, which acts freely on `v_λ⁺`, the statement says that `W(λ) v_λ⁺`, read in
`U(n⁻)`, is the linear form `(λ + ρ_{so(7)}, β̄)` times the polynomial family `∑_j P_j(λ) u_j`. By the
Leibniz rule (not formalized) its derivative along `β` at a point where the linear form vanishes is therefore
`(β̄, β̄) v(λ) = ¾ v(λ)`, which is the last assertion of Proposition 8.10(c).

Everything the statement depends on is in `OddSingularVector/Defs/F4Div.lean`,
`OddSingularVector/Defs/F4Formula.lean`, `OddSingularVector/Defs/F4.lean`, `OddSingularVector/Defs/OSP.lean`,
`OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.F4Div
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Eval

namespace OddSingularVector

/-- **`W(λ) v_λ⁺ = (λ + ρ_{so(7)}, β̄) · v(λ)`** with `v(λ)` a polynomial family in `U(n⁻) v_λ⁺`, never zero,
of weight `λ - β`, and annihilated by `n⁺` on the hyperplane `2 (λ + ρ, β) = (β, β)`. -/
theorem f4W_div (s : SpinF) (hs : s 0 = true ∧ (s 1 = true ∨ s 2 = true)) :
    ∃ (k : ℕ) (u : Fin k → UF4 ℂ) (P : Fin k → MvPolynomial (Fin 4) ℂ),
      (∀ j, u j ∈ UminusF ℂ) ∧
      ∀ lam : Fin 4 → ℂ,
        WF ℂ lam s • hwvF lam
            = algebraMap ℂ (UF4 ℂ) (linB7 ℂ lam s)
              • ((∑ j, MvPolynomial.eval lam (P j) • u j) • hwvF lam) ∧
          (∑ j, MvPolynomial.eval lam (P j) • u j) • hwvF lam ≠ 0 ∧
          HasWeightF (shiftF lam s) ((∑ j, MvPolynomial.eval lam (P j) • u j) • hwvF lam) ∧
          (AtypicalF lam s →
            IsPrimitiveF ℂ ((∑ j, MvPolynomial.eval lam (P j) • u j) • hwvF lam)) := by
  sorry

end OddSingularVector
