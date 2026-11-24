/-
Solution file for `comparator`: the statement of `Challenge/F4Div.lean` (Theorem 8.9(b) and Proposition
8.10(c) for `F(4)`, the three odd positive roots `β = ½(δ + ε_1 ± ε_2 ± ε_3)` other than
`½(δ + ε_1 - ε_2 - ε_3)`), proved in `OddSingularVector/F4/Div*.lean`:

* `v(λ) = κ • WF_r(λ) v_λ⁺`, where `WF_r` is the certified vector of `F4/CertR*.lean` (`r = 5, 6, 7`) and
  `κ = -2, -2, 2` is the constant with `W(λ) v_λ⁺ = (κ · (λ + ρ_{so(7)}, β̄)) • WF_r(λ) v_λ⁺`
  (`WF_smul_r`, `F4/FormR*.lean`);
* the `u_j` are the words of `WF_r` in the negative generators, products in `U(F(4))`, so they lie in
  `UminusF`; the `P_j` are `κ` times their coefficients, written as polynomials in `λ` (generated from the
  definition of `WF_r`; `F4/DivR*.lean`);
* `v(λ) ≠ 0` is `WFne_r` (`F4/FormMainR*.lean`, linear independence of the words in the Verma module), its
  weight is `WF_weight_r`, and on the hyperplane `2 (λ + ρ, β) = (β, β)` it is annihilated by `n⁺` by the
  certificates `E1_WF_r`, `E2_WF_r`, `E3_WF_r`, `Es_WF_r` (`e_* WF_r = (2 (λ + ρ, β) - (β, β)) • UvF_r`,
  an identity of polynomial families, valid also where `(λ + ρ_{so(7)}, β̄) = 0`) and `primF_of_simple`.
-/
import OddSingularVector.F4.DivMain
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
            IsPrimitiveF ℂ ((∑ j, MvPolynomial.eval lam (P j) • u j) • hwvF lam)) :=
  f4W_div_F4Div s hs

end OddSingularVector
