/-
The statement of `Challenge/F4Div.lean`: the three roots `V s false` with `s 0 = true` and `s 1 = true` or
`s 2 = true` (indices 5, 6, 7), from `divF4Div5`, `divF4Div6` and `divF4Div7` (`DivR*.lean`).
-/
import OddSingularVector.F4.DivR5
import OddSingularVector.F4.DivR6
import OddSingularVector.F4.DivR7

namespace OddSingularVector

theorem f4W_div_F4Div (s : SpinF) (hs : s 0 = true ∧ (s 1 = true ∨ s 2 = true)) :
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
  obtain ⟨b0, b1, b2, rfl⟩ : ∃ b0 b1 b2 : Bool, s = ![b0, b1, b2] :=
    ⟨s 0, s 1, s 2, spinF_eta s⟩
  cases b0 <;> cases b1 <;> cases b2
  · exact absurd hs (by decide)
  · exact absurd hs (by decide)
  · exact absurd hs (by decide)
  · exact absurd hs (by decide)
  · exact absurd hs (by decide)
  · exact divF4Div5
  · exact divF4Div6
  · exact divF4Div7

end OddSingularVector
