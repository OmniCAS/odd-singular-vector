/-
The statements of `Challenge/F4.lean` over a field of characteristic zero, for every odd positive root
(`s : SpinF`), from the eight files `MainR*`.
-/
import OddSingularVector.F4.MainR0
import OddSingularVector.F4.MainR1
import OddSingularVector.F4.MainR2
import OddSingularVector.F4.MainR3
import OddSingularVector.F4.MainR4
import OddSingularVector.F4.MainR5
import OddSingularVector.F4.MainR6
import OddSingularVector.F4.MainR7

set_option linter.unusedSimpArgs false

namespace OddSingularVector

universe u

variable {K : Type u} [Field K] [CharZero K]

/-- On the hyperplane the vectors of weight `λ - β` annihilated by `n⁺` form a line. -/
theorem f4_singular_K (s : SpinF) (lam : Fin 4 → K) (hlam : AtypicalF lam s) :
    ∃ w : VermaF lam, w ≠ 0 ∧ IsPrimitiveF K w ∧ HasWeightF (shiftF lam s) w ∧
      ∀ w' : VermaF lam, IsPrimitiveF K w' → HasWeightF (shiftF lam s) w' →
        ∃ c : K, w' = c • w := by
  obtain ⟨b0, b1, b2, rfl⟩ : ∃ b0 b1 b2 : Bool, s = ![b0, b1, b2] :=
    ⟨s 0, s 1, s 2, by funext a; fin_cases a <;> rfl⟩
  cases b0 <;> cases b1 <;> cases b2
  · exact f4sing_0 lam hlam
  · exact f4sing_1 lam hlam
  · exact f4sing_2 lam hlam
  · exact f4sing_3 lam hlam
  · exact f4sing_4 lam hlam
  · exact f4sing_5 lam hlam
  · exact f4sing_6 lam hlam
  · exact f4sing_7 lam hlam

/-- Off the hyperplane there is no non-zero such vector. -/
theorem f4_off_K (s : SpinF) (lam : Fin 4 → K) (hlam : ¬ AtypicalF lam s) (w : VermaF lam)
    (hw : IsPrimitiveF K w) (hwt : HasWeightF (shiftF lam s) w) : w = 0 := by
  obtain ⟨b0, b1, b2, rfl⟩ : ∃ b0 b1 b2 : Bool, s = ![b0, b1, b2] :=
    ⟨s 0, s 1, s 2, by funext a; fin_cases a <;> rfl⟩
  cases b0 <;> cases b1 <;> cases b2
  · exact f4off_0 lam hlam w hw hwt
  · exact f4off_1 lam hlam w hw hwt
  · exact f4off_2 lam hlam w hw hwt
  · exact f4off_3 lam hlam w hw hwt
  · exact f4off_4 lam hlam w hw hwt
  · exact f4off_5 lam hlam w hw hwt
  · exact f4off_6 lam hlam w hw hwt
  · exact f4off_7 lam hlam w hw hwt

end OddSingularVector
