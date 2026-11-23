/-
The statements of `Challenge/F4ii.lean` over a field of characteristic zero, for every odd positive root
of row (ii) (`s : SpinF` with `s 0 = true`, `d : Bool`), from the eight files `MainR*`.
-/
import OddSingularVector.F4ii.MainR0
import OddSingularVector.F4ii.MainR1
import OddSingularVector.F4ii.MainR2
import OddSingularVector.F4ii.MainR3
import OddSingularVector.F4ii.MainR4
import OddSingularVector.F4ii.MainR5
import OddSingularVector.F4ii.MainR6
import OddSingularVector.F4ii.MainR7

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace OddSingularVector

universe u

variable {K : Type u} [Field K] [CharZero K]

/-- On the hyperplane the vectors of weight `λ - β` annihilated by `n⁺` form a line. -/
theorem f4ii_singular_K (s : SpinF) (d : Bool) (hs : s 0 = true) (lam : Fin 4 → K)
    (hlam : AtypicalFii lam s d) :
    ∃ w : VermaFii lam, w ≠ 0 ∧ IsPrimitiveFii K w ∧ HasWeightF (shiftFii lam s d) w ∧
      ∀ w' : VermaFii lam, IsPrimitiveFii K w' → HasWeightF (shiftFii lam s d) w' →
        ∃ c : K, w' = c • w := by
  obtain ⟨b0, b1, b2, rfl⟩ : ∃ b0 b1 b2 : Bool, s = ![b0, b1, b2] :=
    ⟨s 0, s 1, s 2, spinF_eta s⟩
  cases b0
  · simp at hs
  cases b1 <;> cases b2 <;> cases d
  · exact f4iising_0 lam hlam
  · exact f4iising_1 lam hlam
  · exact f4iising_2 lam hlam
  · exact f4iising_3 lam hlam
  · exact f4iising_4 lam hlam
  · exact f4iising_5 lam hlam
  · exact f4iising_6 lam hlam
  · exact f4iising_7 lam hlam

/-- Off the hyperplane there is no non-zero such vector. -/
theorem f4ii_off_K (s : SpinF) (d : Bool) (hs : s 0 = true) (lam : Fin 4 → K)
    (hlam : ¬ AtypicalFii lam s d) (w : VermaFii lam) (hw : IsPrimitiveFii K w)
    (hwt : HasWeightF (shiftFii lam s d) w) : w = 0 := by
  obtain ⟨b0, b1, b2, rfl⟩ : ∃ b0 b1 b2 : Bool, s = ![b0, b1, b2] :=
    ⟨s 0, s 1, s 2, spinF_eta s⟩
  cases b0
  · simp at hs
  cases b1 <;> cases b2 <;> cases d
  · exact f4iioff_0 lam hlam w hw hwt
  · exact f4iioff_1 lam hlam w hw hwt
  · exact f4iioff_2 lam hlam w hw hwt
  · exact f4iioff_3 lam hlam w hw hwt
  · exact f4iioff_4 lam hlam w hw hwt
  · exact f4iioff_5 lam hlam w hw hwt
  · exact f4iioff_6 lam hlam w hw hwt
  · exact f4iioff_7 lam hlam w hw hwt

end OddSingularVector
