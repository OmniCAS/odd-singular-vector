/-
The statements of `Challenge/G3.lean` over a field of characteristic zero, for every odd positive root
(`p : W7`), from the seven files `MainR*`.
-/
import OddSingularVector.G3.MainR0
import OddSingularVector.G3.MainR1
import OddSingularVector.G3.MainR2
import OddSingularVector.G3.MainR3
import OddSingularVector.G3.MainR4
import OddSingularVector.G3.MainR5
import OddSingularVector.G3.MainR6

set_option linter.unusedSimpArgs false

namespace OddSingularVector

universe u

variable {K : Type u} [Field K] [CharZero K]

/-- On the hyperplane the vectors of weight `λ - β` annihilated by `n⁺` form a line. -/
theorem g3_singular_K (p : W7) (lam : Fin 3 → K) (hlam : AtypicalG lam p) :
    ∃ w : VermaG lam, w ≠ 0 ∧ IsPrimitiveG K w ∧ HasWeightG (shiftG lam p) w ∧
      ∀ w' : VermaG lam, IsPrimitiveG K w' → HasWeightG (shiftG lam p) w' →
        ∃ c : K, w' = c • w := by
  rcases p with _ | ⟨_ | _, a⟩
  · exact g3sing_6 lam hlam
  · obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    · exact g3sing_0 lam hlam
    · exact g3sing_1 lam hlam
    · exact g3sing_2 lam hlam
  · obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    · exact g3sing_3 lam hlam
    · exact g3sing_4 lam hlam
    · exact g3sing_5 lam hlam

/-- Off the hyperplane there is no non-zero such vector. -/
theorem g3_off_K (p : W7) (lam : Fin 3 → K) (hlam : ¬ AtypicalG lam p) (w : VermaG lam)
    (hw : IsPrimitiveG K w) (hwt : HasWeightG (shiftG lam p) w) : w = 0 := by
  rcases p with _ | ⟨_ | _, a⟩
  · exact g3off_6 lam hlam w hw hwt
  · obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    · exact g3off_0 lam hlam w hw hwt
    · exact g3off_1 lam hlam w hw hwt
    · exact g3off_2 lam hlam w hw hwt
  · obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    · exact g3off_3 lam hlam w hw hwt
    · exact g3off_4 lam hlam w hw hwt
    · exact g3off_5 lam hlam w hw hwt

end OddSingularVector
