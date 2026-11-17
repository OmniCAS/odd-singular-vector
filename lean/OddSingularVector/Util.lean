/-
Small general lemmas.
-/
import Mathlib.Tactic

namespace OddSingularVector

theorem ite_pos' {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem ite_eq_zero_of_imp {α : Type*} [Zero α] {p : Prop} [Decidable p] {x : α} (h : p → x = 0) :
    (if p then x else 0) = 0 := by
  split_ifs with hp
  · exact h hp
  · rfl

end OddSingularVector
