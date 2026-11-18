/-
All the stages of the construction of the model, for an arbitrary parity sequence.

Iterating `step` over the positions `0, 1, …, m + n - 1` gives operators `rho lam i j` on the Fock
space that satisfy the relations of the general linear Lie superalgebra with the given parities
(`rho_rel'`); the vacuum is annihilated by the `rho lam i j` with `i < j` and has weight `lam`.
-/
import OddSingularVector.Model.Induct

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {m n : ℕ} [Parity m n]

/-! ### All stages -/

/-- The operators of the stage `k` (they represent `gl` of the positions `< k`). -/
noncomputable def Rst (lam : Idx m n → K) : ℕ → Idx m n → Idx m n → Op K m n
  | 0 => fun _ _ => 0
  | k + 1 => if h : k < m + n then step lam ⟨k, h⟩ (Rst lam k) else Rst lam k

theorem stageHyp_Rst (lam : Idx m n → K) : ∀ k, k ≤ m + n → StageHyp lam k (Rst lam k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun a _ _ _ ha => absurd ha (Nat.not_lt_zero _),
      fun a _ ha => absurd ha (Nat.not_lt_zero _), fun a _ ha => absurd ha (Nat.not_lt_zero _),
      fun _ b hb => absurd hb (Nat.not_lt_zero _), fun a ha => absurd ha (Nat.not_lt_zero _),
      fun a _ ha => absurd ha (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    have h : k < m + n := by omega
    have e : Rst lam (k + 1) = step lam ⟨k, h⟩ (Rst lam k) := by simp [Rst, h]
    rw [e]
    exact stageHyp_step (κ := ⟨k, h⟩) rfl (ih (by omega))

/-- The operator representing `E_{i,j}`. -/
noncomputable def rho (lam : Idx m n → K) (i j : Idx m n) : Op K m n := Rst lam (m + n) i j

theorem stageHyp_rho (lam : Idx m n → K) : StageHyp lam (m + n) (rho lam) :=
  stageHyp_Rst lam (m + n) le_rfl

/-- The operators `rho lam i j` satisfy the relations of the general linear Lie superalgebra, with
the sign `(-1)^{|E_{i,j}||E_{k,l}|}` of the given parity sequence. -/
theorem rho_rel' (lam : Idx m n → K) (i j k l : Idx m n) :
    rho lam i j * rho lam k l - sg K (pv (i, j)) (pv (k, l)) • (rho lam k l * rho lam i j)
      = (if j = k then rho lam i l else 0)
        - sg K (pv (i, j)) (pv (k, l)) • (if l = i then rho lam k j else 0) := by
  have h := (stageHyp_rho lam).rel i j k l i.isLt j.isLt k.isLt l.isLt
  rw [Df_Mu] at h
  exact sub_eq_zero.mp h

end OddSingularVector
