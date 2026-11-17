/-
The defect of a linear map with respect to the formal super bracket, and its behaviour under
bracketing.

For a linear map `P : B → A` between algebras and a declared sign `ε`,

  `Df P ε X Y = ⟦P X, P Y⟧_ε - P ⟦X, Y⟧_ε`

measures the failure of `P` to respect the bracket of `X` and `Y`. If the defects of `X`, of `Y`
and of `⟦X, Y⟧` against a third element `F` vanish, then the bracket of `Df P s X Y` with `P F` is a
combination of defects (`Df_closure`). The proof is the Jacobi identity, used once in `A` and once
in `B`.
-/
import OddSingularVector.Model.Super

namespace OddSingularVector

universe u w w'

variable {K : Type u} [CommRing K] {B : Type w'} [Ring B] [Algebra K B]
  {A : Type w} [Ring A] [Algebra K A]

/-- The defect of `P` on the pair `(X, Y)` for the declared sign `ε`. -/
def Df (P : B →ₗ[K] A) (ε : K) (X Y : B) : A := sbr ε (P X) (P Y) - P (sbr ε X Y)

variable (P : B →ₗ[K] A) (ε : K)

@[simp] theorem Df_zero_right (X : B) : Df P ε X 0 = 0 := by simp [Df]

@[simp] theorem Df_zero_left (Y : B) : Df P ε 0 Y = 0 := by simp [Df]

theorem Df_sub_right (X Y Y' : B) : Df P ε X (Y - Y') = Df P ε X Y - Df P ε X Y' := by
  simp only [Df, map_sub, sbr_sub_right]; abel

theorem Df_sub_left (X X' Y : B) : Df P ε (X - X') Y = Df P ε X Y - Df P ε X' Y := by
  simp only [Df, map_sub, sbr_sub_left]; abel

theorem Df_smul_right (c : K) (X Y : B) : Df P ε X (c • Y) = c • Df P ε X Y := by
  simp only [Df, map_smul, sbr_smul_right, smul_sub]

theorem Df_smul_left (c : K) (X Y : B) : Df P ε (c • X) Y = c • Df P ε X Y := by
  simp only [Df, map_smul, sbr_smul_left, smul_sub]

theorem Df_ite_right (X Y : B) (p : Prop) [Decidable p] :
    Df P ε X (if p then Y else 0) = if p then Df P ε X Y else 0 := by
  split_ifs <;> simp

theorem Df_ite_left (X Y : B) (p : Prop) [Decidable p] :
    Df P ε (if p then X else 0) Y = if p then Df P ε X Y else 0 := by
  split_ifs <;> simp

/-- Antisymmetry of the defect. -/
theorem Df_swap (h : ε * ε = 1) (X Y : B) : Df P ε Y X = -(ε • Df P ε X Y) := by
  simp only [Df, sbr_swap ε h (P X) (P Y), sbr_swap ε h X Y, map_neg, map_smul, smul_sub]
  abel

/-- The bracket of a defect with `P F` is a combination of defects. -/
theorem Df_closure (s s₁ s₂ : K) (hs : s * s = 1) (X Y F : B)
    (h1 : Df P s₁ Y F = 0) (h2 : Df P s₂ X F = 0) (h3 : Df P (s₂ * s₁) (sbr s X Y) F = 0) :
    sbr (s₂ * s₁) (Df P s X Y) (P F)
      = Df P (s * s₂) X (sbr s₁ Y F) - s • Df P (s * s₁) Y (sbr s₂ X F) := by
  have e1 : sbr s₁ (P Y) (P F) = P (sbr s₁ Y F) := sub_eq_zero.mp h1
  have e2 : sbr s₂ (P X) (P F) = P (sbr s₂ X F) := sub_eq_zero.mp h2
  have e3 : sbr (s₂ * s₁) (P (sbr s X Y)) (P F) = P (sbr (s₂ * s₁) (sbr s X Y) F) :=
    sub_eq_zero.mp h3
  unfold Df
  rw [sbr_sub_left, sbr_jacobi s s₂ s₁ hs (P X) (P Y) (P F), e1, e2, e3,
    sbr_jacobi s s₂ s₁ hs X Y F, map_sub, map_smul, smul_sub]
  abel

end OddSingularVector
