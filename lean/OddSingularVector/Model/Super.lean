/-
A formal super bracket: for elements `x`, `y` of an algebra and a declared sign `ε`,

  `sbr ε x y = x * y - ε • (y * x)`.

No grading is involved: the sign is supplied by the user. The Leibniz rules and the Jacobi identity
hold as identities of the algebra once the declared signs are multiplied consistently.
-/
import Mathlib.Tactic

namespace OddSingularVector

universe u w

variable {K : Type u} [CommRing K] {A : Type w} [Ring A] [Algebra K A]

/-- The formal super bracket with declared sign `ε`. -/
def sbr (ε : K) (x y : A) : A := x * y - ε • (y * x)

theorem sbr_def (ε : K) (x y : A) : sbr ε x y = x * y - ε • (y * x) := rfl

/-- `x * y` in terms of `y * x` and the bracket. -/
theorem mul_eq_sbr (ε : K) (x y : A) : x * y = ε • (y * x) + sbr ε x y := by
  unfold sbr; abel

@[simp] theorem sbr_zero_left (ε : K) (y : A) : sbr ε (0 : A) y = 0 := by simp [sbr]

@[simp] theorem sbr_zero_right (ε : K) (x : A) : sbr ε x (0 : A) = 0 := by simp [sbr]

theorem sbr_add_left (ε : K) (x x' y : A) : sbr ε (x + x') y = sbr ε x y + sbr ε x' y := by
  simp only [sbr, add_mul, mul_add, smul_add]; abel

theorem sbr_add_right (ε : K) (x y y' : A) : sbr ε x (y + y') = sbr ε x y + sbr ε x y' := by
  simp only [sbr, add_mul, mul_add, smul_add]; abel

theorem sbr_sub_left (ε : K) (x x' y : A) : sbr ε (x - x') y = sbr ε x y - sbr ε x' y := by
  simp only [sbr, sub_mul, mul_sub, smul_sub]; abel

theorem sbr_sub_right (ε : K) (x y y' : A) : sbr ε x (y - y') = sbr ε x y - sbr ε x y' := by
  simp only [sbr, sub_mul, mul_sub, smul_sub]; abel

theorem sbr_smul_left (ε c : K) (x y : A) : sbr ε (c • x) y = c • sbr ε x y := by
  simp only [sbr, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_comm]

theorem sbr_smul_right (ε c : K) (x y : A) : sbr ε x (c • y) = c • sbr ε x y := by
  simp only [sbr, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_comm]

theorem sbr_sum_left {ι : Type*} (s : Finset ι) (ε : K) (f : ι → A) (y : A) :
    sbr ε (∑ i ∈ s, f i) y = ∑ i ∈ s, sbr ε (f i) y := by
  simp only [sbr, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, Finset.sum_sub_distrib]

theorem sbr_sum_right {ι : Type*} (s : Finset ι) (ε : K) (x : A) (f : ι → A) :
    sbr ε x (∑ i ∈ s, f i) = ∑ i ∈ s, sbr ε x (f i) := by
  simp only [sbr, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, Finset.sum_sub_distrib]

theorem sbr_ite_right (ε : K) (x y : A) (p : Prop) [Decidable p] :
    sbr ε x (if p then y else 0) = if p then sbr ε x y else 0 := by
  split_ifs <;> simp

theorem sbr_ite_left (ε : K) (x y : A) (p : Prop) [Decidable p] :
    sbr ε (if p then x else 0) y = if p then sbr ε x y else 0 := by
  split_ifs <;> simp

/-- Scalars are central. -/
theorem sbr_one_smul_one (x : A) (c : K) : sbr (1 : K) x (c • (1 : A)) = 0 := by
  simp [sbr]

/-- Leibniz rule in the second argument. -/
theorem sbr_mul_right (ε₁ ε₂ : K) (x y z : A) :
    sbr (ε₁ * ε₂) x (y * z) = sbr ε₁ x y * z + ε₁ • (y * sbr ε₂ x z) := by
  simp only [sbr, sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  abel

/-- Leibniz rule in the first argument. -/
theorem sbr_mul_left (ε₁ ε₂ : K) (x y z : A) :
    sbr (ε₁ * ε₂) (x * y) z = x * sbr ε₂ y z + ε₂ • (sbr ε₁ x z * y) := by
  simp only [sbr, sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc,
    mul_comm ε₂ ε₁]
  abel

/-- Leibniz rule in the first argument, with the sign given as a product. -/
theorem sbr_mul_left' {ε ε₁ ε₂ : K} (h : ε = ε₁ * ε₂) (x y z : A) :
    sbr ε (x * y) z = x * sbr ε₂ y z + ε₂ • (sbr ε₁ x z * y) := by
  rw [h, sbr_mul_left]

/-- Antisymmetry. -/
theorem sbr_swap (ε : K) (h : ε * ε = 1) (x y : A) : sbr ε y x = -(ε • sbr ε x y) := by
  simp only [sbr, smul_sub, smul_smul, h, one_smul]
  abel

/-- The Jacobi identity for declared signs. -/
theorem sbr_jacobi (εxy εxz εyz : K) (h : εxy * εxy = 1) (x y z : A) :
    sbr (εxz * εyz) (sbr εxy x y) z
      = sbr (εxy * εxz) x (sbr εyz y z) - εxy • sbr (εxy * εyz) y (sbr εxz x z) := by
  have h' : ∀ c : K, εxy * (εxy * c) = c := fun c => by rw [← mul_assoc, h, one_mul]
  simp only [sbr, sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, h']
  module

end OddSingularVector
