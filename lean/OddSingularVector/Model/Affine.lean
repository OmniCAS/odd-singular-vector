/-
The operators of the model depend affinely on the weight.

A family of operators `f τ` (`τ` a scalar) is affine when `f τ = A + τ • B` for two fixed operators
`A`, `B` (`IsAff`). One step of the construction keeps this property (`step_isAff`): each of the
operators `step lam κ r a b` is

  `r a b ∓ y d`,   `y`,   `lam κ + ∑ y d`,   `∑ (r a c ∓ y d) d ∓ lam κ d`   or   `0`,

and all of these are affine in the pair (`lam`, `r`). By induction on the stage, the operators
`rho lam i j` of the model are affine in the weight (`rho_affine`), and so is the operator
`Theta lam X` of a matrix `X` in the model of `osp` (`Theta_affine`), because the weight `LamV lam`
of the model of `gl(V)` is linear in `lam`.
-/
import OddSingularVector.OSP.Model

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {m n : ℕ} [Parity m n]

/-! ### Affine families of operators -/

/-- A family of operators that depends affinely on the parameter: `f τ = A + τ • B`. -/
def IsAff (f : K → Op K m n) : Prop := ∃ A B : Op K m n, ∀ τ : K, f τ = A + τ • B

theorem isAff_const (T : Op K m n) : IsAff (fun _ : K => T) :=
  ⟨T, 0, fun τ => by rw [smul_zero, add_zero]⟩

theorem IsAff.add {f g : K → Op K m n} (hf : IsAff f) (hg : IsAff g) :
    IsAff (fun τ => f τ + g τ) := by
  obtain ⟨A, B, h⟩ := hf
  obtain ⟨A', B', h'⟩ := hg
  refine ⟨A + A', B + B', fun τ => ?_⟩
  show f τ + g τ = A + A' + τ • (B + B')
  rw [h, h', smul_add]
  abel

theorem IsAff.sub {f g : K → Op K m n} (hf : IsAff f) (hg : IsAff g) :
    IsAff (fun τ => f τ - g τ) := by
  obtain ⟨A, B, h⟩ := hf
  obtain ⟨A', B', h'⟩ := hg
  refine ⟨A - A', B - B', fun τ => ?_⟩
  show f τ - g τ = A - A' + τ • (B - B')
  rw [h, h', smul_sub]
  abel

theorem IsAff.mul_right {f : K → Op K m n} (hf : IsAff f) (T : Op K m n) :
    IsAff (fun τ => f τ * T) := by
  obtain ⟨A, B, h⟩ := hf
  refine ⟨A * T, B * T, fun τ => ?_⟩
  show f τ * T = A * T + τ • (B * T)
  rw [h, add_mul, smul_mul_assoc]

theorem isAff_sum {ι : Type*} (s : Finset ι) (f : ι → K → Op K m n)
    (h : ∀ c ∈ s, IsAff (f c)) : IsAff (fun τ => ∑ c ∈ s, f c τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : (fun τ : K => ∑ c ∈ (∅ : Finset ι), f c τ) = fun _ => (0 : Op K m n) :=
      funext fun τ => Finset.sum_empty
    rw [e]
    exact isAff_const 0
  | insert a s ha ih =>
    have e : (fun τ : K => ∑ c ∈ insert a s, f c τ) = fun τ => f a τ + ∑ c ∈ s, f c τ :=
      funext fun τ => Finset.sum_insert ha
    rw [e]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

/-- `τ ↦ (c * (a + τ * b)) • T` is affine. -/
theorem isAff_smul (c a b : K) (T : Op K m n) :
    IsAff (fun τ : K => (c * (a + τ * b)) • T) := by
  refine ⟨(c * a) • T, (c * b) • T, fun τ => ?_⟩
  show (c * (a + τ * b)) • T = (c * a) • T + τ • (c * b) • T
  rw [mul_add, add_smul, mul_left_comm, mul_smul τ]

/-! ### One step -/

/-- One step of the construction keeps affine families affine. -/
theorem step_isAff (lam bet : Idx m n → K) (κ : Idx m n)
    (r : K → Idx m n → Idx m n → Op K m n) (hr : ∀ a b, IsAff (fun τ => r τ a b))
    (a b : Idx m n) :
    IsAff (fun τ : K => step (fun c => lam c + τ * bet c) κ (r τ) a b) := by
  have hLL : ∀ a b, a < κ → b < κ →
      IsAff (fun τ : K => step (fun c => lam c + τ * bet c) κ (r τ) a b) := by
    intro a b ha hb
    have e : (fun τ : K => step (fun c => lam c + τ * bet c) κ (r τ) a b)
        = fun τ => r τ a b - sg K (pv (a, b)) (pv (κ, a)) • (y (κ, b) * d (κ, a)) :=
      funext fun τ => step_LL ha hb
    rw [e]
    exact (hr a b).sub (isAff_const _)
  rcases lt_trichotomy a κ with ha | ha | ha
  · rcases lt_trichotomy b κ with hb | hb | hb
    · exact hLL a b ha hb
    · subst hb
      have e : (fun τ : K => step (fun c => lam c + τ * bet c) b (r τ) a b)
          = fun τ => ∑ c ∈ Iio b, step (fun c => lam c + τ * bet c) b (r τ) a c * d (b, c)
              - (sg K (pv (b, a)) (pv (b, a)) * (lam b + τ * bet b)) • d (b, a) :=
        funext fun τ => step_col ha
      rw [e]
      exact (isAff_sum _ _ fun c hc => (hLL a c ha (mem_Iio.mp hc)).mul_right _).sub
        (isAff_smul _ _ _ _)
    · have e : (fun τ : K => step (fun c => lam c + τ * bet c) κ (r τ) a b)
          = fun _ => (0 : Op K m n) := funext fun τ => step_of_lt_right hb
      rw [e]
      exact isAff_const 0
  · subst ha
    rcases lt_trichotomy b a with hb | hb | hb
    · have e : (fun τ : K => step (fun c => lam c + τ * bet c) a (r τ) a b)
          = fun _ => (y (a, b) : Op K m n) := funext fun τ => step_row hb
      rw [e]
      exact isAff_const _
    · subst hb
      have e : (fun τ : K => step (fun c => lam c + τ * bet c) b (r τ) b b)
          = fun τ => (1 * (lam b + τ * bet b)) • (1 : Op K m n)
              + ∑ c ∈ Iio b, y (b, c) * d (b, c) :=
        funext fun τ => by rw [one_mul]; exact step_diag
      rw [e]
      exact (isAff_smul _ _ _ _).add (isAff_const _)
    · have e : (fun τ : K => step (fun c => lam c + τ * bet c) a (r τ) a b)
          = fun _ => (0 : Op K m n) := funext fun τ => step_of_lt_right hb
      rw [e]
      exact isAff_const 0
  · have e : (fun τ : K => step (fun c => lam c + τ * bet c) κ (r τ) a b)
        = fun _ => (0 : Op K m n) := funext fun τ => step_of_lt_left ha
    rw [e]
    exact isAff_const 0

/-! ### All stages -/

/-- The operators of every stage are affine in the weight. -/
theorem Rst_isAff (lam bet : Idx m n → K) : ∀ (k : ℕ) (a b : Idx m n),
    IsAff (fun τ : K => Rst (fun c => lam c + τ * bet c) k a b)
  | 0 => fun _ _ => isAff_const 0
  | k + 1 => by
    intro a b
    by_cases h : k < m + n
    · have e : (fun τ : K => Rst (fun c => lam c + τ * bet c) (k + 1) a b)
          = fun τ => step (fun c => lam c + τ * bet c) ⟨k, h⟩
              (Rst (fun c => lam c + τ * bet c) k) a b :=
        funext fun τ => by simp [Rst, h]
      rw [e]
      exact step_isAff lam bet ⟨k, h⟩ (fun τ => Rst (fun c => lam c + τ * bet c) k)
        (Rst_isAff lam bet k) a b
    · have e : (fun τ : K => Rst (fun c => lam c + τ * bet c) (k + 1) a b)
          = fun τ => Rst (fun c => lam c + τ * bet c) k a b :=
        funext fun τ => by simp [Rst, h]
      rw [e]
      exact Rst_isAff lam bet k a b

/-- **The operators of the model are affine in the weight.** -/
theorem rho_affine (lam bet : Idx m n → K) (i j : Idx m n) :
    ∃ B : Op K m n, ∀ τ : K, rho (fun a => lam a + τ * bet a) i j = rho lam i j + τ • B := by
  obtain ⟨A, B, h⟩ := Rst_isAff lam bet (m + n) i j
  have h' : ∀ τ : K, Rst (fun a => lam a + τ * bet a) (m + n) i j = A + τ • B := h
  have h0 : Rst lam (m + n) i j = A := by
    have e := h' 0
    simp only [zero_mul, add_zero, zero_smul] at e
    exact e
  refine ⟨B, fun τ => ?_⟩
  show Rst (fun a => lam a + τ * bet a) (m + n) i j = Rst lam (m + n) i j + τ • B
  rw [h' τ, h0]

/-! ### The model of `osp` -/

/-- The weight of the model of `gl(V)` is linear in the weight of `osp`. -/
theorem LamV_affine {N M : ℕ} (lam bet : Idx N M → K) (τ : K) :
    LamV (fun a => lam a + τ * bet a) = fun i => LamV lam i + τ * LamV bet i := by
  funext i
  unfold LamV
  split_ifs with h
  · rfl
  · rw [mul_zero, add_zero]

/-- **The operator of a matrix in the model of `osp` is affine in the weight.** -/
theorem Theta_affine {N M : ℕ} (lam bet : Idx N M → K) (X : Matrix (IdxO N M) (IdxO N M) K) :
    ∃ B : Op K (DV N M) 0, ∀ τ : K,
      Theta (fun a => lam a + τ * bet a) X = Theta lam X + τ • B := by
  choose B hB using fun i j : IdxO N M =>
    rho_affine (LamV lam) (LamV bet) (posV i : Idx (DV N M) 0) (posV j)
  refine ⟨∑ i, ∑ j, X i j • B i j, fun τ => ?_⟩
  show ∑ i, ∑ j, X i j • rhoV (fun a => lam a + τ * bet a) i j
    = ∑ i, ∑ j, X i j • rhoV lam i j + τ • ∑ i, ∑ j, X i j • B i j
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  show X i j • rho (LamV (fun a => lam a + τ * bet a)) (posV i) (posV j)
    = X i j • rho (LamV lam) (posV i) (posV j) + τ • X i j • B i j
  rw [LamV_affine, hB i j τ, smul_add, smul_comm τ (X i j)]

end OddSingularVector
