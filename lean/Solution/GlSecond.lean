/-
Solution file for `comparator`: the statements of `Challenge/GlSecond.lean` (the second Borel subalgebra of
`gl(m|n)`, with the odd positions first; Proposition 9.2 of the paper), proved by the development in
`OddSingularVector/GlSecond/`:

* `GlSecond/Iso.lean`: `σ = finAddFlip` keeps the sign of the relations, so `E_{i,j} ↦ E_{σ i, σ j}` is an
  isomorphism `phiEquivGl2 : U(gl(m|n)) ≃ U(gl(n|m))`, and `place2 = σ`;
* `GlSecond/Verma.lean`: it maps the left ideal of `Verma2 λ` onto that of `Verma (λ ∘ σ⁻¹)`, which gives an
  injective semilinear map `M_2(λ) → M(λ ∘ σ⁻¹)` respecting primitive vectors and weights, and the
  homomorphisms of Verma modules `M_2(μ) → M_2(λ)`;
* `GlSecond/Formula.lean`: `φ(S2 λ p q) = S (λ ∘ σ⁻¹) (σ q) (σ p)` and the hyperplanes correspond;
* `GlSecond/Main.lean`: the certified theorems for `gl(n|m)` (`hwv_ne_zero'`, `S_smul_hwv_ne_zero'`,
  `isPrimitive_S_smul`, `hasWeight_S_smul`, `unique_of_primitive`, `primitive_eq_zero_off`) transported back.
-/
import OddSingularVector.Defs.GLSecond
import OddSingularVector.GlSecond.Main
import Mathlib.Basic.Complex.Basic
import Mathlib.Logic.Equiv.Fin.Basic

namespace OddSingularVector

/-- The Verma module for the order with the odd positions first is not zero. -/
theorem hwv2_ne_zero {m n : ℕ} (lam : Idx m n → ℂ) : hwv2 lam ≠ 0 :=
  hwv2_ne_zero_Gl2 lam

/-- `S2 v_λ⁺` has weight `λ - β` (for every `λ`). -/
theorem gl2_weight {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) :
    HasWeight ℂ (shift2 lam p q) (S2 lam p q • hwv2 lam) :=
  weight_Gl2 hp hq lam

/-- **On the hyperplane `S2 v_λ⁺` is a singular vector of weight `λ - β`.** -/
theorem gl2_singular {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical2 lam p q) :
    IsSingular2 ℂ m n (S2 lam p q • hwv2 lam) ∧
      HasWeight ℂ (shift2 lam p q) (S2 lam p q • hwv2 lam) :=
  ⟨⟨ne_zero_Gl2 hp hq lam, primitive_Gl2 hp hq hlam⟩, weight_Gl2 hp hq lam⟩

/-- **On the hyperplane every vector of weight `λ - β` annihilated by `n⁺` is a multiple of
`S2 v_λ⁺`.** -/
theorem gl2_unique {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical2 lam p q) (w : Verma2 lam)
    (hw : IsPrimitive2 ℂ m n w) (hwt : HasWeight ℂ (shift2 lam p q) w) :
    ∃ c : ℂ, w = algebraMap ℂ (U ℂ m n) c • (S2 lam p q • hwv2 lam) :=
  unique_Gl2 hp hq hlam w hw hwt

/-- **`Hom_g(M(λ - β), M(λ)) = ℂ` on the hyperplane.** -/
theorem gl2_hom {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical2 lam p q) :
    ∃ f : Verma2 (shift2 lam p q) →ₗ[U ℂ m n] Verma2 lam, f ≠ 0 ∧
      ∀ g : Verma2 (shift2 lam p q) →ₗ[U ℂ m n] Verma2 lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (U ℂ m n) c • f x :=
  hom_Gl2 hp hq hlam

/-- Off the hyperplane there is no non-zero vector of weight `λ - β` annihilated by `n⁺`. -/
theorem gl2_off {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : ¬ Atypical2 lam p q) (w : Verma2 lam)
    (hw : IsPrimitive2 ℂ m n w) (hwt : HasWeight ℂ (shift2 lam p q) w) : w = 0 :=
  off_Gl2 hp hq hlam w hw hwt

/-- Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0`. -/
theorem gl2_hom_off {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : ¬ Atypical2 lam p q)
    (f : Verma2 (shift2 lam p q) →ₗ[U ℂ m n] Verma2 lam) : f = 0 :=
  hom_off_Gl2 hp hq hlam f

/-- The hyperplane of `Defs/GLSecond.lean` is the hyperplane of Liu–Luo–Wang for `gl(n|m)`, and `place2` is
`finAddFlip`. -/
theorem gl2_atypical_iff {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) :
    (∀ i : Idx m n, place2 i = ((finAddFlip i : Idx n m) : ℕ)) ∧
      (Atypical2 lam p q ↔
        Atypical (fun i : Idx n m => lam (finAddFlip i)) (finAddFlip q) (finAddFlip p)) :=
  ⟨place2_eq_Gl2, atypical2_iff_Gl2 lam hp hq⟩

/-- **Proposition 9.2**: exchanging the parities identifies `gl(m|n)`, with the odd positions first, with
`gl(n|m)` and its distinguished Borel subalgebra. -/
theorem gl2_parity_swap (m n : ℕ) :
    ∃ Φ : U ℂ m n ≃ₐ[ℂ] U ℂ n m,
      (∀ i j : Idx m n, Φ (E ℂ i j) = E ℂ (finAddFlip i) (finAddFlip j)) ∧
      (∀ (lam : Idx m n → ℂ) (x : U ℂ m n),
        x ∈ vermaIdeal2 lam ↔ Φ x ∈ vermaIdeal (fun i : Idx n m => lam (finAddFlip i))) ∧
      (∀ (lam : Idx m n → ℂ) (p q : Idx m n), (p : ℕ) < m → m ≤ (q : ℕ) →
        Φ (S2 lam p q)
          = S (fun i : Idx n m => lam (finAddFlip i)) (finAddFlip q) (finAddFlip p)) :=
  parity_swap_Gl2 m n

end OddSingularVector
