/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, the theorem of Liu–Luo–Wang and its converse for `gl(m|n)` with the second
Borel subalgebra with one odd simple root, the one for the order of the basis with the odd vectors first
(the paper `paper/main.tex`, Section 9, Proposition 9.2). The odd positive roots are the weights `β` of the
`E_{q,p}` with `p < m ≤ q`; `λ - β` is `shift2 lam p q`, the hyperplane `2 (λ + ρ, β) = (β, β)` is
`Atypical2 lam p q`, and `S2 lam p q` is the explicit element (`Defs/GLSecond.lean`).

* `hwv2_ne_zero`: the Verma module is not zero.
* `gl2_weight`, `gl2_singular`, `gl2_unique`, `gl2_hom`: on the hyperplane `S2 v_λ⁺` is a singular vector of
  weight `λ - β`, every vector of weight `λ - β` annihilated by `n⁺` is a multiple of it, and
  `Hom_g(M(λ - β), M(λ)) = ℂ`.
* `gl2_off`, `gl2_hom_off`: off the hyperplane there is no such vector and `Hom = 0`.
* `gl2_atypical_iff`, `gl2_parity_swap`: Proposition 9.2. The bijection `finAddFlip` of the positions
  (`i ↦ n + i` for `i < m`, `i ↦ i - m` for `i ≥ m`, i.e. `place2`) induces an isomorphism of algebras
  `U(gl(m|n)) ≅ U(gl(n|m))`, `E_{i,j} ↦ E_{σ i, σ j}`, which maps the left ideal of `Verma2 lam` onto the
  left ideal of the Verma module of `gl(n|m)` (distinguished Borel subalgebra) of highest weight `λ ∘ σ⁻¹`
  and `S2 lam p q` to the element `S` of Liu–Luo–Wang for `gl(n|m)`; the hyperplanes correspond.

Everything the statements depend on is in `OddSingularVector/Defs/GLSecond.lean`,
`OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.GLSecond
import Mathlib.Basic.Complex.Basic
import Mathlib.Logic.Equiv.Fin.Basic

namespace OddSingularVector

/-- The Verma module for the order with the odd positions first is not zero. -/
theorem hwv2_ne_zero {m n : ℕ} (lam : Idx m n → ℂ) : hwv2 lam ≠ 0 := by
  sorry

/-- `S2 v_λ⁺` has weight `λ - β` (for every `λ`). -/
theorem gl2_weight {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) :
    HasWeight ℂ (shift2 lam p q) (S2 lam p q • hwv2 lam) := by
  sorry

/-- **On the hyperplane `S2 v_λ⁺` is a singular vector of weight `λ - β`.** -/
theorem gl2_singular {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical2 lam p q) :
    IsSingular2 ℂ m n (S2 lam p q • hwv2 lam) ∧
      HasWeight ℂ (shift2 lam p q) (S2 lam p q • hwv2 lam) := by
  sorry

/-- **On the hyperplane every vector of weight `λ - β` annihilated by `n⁺` is a multiple of
`S2 v_λ⁺`.** -/
theorem gl2_unique {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical2 lam p q) (w : Verma2 lam)
    (hw : IsPrimitive2 ℂ m n w) (hwt : HasWeight ℂ (shift2 lam p q) w) :
    ∃ c : ℂ, w = algebraMap ℂ (U ℂ m n) c • (S2 lam p q • hwv2 lam) := by
  sorry

/-- **`Hom_g(M(λ - β), M(λ)) = ℂ` on the hyperplane.** -/
theorem gl2_hom {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical2 lam p q) :
    ∃ f : Verma2 (shift2 lam p q) →ₗ[U ℂ m n] Verma2 lam, f ≠ 0 ∧
      ∀ g : Verma2 (shift2 lam p q) →ₗ[U ℂ m n] Verma2 lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (U ℂ m n) c • f x := by
  sorry

/-- Off the hyperplane there is no non-zero vector of weight `λ - β` annihilated by `n⁺`. -/
theorem gl2_off {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : ¬ Atypical2 lam p q) (w : Verma2 lam)
    (hw : IsPrimitive2 ℂ m n w) (hwt : HasWeight ℂ (shift2 lam p q) w) : w = 0 := by
  sorry

/-- Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0`. -/
theorem gl2_hom_off {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : ¬ Atypical2 lam p q)
    (f : Verma2 (shift2 lam p q) →ₗ[U ℂ m n] Verma2 lam) : f = 0 := by
  sorry

/-- The hyperplane of `Defs/GLSecond.lean` is the hyperplane of Liu–Luo–Wang for `gl(n|m)`, and `place2` is
`finAddFlip`. -/
theorem gl2_atypical_iff {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) :
    (∀ i : Idx m n, place2 i = ((finAddFlip i : Idx n m) : ℕ)) ∧
      (Atypical2 lam p q ↔
        Atypical (fun i : Idx n m => lam (finAddFlip i)) (finAddFlip q) (finAddFlip p)) := by
  sorry

/-- **Proposition 9.2**: exchanging the parities identifies `gl(m|n)`, with the odd positions first, with
`gl(n|m)` and its distinguished Borel subalgebra. -/
theorem gl2_parity_swap (m n : ℕ) :
    ∃ Φ : U ℂ m n ≃ₐ[ℂ] U ℂ n m,
      (∀ i j : Idx m n, Φ (E ℂ i j) = E ℂ (finAddFlip i) (finAddFlip j)) ∧
      (∀ (lam : Idx m n → ℂ) (x : U ℂ m n),
        x ∈ vermaIdeal2 lam ↔ Φ x ∈ vermaIdeal (fun i : Idx n m => lam (finAddFlip i))) ∧
      (∀ (lam : Idx m n → ℂ) (p q : Idx m n), (p : ℕ) < m → m ≤ (q : ℕ) →
        Φ (S2 lam p q)
          = S (fun i : Idx n m => lam (finAddFlip i)) (finAddFlip q) (finAddFlip p)) := by
  sorry

end OddSingularVector
