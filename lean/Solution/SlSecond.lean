/-
Solution file for `comparator`: the statements of `Challenge/SlSecond.lean` (Proposition 9.3 of the paper,
`paper/main.tex`, Section 9, for the second Borel subalgebra with one odd simple root: for `m ≠ n` the
theorem of Liu–Luo–Wang and its converse hold for `sl(m|n)` with the Borel subalgebra for the order of the
basis with the odd vectors first, with the same vector `S2` as for `gl(m|n)`), proved in
`OddSingularVector/Sl2/`:

* `Sl2/Verma.lean`: the contraction `contrSl lam : U → Usl` of `Sl/Basic.lean` (`E_{i,j} ↦ E_{i,j}` for
  `i ≠ j`, `E_{i,i} ↦ E_{i,i} - (s_i / (m - n)) (I - ∑_k λ_k)`) does not depend on the Borel subalgebra:
  `[x] ↦ x v_λ⁺` is an isomorphism `VermaSl2 lam ≅ Verma2 lam` of `Usl`-modules (surjective by the
  contraction; injective because the contraction maps `vermaIdeal2 lam` into `vermaIdealSl2 lam`);
  `S2 lam p q ∈ Usl` because each `E_J` is a product along a list without repetitions.
* `Sl2/Main.lean`: the statements, from the certified results for `gl(m|n)` with this Borel subalgebra
  (`GlSecond/Main.lean`: `ne_zero_Gl2`, `primitive_Gl2`, `weight_Gl2`, `unique_Gl2`, `off_Gl2`): on
  `Verma2 lam` the identity matrix acts by `∑ λ = ∑ (λ - β)`, so a vector with the `sl(m|n)`-weight
  `λ - β` has the `gl(m|n)`-weight `λ - β`.

No PBW theorem is used. `Usl` is `U(sl(m|n))` by `Solution/SlEnv.lean`.
-/
import OddSingularVector.Sl2.Main
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- The element `S2` lies in `Usl`. -/
theorem S2_mem_Usl {m n : ℕ} (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) : S2 lam p q ∈ Usl ℂ m n :=
  S2_mem_UslAux_Sl2 p q hp hq lam

-- `Mathlib.LinearAlgebra.DFinsupp` (imported by the proofs, not by `Challenge/SlSecond.lean`) declares a
-- copy of `LinearEquiv.instEquivLike`; without this line `e (hwvSl2 lam)` would elaborate through that
-- copy, and the statement would not be syntactically the one of `Challenge/SlSecond.lean`.
attribute [-instance] DFinsupp.instEquivLikeLinearEquiv in
/-- **For `m ≠ n` the Verma module of `gl(m|n)` for the order with the odd positions first, restricted to
`sl(m|n)`, is the Verma module of `sl(m|n)`.** -/
theorem sl2_restriction {m n : ℕ} (hmn : m ≠ n) (lam : Idx m n → ℂ) :
    ∃ e : VermaSl2 lam ≃ₗ[Usl ℂ m n] Verma2 lam, e (hwvSl2 lam) = hwv2 lam :=
  sl2_restriction_aux (by exact_mod_cast hmn) lam

/-- The Verma module of `sl(m|n)` is not zero. -/
theorem hwvSl2_ne_zero {m n : ℕ} (hmn : m ≠ n) (lam : Idx m n → ℂ) : hwvSl2 lam ≠ 0 := by
  -- `m ≠ n` is not needed: `[x] ↦ x v_λ⁺` maps `hwvSl2 lam` to `hwv2 lam ≠ 0` for all `m`, `n`.
  exact (fun _ : m ≠ n => hwvSl2_ne_zero_aux lam) hmn

/-- **On the hyperplane the singular vectors of weight `λ - β` of the Verma module of `sl(m|n)` form the
line spanned by `S2 v_λ⁺`.** -/
theorem sl2_singular {m n : ℕ} (hmn : m ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical2 lam p q) :
    ∃ x : Usl ℂ m n, (x : U ℂ m n) = S2 lam p q ∧ x • hwvSl2 lam ≠ 0 ∧
      IsPrimitiveSl2 ℂ m n (x • hwvSl2 lam) ∧ HasWeightSl ℂ (shift2 lam p q) (x • hwvSl2 lam) ∧
      ∀ w : VermaSl2 lam, IsPrimitiveSl2 ℂ m n w → HasWeightSl ℂ (shift2 lam p q) w →
        ∃ c : ℂ, w = algebraMap ℂ (Usl ℂ m n) c • (x • hwvSl2 lam) :=
  sl2_singular_aux (by exact_mod_cast hmn) p q hp hq lam hlam

/-- **`Hom_{sl(m|n)}(M(λ - β), M(λ)) = ℂ` on the hyperplane.** -/
theorem sl2_hom {m n : ℕ} (hmn : m ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical2 lam p q) :
    ∃ f : VermaSl2 (shift2 lam p q) →ₗ[Usl ℂ m n] VermaSl2 lam, f ≠ 0 ∧
      ∀ g : VermaSl2 (shift2 lam p q) →ₗ[Usl ℂ m n] VermaSl2 lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (Usl ℂ m n) c • f x :=
  sl2_hom_aux (by exact_mod_cast hmn) p q hp hq lam hlam

/-- Off the hyperplane there is no non-zero vector of weight `λ - β` annihilated by `n⁺`. -/
theorem sl2_off {m n : ℕ} (hmn : m ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : ¬ Atypical2 lam p q) (w : VermaSl2 lam)
    (hw : IsPrimitiveSl2 ℂ m n w) (hwt : HasWeightSl ℂ (shift2 lam p q) w) : w = 0 :=
  sl2_off_aux (by exact_mod_cast hmn) p q hp hq lam hlam w hw hwt

/-- Off the hyperplane `Hom_{sl(m|n)}(M(λ - β), M(λ)) = 0`. -/
theorem sl2_hom_off {m n : ℕ} (hmn : m ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : ¬ Atypical2 lam p q)
    (f : VermaSl2 (shift2 lam p q) →ₗ[Usl ℂ m n] VermaSl2 lam) : f = 0 :=
  sl2_hom_off_aux (by exact_mod_cast hmn) p q hp hq lam hlam f

end OddSingularVector
