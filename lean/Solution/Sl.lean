/-
Solution file for `comparator`: the statements of `Challenge/Sl.lean` (Proposition 9.3 of the paper,
`paper/main.tex`, Section 9: for `m ≠ n` the theorem of Liu–Luo–Wang and its converse hold for
`sl(m|n)` with its distinguished Borel subalgebra, with the same vector), proved in
`OddSingularVector/Sl/`:

* `Sl/Basic.lean`: `hsl i j = E_{i,j} E_{j,i} ∓ E_{j,i} E_{i,j} ∈ Usl`; the identity matrix `I` is
  central; for `m ≠ n` the algebra map `contrSl lam : U → U`, `E_{i,j} ↦ E_{i,j}` (`i ≠ j`),
  `E_{i,i} ↦ E_{i,i} - (s_i / (m - n)) (I - ∑_k λ_k)`, takes values in `Usl`, is the identity on `Usl`,
  and `x - contrSl lam x ∈ U (I - ∑_k λ_k)`.
* `Sl/Verma.lean`: `[x] ↦ x v_λ⁺` is an isomorphism `VermaSl lam ≅ Verma lam` of `Usl`-modules
  (surjective by the contraction; injective because the contraction maps `vermaIdeal lam` into
  `vermaIdealSl lam`); `S lam p q ∈ Usl`.
* `Sl/Main.lean`: the statements, from the results for `gl(m|n)` (`S_smul_hwv_ne_zero'`,
  `isPrimitive_S_smul`, `hasWeight_S_smul`, `unique_of_primitive`, `primitive_eq_zero_off`): on
  `Verma lam` the identity matrix acts by `∑ λ = ∑ (λ - β)`, so a vector with the `sl(m|n)`-weight
  `λ - β` has the `gl(m|n)`-weight `λ - β`.

No PBW theorem is used. The identification of `Usl` with `U(sl(m|n))` is not formalized (see
`Defs/SL.lean`).
-/
import OddSingularVector.Sl.Main
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- The diagonal matrices `E_{i,i} - (-1)^{|i|+|j|} E_{j,j}` lie in `Usl`. -/
theorem hsl_mem_Usl {m n : ℕ} (i j : Idx m n) : hsl ℂ i j ∈ Usl ℂ m n :=
  hsl_mem_UslAux i j

/-- The element `S` of Liu–Luo–Wang lies in `Usl`. -/
theorem S_mem_Usl {m n : ℕ} (p q : Idx m n) (hpq : p ≠ q) (lam : Idx m n → ℂ) :
    S lam p q ∈ Usl ℂ m n :=
  S_mem_UslAux p q hpq lam

-- `Mathlib.LinearAlgebra.DFinsupp` (imported by the proofs, not by `Challenge/Sl.lean`) declares a copy
-- of `LinearEquiv.instEquivLike`; without this line `e (hwvSl lam)` would elaborate through that copy,
-- and the statement would not be syntactically the one of `Challenge/Sl.lean`.
attribute [-instance] DFinsupp.instEquivLikeLinearEquiv in
/-- **For `m ≠ n` the Verma module of `gl(m|n)`, restricted to `sl(m|n)`, is the Verma module of
`sl(m|n)`.** -/
theorem sl_restriction {m n : ℕ} (hmn : m ≠ n) (lam : Idx m n → ℂ) :
    ∃ e : VermaSl lam ≃ₗ[Usl ℂ m n] Verma lam, e (hwvSl lam) = hwv lam :=
  sl_restriction_aux (by exact_mod_cast hmn) lam

/-- The Verma module of `sl(m|n)` is not zero. -/
theorem hwvSl_ne_zero {m n : ℕ} (hmn : m ≠ n) (lam : Idx m n → ℂ) : hwvSl lam ≠ 0 := by
  -- `m ≠ n` is not needed: `[x] ↦ x v_λ⁺` maps `hwvSl lam` to `hwv lam ≠ 0` for all `m`, `n`.
  exact (fun _ : m ≠ n => hwvSl_ne_zero_aux lam) hmn

/-- **On the hyperplane the singular vectors of weight `λ - β` of the Verma module of `sl(m|n)` form the
line spanned by `S v_λ⁺`.** -/
theorem sl_singular {m n : ℕ} (hmn : m ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical lam p q) :
    ∃ x : Usl ℂ m n, (x : U ℂ m n) = S lam p q ∧ x • hwvSl lam ≠ 0 ∧
      IsPrimitiveSl ℂ m n (x • hwvSl lam) ∧ HasWeightSl ℂ (shift lam p q) (x • hwvSl lam) ∧
      ∀ w : VermaSl lam, IsPrimitiveSl ℂ m n w → HasWeightSl ℂ (shift lam p q) w →
        ∃ c : ℂ, w = algebraMap ℂ (Usl ℂ m n) c • (x • hwvSl lam) :=
  sl_singular_aux (by exact_mod_cast hmn) p q hp hq lam hlam

/-- **`Hom_{sl(m|n)}(M(λ - β), M(λ)) = ℂ` on the hyperplane.** -/
theorem sl_hom {m n : ℕ} (hmn : m ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical lam p q) :
    ∃ f : VermaSl (shift lam p q) →ₗ[Usl ℂ m n] VermaSl lam, f ≠ 0 ∧
      ∀ g : VermaSl (shift lam p q) →ₗ[Usl ℂ m n] VermaSl lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (Usl ℂ m n) c • f x :=
  sl_hom_aux (by exact_mod_cast hmn) p q hp hq lam hlam

/-- Off the hyperplane there is no non-zero vector of weight `λ - β` annihilated by `n⁺`. -/
theorem sl_off {m n : ℕ} (hmn : m ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : ¬ Atypical lam p q) (w : VermaSl lam)
    (hw : IsPrimitiveSl ℂ m n w) (hwt : HasWeightSl ℂ (shift lam p q) w) : w = 0 :=
  sl_off_aux (by exact_mod_cast hmn) p q hp hq lam hlam w hw hwt

/-- Off the hyperplane `Hom_{sl(m|n)}(M(λ - β), M(λ)) = 0`. -/
theorem sl_hom_off {m n : ℕ} (hmn : m ≠ n) (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : ¬ Atypical lam p q)
    (f : VermaSl (shift lam p q) →ₗ[Usl ℂ m n] VermaSl lam) : f = 0 :=
  sl_hom_off_aux (by exact_mod_cast hmn) p q hp hq lam hlam f

end OddSingularVector
