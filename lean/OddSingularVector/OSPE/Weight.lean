/-
The weight of the chain-sum vector, for the Borel subalgebra (II), in any module.

`FO x y` shifts weights by `wt x - wt y` (`hasWeightO_FO`): the diagonal generators act on the
generators by their weights (`gen_Tdiag_comm`, which does not depend on the Borel subalgebra). Along
a chain the shifts telescope, so every term of `chainE λ i₀ e` shifts weights by `wt i₀ - ε_e`
(`hasWeightO_chainE`). For `i₀ = (1, d)` this is `-(ε_p + δ_q)`, for `i₀ = (0, d)` it is
`-(ε_p - δ_q)`.
-/
import OddSingularVector.OSPE.Model
import OddSingularVector.OSP.Graded

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] {N M : ℕ}

section AnyModule

set_option linter.unusedSectionVars false

variable {odd : Bool} {V : Type v} [AddCommGroup V] [Module K V] [Module (UO K odd N M) V]
  [IsScalarTower K (UO K odd N M) V]

theorem HasWeightO.add' {mu : Idx N M → K} {x y : V} (hx : HasWeightO K odd mu x)
    (hy : HasWeightO K odd mu y) : HasWeightO K odd mu (x + y) := by
  intro a
  rw [smul_add, smul_add, hx a, hy a]

theorem HasWeightO.smulK {mu : Idx N M → K} {x : V} (c : K) (hx : HasWeightO K odd mu x) :
    HasWeightO K odd mu (c • x) := by
  intro a
  rw [smul_alg_comm, hx a, algebraMap_smul, algebraMap_smul, smul_comm]

theorem hasWeightO_zero (mu : Idx N M → K) : HasWeightO K odd mu (0 : V) := by
  intro a
  rw [smul_zero, smul_zero]

theorem HasWeightO.sum' {ι : Type*} (s : Finset ι) {mu : Idx N M → K} {x : ι → V}
    (hx : ∀ i ∈ s, HasWeightO K odd mu (x i)) : HasWeightO K odd mu (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hasWeightO_zero mu
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hx j (Finset.mem_insert_self j s)).add'
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

theorem HasWeightO.congr' {mu mu' : Idx N M → K} {x : V} (hx : HasWeightO K odd mu x)
    (h : ∀ a, mu a = mu' a) : HasWeightO K odd mu' x := by
  intro a
  rw [← h a]
  exact hx a

/-- A generator shifts weights by its weight. -/
theorem hasWeightO_gen {mu : Idx N M → K} {x : V} (hx : HasWeightO K odd mu x) (g : Gen N M) :
    HasWeightO K odd (fun c => mu c + wtG K g c) (gen K odd g • x) := by
  intro a
  have h1 : gen K odd (.T a a) • gen K odd g • x
      = gen K odd g • gen K odd (.T a a) • x + wtG K g a • gen K odd g • x := by
    rw [← mul_smul, gen_Tdiag_comm, add_smul, mul_smul, smul_assoc]
  rw [h1, hx a]
  simp only [algebraMap_smul]
  rw [smul_alg_comm, add_smul]

/-- **`FO x y` shifts weights by `wt x - wt y`.** -/
theorem hasWeightO_FO {mu : Idx N M → K} {w : V} (hw : HasWeightO K odd mu w) (x y : IdxO N M) :
    HasWeightO K odd (fun c => mu c + (ec K c x - ec K c y)) (FO K odd x y • w) := by
  rcases x with _ | ⟨_ | _, a⟩ <;> rcases y with _ | ⟨_ | _, b⟩
  · show HasWeightO K odd _ ((0 : UO K odd N M) • w)
    rw [zero_smul]
    exact hasWeightO_zero _
  · show HasWeightO K odd _ ((-gen K odd (.Rm b)) • w)
    rw [neg_smul, ← neg_one_smul K (gen K odd (.Rm b) • w)]
    exact ((hasWeightO_gen hw _).smulK (-1)).congr' fun c => by
      show mu c + (ec K c (some (true, b)) - ec K c (none : IdxO N M)) = _
      simp only [ec]
      split_ifs <;> ring
  · show HasWeightO K odd _ ((rhoP K b • gen K odd (.Rp b)) • w)
    rw [smul_assoc]
    exact ((hasWeightO_gen hw _).smulK _).congr' fun c => by
      show mu c + (ec K c (some (false, b)) - ec K c (none : IdxO N M)) = _
      simp only [ec]
      split_ifs <;> ring
  · exact (hasWeightO_gen hw (.Rp a)).congr' fun c => rfl
  · exact (hasWeightO_gen hw (.T a b)).congr' fun c => rfl
  · exact (hasWeightO_gen hw (.P a b)).congr' fun c => rfl
  · exact (hasWeightO_gen hw (.Rm a)).congr' fun c => rfl
  · exact (hasWeightO_gen hw (.Q a b)).congr' fun c => rfl
  · show HasWeightO K odd _ ((sigT K b a • gen K odd (.T b a)) • w)
    rw [smul_assoc]
    exact ((hasWeightO_gen hw _).smulK _).congr' fun c => by
      show mu c + (ec K c (some (false, b)) - ec K c (some (false, a))) = _
      simp only [ec]
      split_ifs <;> ring

theorem hasWeightO_chainUpO {mu : Idx N M → K} {w : V} (hw : HasWeightO K odd mu w) :
    ∀ (l : List (Idx N M)) (a : Idx N M),
      HasWeightO K odd (fun c => mu c + (ec K c (some (false, (a :: l).getLastD a))
        - ec K c (some (false, a)))) (chainUpO K odd (a :: l) • w)
  | [], a => by
    show HasWeightO K odd _ ((1 : UO K odd N M) • w)
    rw [one_smul]
    exact hw.congr' fun c => by simp
  | b :: l, a => by
    have ih := hasWeightO_chainUpO hw l b
    show HasWeightO K odd _ ((gen K odd (.T b a) * chainUpO K odd (b :: l)) • w)
    rw [mul_smul]
    refine (hasWeightO_gen ih _).congr' fun c => ?_
    have e : (a :: b :: l).getLastD a = (b :: l).getLastD b := rfl
    rw [e]
    show _ + (ec K c (some (false, b)) - ec K c (some (false, a))) = _
    ring

variable (K) in
/-- The product `F x₀ x₁ * F x₁ x₂ * ⋯` along a list of vectors (for any `odd`). -/
def chainDownL (odd : Bool) : List (IdxO N M) → UO K odd N M
  | x :: y :: l => FO K odd x y * chainDownL odd (y :: l)
  | _ => 1

theorem hasWeightO_chainDownL {mu : Idx N M → K} {w : V} (hw : HasWeightO K odd mu w) :
    ∀ (l : List (IdxO N M)) (x : IdxO N M),
      HasWeightO K odd (fun c => mu c + (ec K c x - ec K c ((x :: l).getLastD x)))
        (chainDownL K odd (x :: l) • w)
  | [], x => by
    show HasWeightO K odd _ ((1 : UO K odd N M) • w)
    rw [one_smul]
    exact hw.congr' fun c => by simp
  | y :: l, x => by
    have ih := hasWeightO_chainDownL hw l y
    show HasWeightO K odd _ ((FO K odd x y * chainDownL K odd (y :: l)) • w)
    rw [mul_smul]
    refine (hasWeightO_FO ih x y).congr' fun c => ?_
    have e : (x :: y :: l).getLastD x = (y :: l).getLastD y := rfl
    rw [e]
    ring

end AnyModule

theorem chainDownE_eq (l : List ℕ) :
    chainDownE K (N := N) (M := M) l = chainDownL K false (l.map atE) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      show FO K false (atE a) (atE b) * chainDownE K (b :: l) = _
      rw [ih]
      rfl

theorem getLastD_map' {α β : Type*} (f : α → β) : ∀ (l : List α) (a : α),
    (l.map f).getLastD (f a) = f (l.getLastD a)
  | [], _ => rfl
  | b :: l, _ => by
    rw [List.map_cons, List.getLastD_cons, List.getLastD_cons]
    exact getLastD_map' f l b

section AnyModuleE

variable {V : Type v} [AddCommGroup V] [Module K V] [Module (UO K false N M) V]
  [IsScalarTower K (UO K false N M) V]

/-- **Every term of the chain sum shifts weights by `wt i₀ - ε_e`.** -/
theorem hasWeightO_chainE {mu : Idx N M → K} {w : V} (hw : HasWeightO K false mu w)
    (lam : Idx N M → K) (i₀ : IdxO N M) (e : Idx N M) :
    HasWeightO K false (fun c => mu c + (ec K c (atE (posE i₀)) - ec K c (some (false, e))))
      (chainE lam i₀ e • w) := by
  unfold chainE
  rw [Finset.sum_smul]
  refine HasWeightO.sum' _ fun I _ => ?_
  rw [Finset.sum_smul]
  refine HasWeightO.sum' _ fun J _ => ?_
  rw [smul_assoc]
  refine HasWeightO.smulK _ ?_
  rw [mul_smul, mul_smul]
  set xa := atE ((I.sort (· ≥ ·)).getLastD (posE i₀)) with hxa
  set kb := (J.sort (· ≤ ·)).getLastD e with hkb
  have h1 := hasWeightO_FO hw xa (some (false, kb))
  have h2 := hasWeightO_chainUpO h1 (J.sort (· ≤ ·)) e
  have h3 := hasWeightO_chainDownL h2 ((I.sort (· ≥ ·)).map atE) (atE (posE i₀))
  have hD : chainDownE K (N := N) (M := M) (posE i₀ :: I.sort (· ≥ ·))
      = chainDownL K false (atE (posE i₀) :: (I.sort (· ≥ ·)).map atE) := chainDownE_eq _
  rw [hD]
  refine h3.congr' fun c => ?_
  have eD : (atE (posE i₀) :: (I.sort (· ≥ ·)).map atE).getLastD (atE (posE i₀))
      = xa := by
    rw [List.getLastD_cons, hxa]
    exact getLastD_map' atE _ _
  have eU : (e :: J.sort (· ≤ ·)).getLastD e = kb := by rw [hkb, List.getLastD_cons]
  rw [eD, eU]
  ring

end AnyModuleE

/-! ### The highest weight vector, and the two kinds of roots -/

theorem hasWeightO_hwvE (lam : Idx N M → K) : HasWeightO K false lam (hwvE lam) := by
  intro a
  unfold hwvE
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one, smul_eq_mul,
    mul_one]
  exact Submodule.subset_span (Or.inr ⟨a, rfl⟩)

theorem isPrimitiveE_hwvE (lam : Idx N M → K) : IsPrimitiveE K N M (hwvE lam) := by
  intro g hg
  unfold hwvE
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one]
  exact Submodule.subset_span (Or.inl ⟨g, hg, rfl⟩)

/-- **The weight `λ - (ε_p + δ_q)`.** -/
theorem chainE_plus_weight (lam : Idx N M → K) {e d : Idx N M} :
    HasWeightO K false (shiftPlus lam d e) (chainE lam (some (true, d)) e • hwvE lam) := by
  refine (hasWeightO_chainE (hasWeightO_hwvE lam) lam _ e).congr' fun c => ?_
  rw [atE_posE]
  unfold shiftPlus
  simp only [ec, @eq_comm _ d c, @eq_comm _ e c]
  split_ifs <;> ring

/-- **The weight `λ - (ε_p - δ_q)`.** -/
theorem chainE_minus_weight (lam : Idx N M → K) {e d : Idx N M} :
    HasWeightO K false (shift lam e d) (chainE lam (some (false, d)) e • hwvE lam) := by
  refine (hasWeightO_chainE (hasWeightO_hwvE lam) lam _ e).congr' fun c => ?_
  rw [atE_posE]
  unfold shift
  simp only [ec, @eq_comm _ d c, @eq_comm _ e c]
  split_ifs <;> ring

end OddSingularVector
