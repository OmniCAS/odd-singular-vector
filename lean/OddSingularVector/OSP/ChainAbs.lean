/-
The chain sum of a triangular system of vectors.

Let `Ω` be an endomorphism of `V` and `E i` (`i ∈ S`) vectors on which `Ω` is triangular:
`Ω (E i) = c i • E i + κ • ∑ l ∈ S, l < i, L i l (E l)`, where the operators `L i l`
(`i, l ∈ S`) commute with `Ω`. Then the product of the factors `Ω - c x` over the `x ∈ S`
below `i`, applied to `E i`, is an explicit sum over the chains `i > x₁ > ⋯ > x_a` in `S`.

* `chainVec`: the vector `L i x₁ (L x₁ x₂ (⋯ (L x_{a-1} x_a (E x_a))))` of a chain.
* `chainSum`: the sum over the subsets `I` of a finite set `T` of the chain vectors, with the
  coefficients `κ ^ |I| * ∏ x ∈ T \ I, (γ - c x)`.
* `mul_divByMonic_X_sub_C`: the quotient of a product by `X - C γ`.
* `chainSum_insert`, `chainSum_eq`: the recursions for `chainSum`.
* `aeval_prod_mul_apply_eq_zero`: the Cayley–Hamilton identity of the triangular system.
* `chainSum_eq_aeval_divByMonic`: the chain sum with a general parameter `γ`.
* `chainSum_eq_aeval`: the case `γ = c i`.
* `chainSum_eq_aeval_gt`: the same for the elements of `S` above `i` (the order dual).
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OddSingularVector

open Finset Polynomial

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable {ι : Type*} [LinearOrder ι]

/-! ### Division by `X - C γ` -/

/-- The quotient of `X - C a` by `X - C γ` is `1`. -/
theorem X_sub_C_divByMonic_X_sub_C (a γ : K) : (X - C a) /ₘ (X - C γ) = 1 := by
  refine (div_modByMonic_unique 1 (C (γ - a)) (monic_X_sub_C γ) ⟨?_, ?_⟩).1
  · rw [mul_one, C_sub]
    ring
  · rw [degree_X_sub_C]
    exact lt_of_le_of_lt degree_C_le zero_lt_one

/-- The quotient of a product by `X - C γ`. -/
theorem mul_divByMonic_X_sub_C (f g : K[X]) (γ : K) :
    (f * g) /ₘ (X - C γ) = (f /ₘ (X - C γ)) * g + C (f.eval γ) * (g /ₘ (X - C γ)) := by
  refine (div_modByMonic_unique _ (C (f.eval γ * g.eval γ)) (monic_X_sub_C γ) ⟨?_, ?_⟩).1
  · have hf := modByMonic_add_div f (X - C γ)
    have hg := modByMonic_add_div g (X - C γ)
    rw [modByMonic_X_sub_C_eq_C_eval] at hf hg
    rw [C_mul]
    linear_combination hf * g + C (f.eval γ) * hg
  · rw [degree_X_sub_C]
    exact lt_of_le_of_lt degree_C_le zero_lt_one

/-- The value at `γ` of a product of factors `X - C (c x)`. -/
theorem eval_prod_X_sub_C {σ : Type*} (T : Finset σ) (c : σ → K) (γ : K) :
    (∏ x ∈ T, (X - C (c x))).eval γ = ∏ x ∈ T, (γ - c x) := by
  rw [eval_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [eval_sub, eval_X, eval_C]

/-- An element commuting with `b` commutes with the polynomials in `b`. -/
theorem commute_aeval_right {A : Type*} [Ring A] [Algebra K A] {a b : A} (h : Commute a b)
    (p : K[X]) : Commute a (aeval b p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial n r =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_right r a).mul_right (h.pow_right n)

/-! ### The elements of a finite set below a given one -/

/-- Strong induction along a finite set of a linear order. -/
theorem induction_filter_lt (S : Finset ι) {p : ι → Prop}
    (h : ∀ i ∈ S, (∀ l ∈ S.filter (· < i), p l) → p i) : ∀ i ∈ S, p i := by
  intro i hi
  induction hn : (S.filter (· < i)).card using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    refine h i hi fun l hl => ?_
    have hl' := Finset.mem_filter.1 hl
    refine ih _ ?_ l hl'.1 rfl
    rw [← hn]
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · have hx' := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hx'.1, hx'.2.trans hl'.2⟩
    · exact lt_irrefl l (Finset.mem_filter.1 (hsub hl)).2

/-- The elements below `l` among the elements of `S` below `i`, for `l < i`. -/
theorem filter_lt_filter_lt (S : Finset ι) {i l : ι} (hl : l < i) :
    (S.filter (· < i)).filter (· < l) = S.filter (· < l) := by
  ext x
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hl⟩, h.2⟩⟩

/-- A product over the elements of `S` below `i` splits at an element `l`: the elements above
`l`, the elements below `l`, and `l`. -/
theorem prod_filter_lt_split {M : Type*} [CommMonoid M] (S : Finset ι) (f : ι → M) {i l : ι}
    (hl : l ∈ S.filter (· < i)) :
    ∏ x ∈ S.filter (· < i), f x
      = (∏ x ∈ (S.filter (· < i)).filter (l < ·), f x) * ((∏ x ∈ S.filter (· < l), f x) * f l) := by
  have hl' := Finset.mem_filter.1 hl
  have e : (S.filter (· < i)).filter (fun x => ¬l < x) = insert l (S.filter (· < l)) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, not_lt]
    constructor
    · rintro ⟨⟨hxS, -⟩, hxl⟩
      rcases hxl.eq_or_lt with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hxS, h⟩
    · rintro (rfl | ⟨hxS, hxl⟩)
      · exact ⟨hl', le_refl _⟩
      · exact ⟨⟨hxS, hxl.trans hl'.2⟩, hxl.le⟩
  have hll : l ∉ S.filter (· < l) := fun h => lt_irrefl l (Finset.mem_filter.1 h).2
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (· < i)) (l < ·) f, e,
    Finset.prod_insert hll, mul_comm (f l)]

/-! ### Chains -/

/-- The vector of a chain: `L i x₁ (L x₁ x₂ (⋯ (L x_{a-1} x_a (E x_a))))`. -/
def chainVec (L : ι → ι → Module.End K V) (E : ι → V) : ι → List ι → V
  | i, [] => E i
  | i, x :: xs => L i x (chainVec L E x xs)

/-- The chain sum over the subsets `I` of `T`, with the parameter `γ`: the chain vector of the
decreasing list of `I` has the coefficient `κ ^ |I| * ∏ x ∈ T \ I, (γ - c x)`. -/
def chainSum (c : ι → K) (κ : K) (L : ι → ι → Module.End K V) (E : ι → V) (γ : K)
    (T : Finset ι) (i : ι) : V :=
  ∑ I ∈ T.powerset,
    (κ ^ I.card * ∏ x ∈ T \ I, (γ - c x)) • chainVec L E i (I.sort (· ≥ ·))

/-- The chain sum over the empty set. -/
theorem chainSum_empty (c : ι → K) (κ : K) (L : ι → ι → Module.End K V) (E : ι → V) (γ : K)
    (i : ι) : chainSum c κ L E γ ∅ i = E i := by
  rw [chainSum, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
    Finset.sdiff_empty, Finset.prod_empty, mul_one, one_smul, Finset.sort_empty, chainVec]

/-- The chain sum when an element `m` above all the elements of `T` is added to `T`. -/
theorem chainSum_insert (c : ι → K) (κ : K) (L : ι → ι → Module.End K V) (E : ι → V) (γ : K)
    {T : Finset ι} {m : ι} (hm : ∀ x ∈ T, x < m) (i : ι) :
    chainSum c κ L E γ (insert m T) i
      = (γ - c m) • chainSum c κ L E γ T i + κ • L i m (chainSum c κ L E γ T m) := by
  have hmT : m ∉ T := fun h => lt_irrefl m (hm m h)
  unfold chainSum
  rw [Finset.sum_powerset_insert hmT, Finset.smul_sum, map_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun I hI => ?_
    have hmI : m ∉ I := fun h => hmT (Finset.mem_powerset.1 hI h)
    rw [Finset.insert_sdiff_of_notMem _ hmI,
      Finset.prod_insert (fun h => hmT (Finset.sdiff_subset h)), smul_smul, mul_left_comm]
  · refine Finset.sum_congr rfl fun I hI => ?_
    have hI' := Finset.mem_powerset.1 hI
    have hmI : m ∉ I := fun h => hmT (hI' h)
    rw [Finset.card_insert_of_notMem hmI, Finset.insert_sdiff_insert,
      Finset.sdiff_insert_of_notMem hmT,
      Finset.sort_insert (r := (· ≥ ·)) (fun b hb => (hm b (hI' hb)).le) hmI, chainVec,
      map_smul, smul_smul, pow_succ', mul_assoc]

/-- **The recursion for the chain sum**: the empty set, and the sets with the largest element
`l`. -/
theorem chainSum_eq (c : ι → K) (κ : K) (L : ι → ι → Module.End K V) (E : ι → V) (γ : K)
    (T : Finset ι) (i : ι) :
    chainSum c κ L E γ T i = (∏ x ∈ T, (γ - c x)) • E i
      + κ • ∑ l ∈ T, (∏ x ∈ T.filter (l < ·), (γ - c x))
          • L i l (chainSum c κ L E γ (T.filter (· < l)) l) := by
  induction T using Finset.induction_on_max generalizing i with
  | empty =>
    rw [chainSum_empty, Finset.prod_empty, one_smul, Finset.sum_empty, smul_zero, add_zero]
  | insert m T hm ih =>
    have hmT : m ∉ T := fun h => lt_irrefl m (hm m h)
    have e1 : (insert m T).filter (m < ·) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun x hx => ?_
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact lt_irrefl _
      · exact not_lt_of_gt (hm x hx)
    have e2 : (insert m T).filter (· < m) = T := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl m), Finset.filter_true_of_mem hm]
    have e3 : ∀ l ∈ T, (∏ x ∈ (insert m T).filter (l < ·), (γ - c x))
        • L i l (chainSum c κ L E γ ((insert m T).filter (· < l)) l)
        = (γ - c m) • (∏ x ∈ T.filter (l < ·), (γ - c x))
          • L i l (chainSum c κ L E γ (T.filter (· < l)) l) := by
      intro l hl
      rw [Finset.filter_insert, ite_eq_left (hm l hl), Finset.filter_insert,
        ite_eq_right (not_lt_of_gt (hm l hl)),
        Finset.prod_insert (fun h => hmT (Finset.mem_filter.1 h).1), mul_smul]
    rw [chainSum_insert c κ L E γ hm, ih i, Finset.prod_insert hmT, Finset.sum_insert hmT, e1,
      e2, Finset.prod_empty, one_smul, Finset.sum_congr rfl e3, ← Finset.smul_sum, smul_add,
      smul_add, mul_smul, smul_comm (γ - c m) κ, add_assoc, add_comm (κ • L i m _)]

/-! ### Triangular systems -/

/-- A polynomial in `Ω` times `Ω - c i`, applied to `E i`. -/
theorem aeval_mul_X_sub_C_apply (S : Finset ι) (c : ι → K) (κ : K) (Ω : Module.End K V)
    (L : ι → ι → Module.End K V) (E : ι → V)
    (hcomm : ∀ i ∈ S, ∀ l ∈ S, Commute (L i l) Ω)
    (hT : ∀ i ∈ S, Ω (E i) = c i • E i + κ • ∑ l ∈ S.filter (· < i), L i l (E l))
    {i : ι} (hi : i ∈ S) (P : K[X]) :
    aeval Ω (P * (X - C (c i))) (E i)
      = κ • ∑ l ∈ S.filter (· < i), L i l (aeval Ω P (E l)) := by
  rw [map_mul, map_sub, aeval_X, aeval_C, Module.End.mul_apply, LinearMap.sub_apply,
    Module.algebraMap_end_apply, hT i hi, add_sub_cancel_left, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hc := commute_aeval_right (hcomm i hi l (Finset.mem_filter.1 hl).1) P
  exact (LinearMap.congr_fun hc.eq (E l)).symm

/-- **Cayley–Hamilton for a triangular system**: the product of the factors `Ω - c x` over the
`x ∈ S` up to `i` kills `E i`. -/
theorem aeval_prod_mul_apply_eq_zero (S : Finset ι) (c : ι → K) (κ : K) (Ω : Module.End K V)
    (L : ι → ι → Module.End K V) (E : ι → V)
    (hcomm : ∀ i ∈ S, ∀ l ∈ S, Commute (L i l) Ω)
    (hT : ∀ i ∈ S, Ω (E i) = c i • E i + κ • ∑ l ∈ S.filter (· < i), L i l (E l)) :
    ∀ i ∈ S,
      aeval Ω ((∏ x ∈ S.filter (· < i), (X - C (c x))) * (X - C (c i))) (E i) = 0 := by
  refine induction_filter_lt S fun i hi ih => ?_
  rw [aeval_mul_X_sub_C_apply S c κ Ω L E hcomm hT hi, Finset.sum_eq_zero, smul_zero]
  intro l hl
  rw [prod_filter_lt_split S (fun x => X - C (c x)) hl, map_mul, Module.End.mul_apply, ih l hl,
    map_zero, map_zero]

/-- **The chain sum with a general parameter `γ`**: it is the quotient by `X - C γ` of the
product of the factors `X - C (c x)` over the `x ∈ S` up to `i`, evaluated at `Ω` and applied
to `E i`. -/
theorem chainSum_eq_aeval_divByMonic (S : Finset ι) (c : ι → K) (κ : K) (Ω : Module.End K V)
    (L : ι → ι → Module.End K V) (E : ι → V)
    (hcomm : ∀ i ∈ S, ∀ l ∈ S, Commute (L i l) Ω)
    (hT : ∀ i ∈ S, Ω (E i) = c i • E i + κ • ∑ l ∈ S.filter (· < i), L i l (E l))
    (γ : K) :
    ∀ i ∈ S, chainSum c κ L E γ (S.filter (· < i)) i
      = aeval Ω (((∏ x ∈ S.filter (· < i), (X - C (c x))) * (X - C (c i))) /ₘ (X - C γ))
          (E i) := by
  refine induction_filter_lt S fun i hi ih => ?_
  rw [mul_divByMonic_X_sub_C, X_sub_C_divByMonic_X_sub_C, mul_one, map_add,
    LinearMap.add_apply, aeval_C, Module.algebraMap_end_apply,
    aeval_mul_X_sub_C_apply S c κ Ω L E hcomm hT hi, chainSum_eq, eval_prod_X_sub_C, add_comm]
  congr 2
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_filter.1 hl
  rw [filter_lt_filter_lt S hl'.2, ih l hl, ← map_smul]
  congr 1
  rw [prod_filter_lt_split S (fun x => X - C (c x)) hl,
    mul_divByMonic_X_sub_C (∏ x ∈ (S.filter (· < i)).filter (l < ·), (X - C (c x))), map_add,
    LinearMap.add_apply, map_mul, Module.End.mul_apply,
    aeval_prod_mul_apply_eq_zero S c κ Ω L E hcomm hT l hl'.1, map_zero, zero_add, map_mul,
    aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply, eval_prod_X_sub_C]

/-- **The product of the factors `Ω - c x` over the elements of `S` below `i`, applied to `E i`, is
the chain sum.** -/
theorem chainSum_eq_aeval (S : Finset ι) (c : ι → K) (κ : K) (Ω : Module.End K V)
    (L : ι → ι → Module.End K V) (E : ι → V)
    (hcomm : ∀ i ∈ S, ∀ l ∈ S, Commute (L i l) Ω)
    (hT : ∀ i ∈ S, Ω (E i) = c i • E i + κ • ∑ l ∈ S.filter (· < i), L i l (E l))
    {i : ι} (hi : i ∈ S) :
    aeval Ω (∏ x ∈ S.filter (· < i), (X - C (c x))) (E i)
      = ∑ I ∈ (S.filter (· < i)).powerset,
          (κ ^ I.card * ∏ x ∈ S.filter (· < i) \ I, (c i - c x))
            • chainVec L E i (I.sort (· ≥ ·)) := by
  have h := chainSum_eq_aeval_divByMonic S c κ Ω L E hcomm hT (c i) i hi
  rw [mul_comm (∏ x ∈ S.filter (· < i), (X - C (c x))),
    mul_divByMonic_cancel_left _ (monic_X_sub_C (c i))] at h
  exact h.symm

/-- The same for the elements of `S` above `i`: the chains are increasing. -/
theorem chainSum_eq_aeval_gt (S : Finset ι) (c : ι → K) (κ : K) (Ω : Module.End K V)
    (L : ι → ι → Module.End K V) (E : ι → V)
    (hcomm : ∀ i ∈ S, ∀ l ∈ S, Commute (L i l) Ω)
    (hT : ∀ i ∈ S, Ω (E i) = c i • E i + κ • ∑ l ∈ S.filter (i < ·), L i l (E l))
    {i : ι} (hi : i ∈ S) :
    aeval Ω (∏ x ∈ S.filter (i < ·), (X - C (c x))) (E i)
      = ∑ I ∈ (S.filter (i < ·)).powerset,
          (κ ^ I.card * ∏ x ∈ S.filter (i < ·) \ I, (c i - c x))
            • chainVec L E i (I.sort (· ≤ ·)) :=
  chainSum_eq_aeval (ι := ιᵒᵈ) S c κ Ω L E hcomm hT hi

end OddSingularVector
