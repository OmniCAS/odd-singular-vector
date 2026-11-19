/-
The weight spaces `λ - β` of the Verma module of `D(2,1;α)`, explicitly.

For the four odd positive roots `β = ε_1 ± ε_2 ± ε_3` (`s = (+, ±, ±)`), every vector of weight
`λ - β` of `M(λ)` is a combination of the vectors `uD a b t = F_1^a F_2^b V(t) v_λ⁺` that occur in
the expansion of `W(λ)` (`weight_space_ff`, `_tf`, `_ft`, `_tt`).
-/
import OddSingularVector.D21.Span

set_option linter.unusedSimpArgs false

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] [CharZero K] (α : K) (lam : Fin 3 → K)

theorem hasWeightD_Fpow {M : Type v} [AddCommGroup M] [Module (UD α) M] [Module K M]
    [IsScalarTower K (UD α) M] {mu : Fin 3 → K} {X : M} (hX : HasWeightD α mu X) (j : Fin 3) :
    ∀ a : ℕ, HasWeightD α (fun i => mu i - if i = j then 2 * (a : K) else 0)
      (genD α (.F j) ^ a • X)
  | 0 => by simpa using hX
  | a + 1 => by
    rw [pow_succ', mul_smul]
    refine (hasWeightD_F α (hasWeightD_Fpow hX j a) j).congr' α ?_
    funext i
    split_ifs <;> push_cast <;> ring

/-- The weight of `uD a b t`. -/
def wtU (a b : ℕ) (t : Fin 3 → Bool) : Fin 3 → K := fun i =>
  lam i + sgnD K (t i) - (if i = 2 then 2 * (b : K) else 0) - (if i = 1 then 2 * (a : K) else 0)

theorem hasWeightD_uD (a b : ℕ) (t : Fin 3 → Bool) :
    HasWeightD α (wtU lam a b t) (uD α lam a b t) :=
  hasWeightD_Fpow α (hasWeightD_Fpow α (hasWeightD_V α (hasWeightD_hwvD α lam) t) 2 b) 1 a

theorem mem_T1_of_weight {s : Fin 3 → Bool} (hs0 : s 0 = true) {X : VermaD α lam}
    (hX : HasWeightD α (shiftD lam s) X) : X ∈ T1D α lam := by
  have hmem := mem_SpanW α lam X
  let f : {l : List GenD // ∀ x ∈ l, IsNegD x} → VermaD α lam := fun l => wordD α l.1 • hwvD α lam
  have hS : SpanW α lam = Submodule.span K (Set.range f) := by
    unfold SpanW
    congr 1
    ext Y
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨l, hl⟩, rfl⟩
    · rintro ⟨⟨l, hl⟩, rfl⟩
      exact ⟨l, hl, rfl⟩
  rw [hS] at hmem
  have h := mem_span_weight α f (fun l j => lam j + (wtLD l.1 j : K))
    (fun l => hasWeightD_word α (hasWeightD_hwvD α lam) l.1) hmem hX
  refine (Submodule.span_le.mpr ?_) h
  rintro Y ⟨⟨l, hl⟩, hlw, rfl⟩
  have h0 := congrFun hlw 0
  simp only [shiftD, hs0, sgnD, ite_true] at h0
  have e : ((wtLD l 0 : ℤ) : K) = ((-1 : ℤ) : K) := by
    push_cast
    linear_combination h0
  exact (word_deg α lam l hl).2.2 (by exact_mod_cast e)

/-- The possible components of `uD a b t` of weight `λ - β` in the coordinate `i = 1, 2`. -/
theorem solve_comp {tb σ : Bool} {a : ℕ} (h : sgnD K tb - 2 * (a : K) = -sgnD K σ) :
    (σ = true ∧ tb = true ∧ a = 1) ∨ (σ = true ∧ tb = false ∧ a = 0) ∨
      (σ = false ∧ tb = true ∧ a = 0) := by
  cases tb <;> cases σ <;> simp only [sgnD, ite_true, Bool.false_eq_true, ite_false] at h
  · exfalso
    have : (a : K) + 1 = 0 := by linear_combination -h / 2
    exact Nat.cast_add_one_ne_zero a this
  · right; left
    refine ⟨rfl, rfl, ?_⟩
    have : (a : K) = 0 := by linear_combination -h / 2
    exact_mod_cast this
  · right; right
    refine ⟨rfl, rfl, ?_⟩
    have : (a : K) = 0 := by linear_combination -h / 2
    exact_mod_cast this
  · left
    refine ⟨rfl, rfl, ?_⟩
    have : (a : K) = 1 := by linear_combination -h / 2
    exact_mod_cast this

/-- A vector of weight `λ - β` is a combination of the `uD a b t` with the conditions of
`solve_comp`. -/
theorem mem_span_uD {s : Fin 3 → Bool} (hs0 : s 0 = true) {X : VermaD α lam}
    (hX : HasWeightD α (shiftD lam s) X) :
    X ∈ Submodule.span K ((fun q : ℕ × ℕ × (Fin 3 → Bool) => uD α lam q.1 q.2.1 q.2.2) ''
      {q | q.2.2 = ![false, q.2.2 1, q.2.2 2] ∧
        ((s 1 = true ∧ q.2.2 1 = true ∧ q.1 = 1) ∨ (s 1 = true ∧ q.2.2 1 = false ∧ q.1 = 0) ∨
          (s 1 = false ∧ q.2.2 1 = true ∧ q.1 = 0)) ∧
        ((s 2 = true ∧ q.2.2 2 = true ∧ q.2.1 = 1) ∨ (s 2 = true ∧ q.2.2 2 = false ∧ q.2.1 = 0) ∨
          (s 2 = false ∧ q.2.2 2 = true ∧ q.2.1 = 0))}) := by
  have h1 := mem_T1_of_weight α lam hs0 hX
  have h := mem_span_weight α (fun q : ℕ × ℕ × (Fin 3 → Bool) => uD α lam q.1 q.2.1 q.2.2)
    (fun q => wtU lam q.1 q.2.1 q.2.2) (fun q => hasWeightD_uD α lam q.1 q.2.1 q.2.2) h1 hX
  refine Submodule.span_mono ?_ h
  rintro Y ⟨⟨a, b, t⟩, hq, rfl⟩
  refine ⟨(a, b, t), ?_, rfl⟩
  have e0 := congrFun hq 0
  have e1 := congrFun hq 1
  have e2 := congrFun hq 2
  simp only [wtU, shiftD, hs0] at e0 e1 e2
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 1 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_true, ite_false,
    sub_zero] at e0 e1 e2
  have ht0 : t 0 = false := by
    cases h : t 0
    · rfl
    · rw [h] at e0
      simp only [sgnD, ite_true] at e0
      exfalso
      have : (2 : K) = 0 := by linear_combination e0
      exact two_ne_zero this
  refine ⟨?_, solve_comp (by linear_combination e1), solve_comp (by linear_combination e2)⟩
  funext k
  fin_cases k
  · exact ht0
  · rfl
  · rfl

/-! ### The four weight spaces -/

theorem uD_mem_pair {a b : ℕ} {t : Fin 3 → Bool} {P : (ℕ × ℕ × (Fin 3 → Bool)) → Prop}
    {S : Set (VermaD α lam)} (h : ∀ q, P q → uD α lam q.1 q.2.1 q.2.2 ∈ S) (hq : P (a, b, t)) :
    uD α lam a b t ∈ S := h (a, b, t) hq

theorem weight_space_ff {X : VermaD α lam} (hX : HasWeightD α (shiftD lam ![true, false, false]) X) :
    ∃ c : K, X = c • uD α lam 0 0 ![false, true, true] := by
  have h := mem_span_uD α lam rfl hX
  have h2 : X ∈ Submodule.span K (
      {uD α lam 0 0 ![false, true, true]}) := by
    refine Submodule.span_mono ?_ h
    rintro Y ⟨⟨a, b, t⟩, ⟨ht, h1, h3⟩, rfl⟩
    dsimp only at ht h1 h3
    rw [show (![true, false, false] : Fin 3 → Bool) 1 = false from rfl] at h1
    rw [show (![true, false, false] : Fin 3 → Bool) 2 = false from rfl] at h3
    simp only [Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and, false_and,
      false_or, or_false, and_false] at h1 h3
    obtain ⟨ht1, rfl⟩ := h1
    obtain ⟨ht2, rfl⟩ := h3
    rw [ht, ht1, ht2]
    rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h2
  exact ⟨c, hc.symm⟩

theorem weight_space_tf {X : VermaD α lam} (hX : HasWeightD α (shiftD lam ![true, true, false]) X) :
    ∃ c d : K, X = c • uD α lam 1 0 ![false, true, true] + d • uD α lam 0 0 ![false, false, true] := by
  have h := mem_span_uD α lam rfl hX
  have h2 : X ∈ Submodule.span K (
      {uD α lam 1 0 ![false, true, true], uD α lam 0 0 ![false, false, true]}) := by
    refine Submodule.span_mono ?_ h
    rintro Y ⟨⟨a, b, t⟩, ⟨ht, h1, h3⟩, rfl⟩
    dsimp only at ht h1 h3
    rw [show (![true, true, false] : Fin 3 → Bool) 1 = true from rfl] at h1
    rw [show (![true, true, false] : Fin 3 → Bool) 2 = false from rfl] at h3
    simp only [Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and, false_and,
      false_or, or_false, and_false] at h1 h3
    obtain ⟨ht2, rfl⟩ := h3
    rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩
    · left; rw [ht, ht1, ht2]
    · right; rw [ht, ht1, ht2]; rfl
  obtain ⟨c, z, hz, e⟩ := Submodule.mem_span_insert.mp h2
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨c, d, e⟩

theorem weight_space_ft {X : VermaD α lam} (hX : HasWeightD α (shiftD lam ![true, false, true]) X) :
    ∃ c d : K, X = c • uD α lam 0 1 ![false, true, true] + d • uD α lam 0 0 ![false, true, false] := by
  have h := mem_span_uD α lam rfl hX
  have h2 : X ∈ Submodule.span K (
      {uD α lam 0 1 ![false, true, true], uD α lam 0 0 ![false, true, false]}) := by
    refine Submodule.span_mono ?_ h
    rintro Y ⟨⟨a, b, t⟩, ⟨ht, h1, h3⟩, rfl⟩
    dsimp only at ht h1 h3
    rw [show (![true, false, true] : Fin 3 → Bool) 1 = false from rfl] at h1
    rw [show (![true, false, true] : Fin 3 → Bool) 2 = true from rfl] at h3
    simp only [Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and, false_and,
      false_or, or_false, and_false] at h1 h3
    obtain ⟨ht1, rfl⟩ := h1
    rcases h3 with ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩
    · left; rw [ht, ht1, ht2]
    · right; rw [ht, ht1, ht2]; rfl
  obtain ⟨c, z, hz, e⟩ := Submodule.mem_span_insert.mp h2
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨c, d, e⟩

theorem weight_space_tt {X : VermaD α lam} (hX : HasWeightD α (shiftD lam ![true, true, true]) X) :
    ∃ c₁ c₂ c₃ c₄ : K, X = c₁ • uD α lam 1 1 ![false, true, true]
      + c₂ • uD α lam 0 1 ![false, false, true] + c₃ • uD α lam 1 0 ![false, true, false]
      + c₄ • uD α lam 0 0 ![false, false, false] := by
  have h := mem_span_uD α lam rfl hX
  have h2 : X ∈ Submodule.span K (
      {uD α lam 1 1 ![false, true, true], uD α lam 0 1 ![false, false, true],
        uD α lam 1 0 ![false, true, false], uD α lam 0 0 ![false, false, false]}) := by
    refine Submodule.span_mono ?_ h
    rintro Y ⟨⟨a, b, t⟩, ⟨ht, h1, h3⟩, rfl⟩
    dsimp only at ht h1 h3
    rw [show (![true, true, true] : Fin 3 → Bool) 1 = true from rfl] at h1
    rw [show (![true, true, true] : Fin 3 → Bool) 2 = true from rfl] at h3
    simp only [Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and, false_and,
      false_or, or_false, and_false] at h1 h3
    rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ <;> rcases h3 with ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩
    · left; rw [ht, ht1, ht2]
    · right; right; left; rw [ht, ht1, ht2]
    · right; left; rw [ht, ht1, ht2]
    · right; right; right; rw [ht, ht1, ht2]; rfl
  obtain ⟨c₁, z, hz, e⟩ := Submodule.mem_span_insert.mp h2
  obtain ⟨c₂, z', hz', e'⟩ := Submodule.mem_span_insert.mp hz
  obtain ⟨c₃, z'', hz'', e''⟩ := Submodule.mem_span_insert.mp hz'
  obtain ⟨c₄, rfl⟩ := Submodule.mem_span_singleton.mp hz''
  refine ⟨c₁, c₂, c₃, c₄, ?_⟩
  rw [e, e', e'']
  abel

end OddSingularVector
