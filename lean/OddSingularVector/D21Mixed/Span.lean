/-
The weight space `λ - β` of the Verma module for the Borel subalgebra of `D(2,1;α)` with three odd simple
roots is spanned by the six vectors `f_a f_b f_c v` (`PDm`), `(a, b, c)` a permutation of `(0, 1, 2)`.

* `mem_SpanWDm`: `M(λ)` is spanned by the words in the seven lowering generators (`genL`: `F 0`, `F 1`,
  `F 2`, `f_0`, `f_1`, `f_2`, `f_β`) applied to `v`.
* `classify1_Dm`, `classify2_Dm`, `classify3_Dm`, `wt_sum_le_Dm`: a word of weight `-β` is `f_β`,
  `F_k f_k`, `f_k F_k` or `f_a f_b f_c` with `(a, b, c)` a permutation; with `2 c_k F_k = f_i f_j + f_j f_i`
  and `f_β = F_0 f_0 - f_0 F_0` each of them is in the span of the six vectors (`word_mem_P_Dm`).
* `span_weight_Dm`: every vector of `M(λ)` of weight `λ - β` is `∑_j x_j P_j` (`XvDm`).
-/
import OddSingularVector.D21Mixed.Reflect

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] (α : K)

/-! ### The six vectors -/

section Six

variable {M : Type v} [AddCommGroup M] [Module (UD α) M] [Module K M] [IsScalarTower K (UD α) M]

/-- `f_a f_b f_c X` for `(a, b, c) = (0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)`. -/
def PDm (X : M) : Fin 6 → M :=
  ![genD α (.V (sfDm 0)) • genD α (.V (sfDm 1)) • genD α (.V (sfDm 2)) • X, genD α (.V (sfDm 0)) • genD α (.V (sfDm 2)) • genD α (.V (sfDm 1)) • X, genD α (.V (sfDm 1)) • genD α (.V (sfDm 0)) • genD α (.V (sfDm 2)) • X,
    genD α (.V (sfDm 1)) • genD α (.V (sfDm 2)) • genD α (.V (sfDm 0)) • X, genD α (.V (sfDm 2)) • genD α (.V (sfDm 0)) • genD α (.V (sfDm 1)) • X, genD α (.V (sfDm 2)) • genD α (.V (sfDm 1)) • genD α (.V (sfDm 0)) • X]

/-- `∑_j x_j P_j`. -/
def XvDm (x : Fin 6 → K) (X : M) : M := ∑ j, x j • PDm α X j

theorem XvDm_eq (x : Fin 6 → K) (X : M) : XvDm α x X =
    x 0 • (genD α (.V (sfDm 0)) • genD α (.V (sfDm 1)) • genD α (.V (sfDm 2)) • X) + x 1 • (genD α (.V (sfDm 0)) • genD α (.V (sfDm 2)) • genD α (.V (sfDm 1)) • X)
      + x 2 • (genD α (.V (sfDm 1)) • genD α (.V (sfDm 0)) • genD α (.V (sfDm 2)) • X) + x 3 • (genD α (.V (sfDm 1)) • genD α (.V (sfDm 2)) • genD α (.V (sfDm 0)) • X)
      + x 4 • (genD α (.V (sfDm 2)) • genD α (.V (sfDm 0)) • genD α (.V (sfDm 1)) • X) + x 5 • (genD α (.V (sfDm 2)) • genD α (.V (sfDm 1)) • genD α (.V (sfDm 0)) • X) := by
  simp only [XvDm, Fin.sum_univ_six]
  rfl

theorem XvDm_comb (a b t : K) (y z r : Fin 6 → K) (X : M) :
    XvDm α (fun j => a * y j + b * z j + t * r j) X
      = a • XvDm α y X + b • XvDm α z X + t • XvDm α r X := by
  simp only [XvDm, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_smul, add_smul, mul_smul, mul_smul, mul_smul]

theorem XvDm_smul (t : K) (y : Fin 6 → K) (X : M) :
    XvDm α (fun j => t * y j) X = t • XvDm α y X := by
  simp only [XvDm, Finset.smul_sum, mul_smul]

theorem sgn_perm_Dm {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (j : Fin 3) :
    sgnD K (sfDm a j) + sgnD K (sfDm b j) + sgnD K (sfDm c j) = -1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;>
    simp [sfDm, sgnD] at hab hac hbc ⊢ <;> norm_num

theorem hasWeightD_fff_Dm {lam : Fin 3 → K} {X : M} (hX : HasWeightD α lam X) {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HasWeightD α (shiftD lam (fun _ => true)) (genD α (.V (sfDm a)) • genD α (.V (sfDm b)) • genD α (.V (sfDm c)) • X) := by
  refine hasWeightD_V_Dm α (hasWeightD_V_Dm α (hasWeightD_V_Dm α hX _ _ (fun _ => rfl)) _ _
    (fun _ => rfl)) _ _ (fun j => ?_)
  simp only [shiftD, sgnD_true]
  linear_combination -(sgn_perm_Dm (K := K) hab hac hbc j)

theorem hasWeightD_XvDm {lam : Fin 3 → K} {X : M} (hX : HasWeightD α lam X) (x : Fin 6 → K) :
    HasWeightD α (shiftD lam (fun _ => true)) (XvDm α x X) := by
  have h := fun (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) =>
    hasWeightD_fff_Dm α hX hab hac hbc
  rw [XvDm_eq]
  exact (((((HasWeightD.smul' α (h 0 1 2 (by decide) (by decide) (by decide)) _).add' α
    (HasWeightD.smul' α (h 0 2 1 (by decide) (by decide) (by decide)) _)).add' α
    (HasWeightD.smul' α (h 1 0 2 (by decide) (by decide) (by decide)) _)).add' α
    (HasWeightD.smul' α (h 1 2 0 (by decide) (by decide) (by decide)) _)).add' α
    (HasWeightD.smul' α (h 2 0 1 (by decide) (by decide) (by decide)) _)).add' α
    (HasWeightD.smul' α (h 2 1 0 (by decide) (by decide) (by decide)) _)

/-- `2 c_0 F_0 = f_1 f_2 + f_2 f_1`. -/
theorem FF0_Dm (Y : M) : (2 * cD K α 0) • genD α (.F 0) • Y = genD α (.V (sfDm 1)) • genD α (.V (sfDm 2)) • Y + genD α (.V (sfDm 2)) • genD α (.V (sfDm 1)) • Y := by
  rw [sfDm_1, sfDm_2, vv_gen_Dm α (bD_fB_fC_Dm α) Y]
  abel

/-- `2 c_1 F_1 = f_0 f_2 + f_2 f_0`. -/
theorem FF1_Dm (Y : M) : (2 * cD K α 1) • genD α (.F 1) • Y = genD α (.V (sfDm 0)) • genD α (.V (sfDm 2)) • Y + genD α (.V (sfDm 2)) • genD α (.V (sfDm 0)) • Y := by
  rw [sfDm_0, sfDm_2, vv_gen_Dm α (bD_fA_fC_Dm α) Y]
  abel

/-- `2 c_2 F_2 = f_0 f_1 + f_1 f_0`. -/
theorem FF2_Dm (Y : M) : (2 * cD K α 2) • genD α (.F 2) • Y = genD α (.V (sfDm 0)) • genD α (.V (sfDm 1)) • Y + genD α (.V (sfDm 1)) • genD α (.V (sfDm 0)) • Y := by
  rw [sfDm_0, sfDm_1, vv_gen_Dm α (bD_fA_fB_Dm α) Y]
  abel

theorem upd_sf0_Dm : Function.update (sfDm 0) 0 false = ![false, false, false] := by decide

theorem upd_sf1_Dm : Function.update (sfDm 1) 1 false = ![false, false, false] := by decide

/-- `f_β = F_0 f_0 - f_0 F_0`. -/
theorem fT_eq_Dm (Y : M) : genD α (.V ![false, false, false]) • Y = genD α (.F 0) • genD α (.V (sfDm 0)) • Y - genD α (.V (sfDm 0)) • genD α (.F 0) • Y := by
  rw [F_V_t_Dm α Y (sfDm_self 0), upd_sf0_Dm]
  abel

/-- `f_β = F_1 f_1 - f_1 F_1`. -/
theorem fT_eq1_Dm (Y : M) : genD α (.V ![false, false, false]) • Y = genD α (.F 1) • genD α (.V (sfDm 1)) • Y - genD α (.V (sfDm 1)) • genD α (.F 1) • Y := by
  rw [F_V_t_Dm α Y (sfDm_self 1), upd_sf1_Dm]
  abel

end Six

/-! ### Words in the lowering generators -/

/-- The seven lowering generators: `F 0`, `F 1`, `F 2`, `f_0`, `f_1`, `f_2`, `f_β`. -/
def genL : Fin 7 → GenD :=
  ![.F 0, .F 1, .F 2, .V (sfDm 0), .V (sfDm 1), .V (sfDm 2), .V ![false, false, false]]

/-- The product of the generators along a word. -/
def wordDm : List (Fin 7) → UD α
  | [] => 1
  | y :: l => genD α (genL y) * wordDm l

theorem wordDm_eq : ∀ l : List (Fin 7), wordDm α l = wordD α (l.map genL)
  | [] => rfl
  | y :: l => by rw [wordDm, List.map_cons, wordD, wordDm_eq l]

section Words

variable {M : Type v} [AddCommGroup M] [Module (UD α) M] [Module K M] [IsScalarTower K (UD α) M]

theorem wordDm_one (a : Fin 7) (X : M) : wordDm α [a] • X = genD α (genL a) • X := by
  simp [wordDm]

theorem wordDm_two (a b : Fin 7) (X : M) :
    wordDm α [a, b] • X = genD α (genL a) • genD α (genL b) • X := by
  simp [wordDm, mul_smul]

theorem wordDm_three (a b c : Fin 7) (X : M) :
    wordDm α [a, b, c] • X = genD α (genL a) • genD α (genL b) • genD α (genL c) • X := by
  simp [wordDm, mul_smul]

end Words

theorem neg_cases_Dm : ∀ t : Fin 3 → Bool, posBDm t = false →
    t = ![false, false, false] ∨ t = sfDm 0 ∨ t = sfDm 1 ∨ t = sfDm 2 := by
  decide +kernel

section Verma

variable (lam : Fin 3 → K)

/-- The span of the words in the lowering generators applied to `v`. -/
def SpanWDm : Submodule K (VermaDm α lam) :=
  Submodule.span K (Set.range fun l : List (Fin 7) => wordDm α l • hwvDm α lam)

theorem word_mem_SpanWDm (l : List (Fin 7)) : wordDm α l • hwvDm α lam ∈ SpanWDm α lam :=
  Submodule.subset_span ⟨l, rfl⟩

theorem let_smul_SpanWDm (y : Fin 7) {X : VermaDm α lam} (hX : X ∈ SpanWDm α lam) :
    genD α (genL y) • X ∈ SpanWDm α lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨l, rfl⟩ := hX
    rw [genD_smul_smul]
    exact word_mem_SpanWDm α lam (y :: l)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genD_smul_comm_K]; exact Submodule.smul_mem _ _ hX

theorem span_smul_SpanWDm {X : VermaDm α lam} (hX : ∀ z : GenD, genD α z • X ∈ SpanWDm α lam)
    {u : UD α} (hu : u ∈ Submodule.span K (Set.range (genD α))) : u • X ∈ SpanWDm α lam := by
  induction hu using Submodule.span_induction with
  | mem u hu => obtain ⟨z, rfl⟩ := hu; exact hX z
  | zero => rw [zero_smul]; exact Submodule.zero_mem _
  | add u u' _ _ h h' => rw [add_smul]; exact Submodule.add_mem _ h h'
  | smul c u _ h => rw [smul_assoc]; exact Submodule.smul_mem _ _ h

theorem gen_smul_wordDm : ∀ (l : List (Fin 7)) (z : GenD),
    genD α z • wordDm α l • hwvDm α lam ∈ SpanWDm α lam
  | [], z => by
    have hv : hwvDm α lam ∈ SpanWDm α lam := by
      have := word_mem_SpanWDm α lam []
      rwa [wordDm, one_smul] at this
    rw [wordDm, one_smul]
    cases z with
    | E i => rw [isPrimitiveDm_hwvDm α lam (.E i) trivial]; exact Submodule.zero_mem _
    | F i =>
      fin_cases i
      · have := word_mem_SpanWDm α lam [0]
        rw [wordDm_one] at this
        exact this
      · have := word_mem_SpanWDm α lam [1]
        rw [wordDm_one] at this
        exact this
      · have := word_mem_SpanWDm α lam [2]
        rw [wordDm_one] at this
        exact this
    | H i =>
      rw [hasWeightD_apply α (hasWeightD_hwvDm α lam) i]
      exact Submodule.smul_mem _ _ hv
    | V t =>
      cases ht : posBDm t
      · rcases neg_cases_Dm t ht with rfl | rfl | rfl | rfl
        · have := word_mem_SpanWDm α lam [6]
          rw [wordDm_one] at this
          exact this
        · have := word_mem_SpanWDm α lam [3]
          rw [wordDm_one] at this
          exact this
        · have := word_mem_SpanWDm α lam [4]
          rw [wordDm_one] at this
          exact this
        · have := word_mem_SpanWDm α lam [5]
          rw [wordDm_one] at this
          exact this
      · rw [isPrimitiveDm_hwvDm α lam (.V t) (isPosDm_V ht)]
        exact Submodule.zero_mem _
  | y :: l, z => by
    have ih := gen_smul_wordDm l
    show genD α z • (genD α (genL y) * wordDm α l) • hwvDm α lam ∈ SpanWDm α lam
    rw [mul_smul, smul_smul, genD_mul, add_smul, smul_assoc, mul_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (let_smul_SpanWDm α lam y (ih z)))
      (span_smul_SpanWDm α lam ih (bD_mem_span α z (genL y)))

theorem smul_SpanWDm (u : UD α) {X : VermaDm α lam} (hX : X ∈ SpanWDm α lam) :
    u • X ∈ SpanWDm α lam := by
  obtain ⟨f, rfl⟩ : ∃ f, mkD α f = u := RingQuot.mkAlgHom_surjective K (RelD α) u
  induction f using FreeAlgebra.induction generalizing X with
  | grade0 c =>
    rw [AlgHom.commutes, algebraMap_smul]
    exact Submodule.smul_mem _ _ hX
  | grade1 z =>
    show genD α z • X ∈ SpanWDm α lam
    induction hX using Submodule.span_induction with
    | mem X hX => obtain ⟨l, rfl⟩ := hX; exact gen_smul_wordDm α lam l z
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
    | smul c X _ hX => rw [genD_smul_comm_K]; exact Submodule.smul_mem _ _ hX
  | mul a b ha hb => rw [map_mul (mkD α), mul_smul]; exact ha (hb hX)
  | add a b ha hb => rw [map_add (mkD α), add_smul]; exact Submodule.add_mem _ (ha hX) (hb hX)

/-- **The Verma module is spanned by the words in the lowering generators.** -/
theorem mem_SpanWDm (X : VermaDm α lam) : X ∈ SpanWDm α lam := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ X
  rw [← smul_hwvDm]
  have hv : hwvDm α lam ∈ SpanWDm α lam := by
    have := word_mem_SpanWDm α lam []
    rwa [wordDm, one_smul] at this
  exact smul_SpanWDm α lam u hv

end Verma

/-! ### The words of weight `-β` -/

theorem genL_sum_le : ∀ a : Fin 7, wtGD (genL a) 0 + wtGD (genL a) 1 + wtGD (genL a) 2 ≤ -1 := by
  decide +kernel

theorem wt_sum_le_Dm : ∀ l : List (Fin 7),
    wtLD (l.map genL) 0 + wtLD (l.map genL) 1 + wtLD (l.map genL) 2 ≤ -(l.length : ℤ)
  | [] => by simp [wtLD]
  | y :: l => by
    have h := wt_sum_le_Dm l
    have hy := genL_sum_le y
    simp only [List.map_cons, wtLD, List.length_cons]
    push_cast
    linarith

theorem classify1_Dm : ∀ a : Fin 7, (∀ j : Fin 3, wtLD ([a].map genL) j = -1) → a = 6 := by
  decide +kernel

theorem classify2_Dm : ∀ a b : Fin 7, (∀ j : Fin 3, wtLD ([a, b].map genL) j = -1) →
    [a, b] ∈ ([[0, 3], [1, 4], [2, 5], [3, 0], [4, 1], [5, 2]] : List (List (Fin 7))) := by
  decide +kernel

theorem classify3_Dm : ∀ a b c : Fin 7, (∀ j : Fin 3, wtLD ([a, b, c].map genL) j = -1) →
    [a, b, c] ∈ ([[3, 4, 5], [3, 5, 4], [4, 3, 5], [4, 5, 3], [5, 3, 4], [5, 4, 3]] :
      List (List (Fin 7))) := by
  decide +kernel

section Classify

variable [CharZero K] {α} (hα0 : α ≠ 0) (hα1 : α ≠ -1) (lam : Fin 3 → K)

theorem P_mem_Dm (j : Fin 6) :
    PDm α (hwvDm α lam) j ∈ Submodule.span K (Set.range (PDm α (hwvDm α lam))) :=
  Submodule.subset_span ⟨j, rfl⟩

omit [CharZero K] in
theorem mem_of_two_Dm {S : Submodule K (VermaDm α lam)} {c : K} (hc : c ≠ 0) {Z A B : VermaDm α lam}
    (h : c • Z = A + B) (hA : A ∈ S) (hB : B ∈ S) : Z ∈ S := by
  have e : Z = c⁻¹ • (A + B) := by rw [← h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [e]
  exact S.smul_mem _ (S.add_mem hA hB)

include hα0 hα1

theorem F0f0_mem_Dm : genD α (.F 0) • genD α (.V (sfDm 0)) • hwvDm α lam ∈ Submodule.span K (Set.range (PDm α (hwvDm α lam))) :=
  mem_of_two_Dm lam (mul_ne_zero two_ne_zero (cD0_ne_Dm hα1)) (FF0_Dm α _)
    (P_mem_Dm lam 3) (P_mem_Dm lam 5)

theorem F1f1_mem_Dm : genD α (.F 1) • genD α (.V (sfDm 1)) • hwvDm α lam ∈ Submodule.span K (Set.range (PDm α (hwvDm α lam))) :=
  mem_of_two_Dm lam (mul_ne_zero two_ne_zero cD1_ne_Dm) (FF1_Dm α _)
    (P_mem_Dm lam 1) (P_mem_Dm lam 4)

theorem F2f2_mem_Dm : genD α (.F 2) • genD α (.V (sfDm 2)) • hwvDm α lam ∈ Submodule.span K (Set.range (PDm α (hwvDm α lam))) :=
  mem_of_two_Dm lam (mul_ne_zero two_ne_zero (cD2_ne_Dm hα0)) (FF2_Dm α _)
    (P_mem_Dm lam 0) (P_mem_Dm lam 2)

theorem f0F0_mem_Dm : genD α (.V (sfDm 0)) • genD α (.F 0) • hwvDm α lam ∈ Submodule.span K (Set.range (PDm α (hwvDm α lam))) := by
  have e := congrArg (fun Y => genD α (.V (sfDm 0)) • Y) (FF0_Dm α (hwvDm α lam))
  simp only [smul_add, genD_smul_comm_K] at e
  exact mem_of_two_Dm lam (mul_ne_zero two_ne_zero (cD0_ne_Dm hα1)) e (P_mem_Dm lam 0) (P_mem_Dm lam 1)

theorem f1F1_mem_Dm : genD α (.V (sfDm 1)) • genD α (.F 1) • hwvDm α lam ∈ Submodule.span K (Set.range (PDm α (hwvDm α lam))) := by
  have e := congrArg (fun Y => genD α (.V (sfDm 1)) • Y) (FF1_Dm α (hwvDm α lam))
  simp only [smul_add, genD_smul_comm_K] at e
  exact mem_of_two_Dm lam (mul_ne_zero two_ne_zero cD1_ne_Dm) e (P_mem_Dm lam 2) (P_mem_Dm lam 3)

theorem f2F2_mem_Dm : genD α (.V (sfDm 2)) • genD α (.F 2) • hwvDm α lam ∈ Submodule.span K (Set.range (PDm α (hwvDm α lam))) := by
  have e := congrArg (fun Y => genD α (.V (sfDm 2)) • Y) (FF2_Dm α (hwvDm α lam))
  simp only [smul_add, genD_smul_comm_K] at e
  exact mem_of_two_Dm lam (mul_ne_zero two_ne_zero (cD2_ne_Dm hα0)) e (P_mem_Dm lam 4) (P_mem_Dm lam 5)

theorem fT_mem_Dm : genD α (.V ![false, false, false]) • hwvDm α lam ∈ Submodule.span K (Set.range (PDm α (hwvDm α lam))) := by
  rw [fT_eq_Dm]
  exact Submodule.sub_mem _ (F0f0_mem_Dm hα0 hα1 lam) (f0F0_mem_Dm hα0 hα1 lam)

/-- A word of weight `-β` applied to `v` is in the span of the six vectors. -/
theorem word_mem_P_Dm (l : List (Fin 7)) (hl : ∀ j, wtLD (l.map genL) j = -1) :
    wordDm α l • hwvDm α lam ∈ Submodule.span K (Set.range (PDm α (hwvDm α lam))) := by
  have hsum := wt_sum_le_Dm l
  rw [hl 0, hl 1, hl 2] at hsum
  match l, hl, hsum with
  | [], hl, _ => exact absurd (hl 0) (by simp [wtLD])
  | [a], hl, _ =>
    obtain rfl := classify1_Dm a hl
    rw [wordDm_one]
    exact fT_mem_Dm hα0 hα1 lam
  | [a, b], hl, _ =>
    have h := classify2_Dm a b hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false, List.cons.injEq, and_true] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [wordDm_two]
    · exact F0f0_mem_Dm hα0 hα1 lam
    · exact F1f1_mem_Dm hα0 hα1 lam
    · exact F2f2_mem_Dm hα0 hα1 lam
    · exact f0F0_mem_Dm hα0 hα1 lam
    · exact f1F1_mem_Dm hα0 hα1 lam
    · exact f2F2_mem_Dm hα0 hα1 lam
  | [a, b, c], hl, _ =>
    have h := classify3_Dm a b c hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false, List.cons.injEq, and_true] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rw [wordDm_three]
    · exact P_mem_Dm lam 0
    · exact P_mem_Dm lam 1
    · exact P_mem_Dm lam 2
    · exact P_mem_Dm lam 3
    · exact P_mem_Dm lam 4
    · exact P_mem_Dm lam 5
  | _ :: _ :: _ :: _ :: _, _, hsum =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hsum
    omega

/-- **Every vector of weight `λ - β` is a combination of the six vectors.** -/
theorem span_weight_Dm (w : VermaDm α lam) (hwt : HasWeightD α (shiftD lam (fun _ => true)) w) :
    ∃ x : Fin 6 → K, w = XvDm α x (hwvDm α lam) := by
  have h2 := mem_span_weight α (fun l : List (Fin 7) => wordDm α l • hwvDm α lam)
    (fun l j => lam j + (wtLD (l.map genL) j : K))
    (fun l => by
      simp only [wordDm_eq]
      exact hasWeightD_word α (hasWeightD_hwvDm α lam) _)
    (mem_SpanWDm α lam w) hwt
  have hle : Submodule.span K ((fun l : List (Fin 7) => wordDm α l • hwvDm α lam) ''
      {l | (fun j => lam j + (wtLD (l.map genL) j : K)) = shiftD lam (fun _ => true)}) ≤
      Submodule.span K (Set.range (PDm α (hwvDm α lam))) := by
    rw [Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    refine word_mem_P_Dm hα0 hα1 lam l (fun j => ?_)
    have e := congrFun hl j
    simp only [shiftD, sgnD_true] at e
    have e' : ((wtLD (l.map genL) j : ℤ) : K) = ((-1 : ℤ) : K) := by
      push_cast
      linear_combination e
    exact_mod_cast e'
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hle h2)
  exact ⟨x, hx.symm⟩

end Classify

end OddSingularVector
