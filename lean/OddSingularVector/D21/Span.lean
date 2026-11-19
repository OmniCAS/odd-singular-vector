/-
The weight spaces `λ - β` of the Verma module of `D(2,1;α)` are spanned by at most four vectors.

* `mem_SpanW`: `M(λ)` is spanned by the words in the lowering generators (`F i`, `V t` with
  `t 0 = false`) applied to `v_λ⁺`.
* `mem_span_weight`: a vector of weight `μ` in the span of a family of weight vectors is in the span
  of the members of weight `μ` (independence of the simultaneous generalised eigenspaces).
* `word_mem_T`: a word of `ε_1`-degree `-1` applied to `v_λ⁺` is a combination of the vectors
  `F_1^a F_2^b V(t) v_λ⁺`.
* `weight_space_*`: the vectors of weight `λ - β` for the four odd positive roots.
-/
import OddSingularVector.D21.Exist
import Mathlib.LinearAlgebra.Eigenspace.Pi

set_option linter.unusedSimpArgs false

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] (α : K)

/-! ### Words in the lowering generators -/

/-- The lowering generators: `F i`, and `V t` with `t 0 = false`. -/
def IsNegD : GenD → Prop
  | .F _ => True
  | .V t => t 0 = false
  | _ => False

/-- The product of the generators along a list. -/
def wordD : List GenD → UD α
  | [] => 1
  | x :: l => genD α x * wordD l

/-- The weight of a generator, as an integer vector (`ε_{i+1}(H j) = δ_{ij}`). -/
def wtGD : GenD → Fin 3 → ℤ
  | .E i => fun j => if j = i then 2 else 0
  | .F i => fun j => if j = i then -2 else 0
  | .H _ => fun _ => 0
  | .V t => fun j => if t j then 1 else -1

/-- The weight of a word. -/
def wtLD : List GenD → Fin 3 → ℤ
  | [] => fun _ => 0
  | x :: l => fun j => wtGD x j + wtLD l j

theorem genD_mem_span (z : GenD) : genD α z ∈ Submodule.span K (Set.range (genD α)) :=
  Submodule.subset_span ⟨z, rfl⟩

theorem momU_mem_span (k : Fin 3) (a b : Bool) :
    momU α k a b ∈ Submodule.span K (Set.range (genD α)) := by
  cases a <;> cases b
  · rw [momU_ff]; exact Submodule.smul_mem _ _ (genD_mem_span α _)
  · rw [momU_ft]; exact Submodule.neg_mem _ (genD_mem_span α _)
  · rw [momU_tf]; exact Submodule.neg_mem _ (genD_mem_span α _)
  · rw [momU_tt]; exact Submodule.smul_mem _ _ (genD_mem_span α _)

/-- The brackets are combinations of the generators. -/
theorem bD_mem_span (x y : GenD) : bD α x y ∈ Submodule.span K (Set.range (genD α)) := by
  have g := genD_mem_span α
  have hz : (0 : UD α) ∈ Submodule.span K (Set.range (genD α)) := Submodule.zero_mem _
  have hs : ∀ (c : K) (z : GenD), c • genD α z ∈ Submodule.span K (Set.range (genD α)) :=
    fun c z => Submodule.smul_mem _ _ (g z)
  have hn : ∀ z : GenD, -genD α z ∈ Submodule.span K (Set.range (genD α)) :=
    fun z => Submodule.neg_mem _ (g z)
  cases x <;> cases y
  · rw [bD_E_E]; exact hz
  · rw [bD_E_F]; split_ifs; exacts [g _, hz]
  · rw [bD_E_H]; split_ifs; exacts [hs _ _, hz]
  · rw [bD_E_V]; split_ifs; exacts [hz, g _]
  · rw [bD_F_E]; split_ifs; exacts [hn _, hz]
  · rw [bD_F_F]; exact hz
  · rw [bD_F_H]; split_ifs; exacts [hs _ _, hz]
  · rw [bD_F_V]; split_ifs; exacts [g _, hz]
  · rw [bD_H_E]; split_ifs; exacts [hs _ _, hz]
  · rw [bD_H_F]; split_ifs; exacts [hs _ _, hz]
  · rw [bD_H_H]; exact hz
  · rw [bD_H_V]; exact hs _ _
  · rw [bD_V_E]; split_ifs; exacts [hz, hn _]
  · rw [bD_V_F]; split_ifs; exacts [hn _, hz]
  · rw [bD_V_H]; exact Submodule.neg_mem _ (hs _ _)
  · rw [bD_V_V]
    exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (momU_mem_span α k _ _))

section Verma

variable (lam : Fin 3 → K)

/-- The span of the words in the lowering generators applied to `v_λ⁺`. -/
def SpanW : Submodule K (VermaD α lam) :=
  Submodule.span K {X | ∃ l : List GenD, (∀ x ∈ l, IsNegD x) ∧ X = wordD α l • hwvD α lam}

theorem word_mem_SpanW {l : List GenD} (hl : ∀ x ∈ l, IsNegD x) :
    wordD α l • hwvD α lam ∈ SpanW α lam :=
  Submodule.subset_span ⟨l, hl, rfl⟩

theorem neg_smul_SpanW {y : GenD} (hy : IsNegD y) {X : VermaD α lam} (hX : X ∈ SpanW α lam) :
    genD α y • X ∈ SpanW α lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨l, hl, rfl⟩ := hX
    rw [genD_smul_smul]
    refine word_mem_SpanW α lam (l := y :: l) ?_
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact hl x hx
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genD_smul_comm_K]; exact Submodule.smul_mem _ _ hX

theorem span_smul_SpanW {X : VermaD α lam} (hX : ∀ z : GenD, genD α z • X ∈ SpanW α lam)
    {u : UD α} (hu : u ∈ Submodule.span K (Set.range (genD α))) : u • X ∈ SpanW α lam := by
  induction hu using Submodule.span_induction with
  | mem u hu => obtain ⟨z, rfl⟩ := hu; exact hX z
  | zero => rw [zero_smul]; exact Submodule.zero_mem _
  | add u u' _ _ h h' => rw [add_smul]; exact Submodule.add_mem _ h h'
  | smul c u _ h => rw [smul_assoc]; exact Submodule.smul_mem _ _ h

theorem gen_smul_word : ∀ (l : List GenD), (∀ x ∈ l, IsNegD x) → ∀ z : GenD,
    genD α z • wordD α l • hwvD α lam ∈ SpanW α lam
  | [], _, z => by
    have hv : hwvD α lam ∈ SpanW α lam := by
      have := word_mem_SpanW α lam (l := []) (by simp)
      rwa [wordD, one_smul] at this
    rw [wordD, one_smul]
    cases z with
    | E i => rw [isPrimitiveD_hwvD α lam (.E i) trivial]; exact Submodule.zero_mem _
    | F i =>
      have := word_mem_SpanW α lam (l := [.F i]) (by simp [IsNegD])
      rwa [wordD, wordD, mul_one] at this
    | H i =>
      rw [hasWeightD_apply α (hasWeightD_hwvD α lam) i]
      exact Submodule.smul_mem _ _ hv
    | V t =>
      cases ht : t 0
      · have := word_mem_SpanW α lam (l := [.V t]) (by simp [IsNegD, ht])
        rwa [wordD, wordD, mul_one] at this
      · rw [isPrimitiveD_hwvD α lam (.V t) ht]; exact Submodule.zero_mem _
  | y :: l, hl, z => by
    have hy : IsNegD y := hl y (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l, IsNegD x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have ih := gen_smul_word l hl'
    rw [wordD, mul_smul, smul_smul, genD_mul, add_smul, smul_assoc, mul_smul]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (neg_smul_SpanW α lam hy (ih z)))
      (span_smul_SpanW α lam ih (bD_mem_span α z y))

theorem smul_SpanW (u : UD α) {X : VermaD α lam} (hX : X ∈ SpanW α lam) :
    u • X ∈ SpanW α lam := by
  obtain ⟨f, rfl⟩ : ∃ f, mkD α f = u := RingQuot.mkAlgHom_surjective K (RelD α) u
  induction f using FreeAlgebra.induction generalizing X with
  | grade0 c =>
    rw [AlgHom.commutes, algebraMap_smul]
    exact Submodule.smul_mem _ _ hX
  | grade1 z =>
    show genD α z • X ∈ SpanW α lam
    induction hX using Submodule.span_induction with
    | mem X hX => obtain ⟨l, hl, rfl⟩ := hX; exact gen_smul_word α lam l hl z
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
    | smul c X _ hX => rw [genD_smul_comm_K]; exact Submodule.smul_mem _ _ hX
  | mul a b ha hb => rw [map_mul (mkD α), mul_smul]; exact ha (hb hX)
  | add a b ha hb => rw [map_add (mkD α), add_smul]; exact Submodule.add_mem _ (ha hX) (hb hX)

/-- **The Verma module is spanned by the words in the lowering generators.** -/
theorem mem_SpanW (X : VermaD α lam) : X ∈ SpanW α lam := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ X
  rw [← smul_hwvD]
  have hv : hwvD α lam ∈ SpanW α lam := by
    have := word_mem_SpanW α lam (l := []) (by simp)
    rwa [wordD, one_smul] at this
  exact smul_SpanW α lam u hv

end Verma

/-! ### Separating the weights -/

section Separate

variable {M : Type v} [AddCommGroup M] [Module (UD α) M] [Module K M] [IsScalarTower K (UD α) M]

variable (M) in
/-- The action of an element of `UD α` as a `K`-linear endomorphism. -/
def actEndD (x : UD α) : Module.End K M where
  toFun z := x • z
  map_add' := smul_add x
  map_smul' c z := genD_smul_comm_K α x c z

theorem actEndD_commute (i j : Fin 3) :
    Commute (actEndD α M (genD α (.H i))) (actEndD α M (genD α (.H j))) := by
  refine LinearMap.ext fun z => ?_
  show genD α (.H i) • genD α (.H j) • z = genD α (.H j) • genD α (.H i) • z
  exact smul_comm_of_commute α (commute_H_H α j i) z

theorem HasWeightD.mem_iInf {mu : Fin 3 → K} {z : M} (h : HasWeightD α mu z) :
    z ∈ ⨅ i, (actEndD α M (genD α (.H i))).maxGenEigenspace (mu i) := by
  rw [Submodule.mem_iInf]
  intro i
  refine Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr ?_)
  show genD α (.H i) • z = mu i • z
  exact hasWeightD_apply α h i

/-- A vector of weight `μ` in the span of a family of weight vectors is in the span of the members
of weight `μ`. -/
theorem mem_span_weight {ι : Type*} (f : ι → M) (γ : ι → Fin 3 → K)
    (hf : ∀ i, HasWeightD α (γ i) (f i)) {X : M} (hX : X ∈ Submodule.span K (Set.range f))
    {mu : Fin 3 → K} (hXmu : HasWeightD α mu X) :
    X ∈ Submodule.span K (f '' {i | γ i = mu}) := by
  classical
  have hAB : Submodule.span K (Set.range f) ≤
      Submodule.span K (f '' {i | γ i = mu}) ⊔ Submodule.span K (f '' {i | γ i ≠ mu}) := by
    rw [← Submodule.span_union]
    refine Submodule.span_mono ?_
    rintro z ⟨i, rfl⟩
    by_cases h : γ i = mu
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr ⟨i, h, rfl⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hAB hX)
  let F : Fin 3 → Module.End K M := fun i => actEndD α M (genD α (.H i))
  let W : (Fin 3 → K) → Submodule K M := fun χ => ⨅ i, (F i).maxGenEigenspace (χ i)
  have hind : iSupIndep W :=
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo F
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (actEndD_commute α j i) φ)
  have haW : a ∈ W mu := by
    refine (Submodule.span_le.mpr ?_ : Submodule.span K (f '' {i | γ i = mu}) ≤ W mu) ha
    rintro z ⟨i, hi, rfl⟩
    have h := HasWeightD.mem_iInf α (hf i)
    rw [show γ i = mu from hi] at h
    exact h
  have hbW : b ∈ ⨆ (χ) (_ : χ ≠ mu), W χ := by
    refine (Submodule.span_le.mpr ?_ :
      Submodule.span K (f '' {i | γ i ≠ mu}) ≤ ⨆ (χ) (_ : χ ≠ mu), W χ) hb
    rintro z ⟨i, hi, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hi (HasWeightD.mem_iInf α (hf i)))
  have hbmu : b ∈ W mu := by
    have e : b = X - a := by rw [← hab]; abel
    rw [e]
    exact Submodule.sub_mem _ (HasWeightD.mem_iInf α hXmu) haW
  have hb0 : b = 0 := Submodule.disjoint_def.mp (hind mu) b hbmu hbW
  rw [← hab, hb0, add_zero]
  exact ha

end Separate

/-! ### The weights of the words -/

section Weights

variable {M : Type v} [AddCommGroup M] [Module (UD α) M] [Module K M] [IsScalarTower K (UD α) M]

theorem hasWeightD_gen {mu : Fin 3 → K} {X : M} (hX : HasWeightD α mu X) (x : GenD) :
    HasWeightD α (fun j => mu j + (wtGD x j : K)) (genD α x • X) := by
  intro i
  rw [algebraMap_smul, smul_smul, genD_mul_even α rfl, add_smul, mul_smul,
    hasWeightD_apply α hX, genD_smul_comm_K, add_smul]
  congr 1
  cases x with
  | E j =>
    rw [bD_H_E]; simp only [wtGD]
    by_cases h : i = j
    · subst h; simp [smul_assoc]
    · simp [h]
  | F j =>
    rw [bD_H_F]; simp only [wtGD]
    by_cases h : i = j
    · subst h; simp [smul_assoc]
    · simp [h]
  | H j => rw [bD_H_H]; simp [wtGD]
  | V t =>
    rw [bD_H_V, smul_assoc]; simp only [wtGD, sgnD]
    cases t i <;> simp

theorem hasWeightD_word {mu : Fin 3 → K} {X : M} (hX : HasWeightD α mu X) :
    ∀ l : List GenD, HasWeightD α (fun j => mu j + (wtLD l j : K)) (wordD α l • X)
  | [] => by simpa [wtLD, wordD] using hX
  | x :: l => by
    have h := hasWeightD_gen α (hasWeightD_word hX l) x
    rw [wordD, mul_smul]
    refine h.congr' α ?_
    funext j
    simp only [wtLD, Int.cast_add]
    ring

end Weights

/-! ### Words of `ε_1`-degree `-1` -/

section Classify

variable (lam : Fin 3 → K)

/-- `F_1^a F_2^b V(t) v_λ⁺`. -/
def uD (a b : ℕ) (t : Fin 3 → Bool) : VermaD α lam :=
  genD α (.F 1) ^ a • genD α (.F 2) ^ b • genD α (.V t) • hwvD α lam

/-- The span of the `F_1^a F_2^b v_λ⁺`. -/
def T0D : Submodule K (VermaD α lam) :=
  Submodule.span K (Set.range fun ab : ℕ × ℕ =>
    genD α (.F 1) ^ ab.1 • genD α (.F 2) ^ ab.2 • hwvD α lam)

/-- The span of the `F_1^a F_2^b V(t) v_λ⁺`. -/
def T1D : Submodule K (VermaD α lam) :=
  Submodule.span K (Set.range fun q : ℕ × ℕ × (Fin 3 → Bool) => uD α lam q.1 q.2.1 q.2.2)

theorem F2_pow_F1_pow (a b : ℕ) (Y : VermaD α lam) :
    genD α (.F 2) • genD α (.F 1) ^ a • genD α (.F 2) ^ b • Y
      = genD α (.F 1) ^ a • genD α (.F 2) ^ (b + 1) • Y := by
  rw [smul_comm_of_commute α ((commute_F_F α 1 2).pow_right a), pow_succ', mul_smul]

theorem F1_smul_T0 {X : VermaD α lam} (hX : X ∈ T0D α lam) : genD α (.F 1) • X ∈ T0D α lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hX
    refine Submodule.subset_span ⟨(a + 1, b), ?_⟩
    simp only [pow_succ', mul_smul]
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genD_smul_comm_K]; exact Submodule.smul_mem _ _ hX

theorem F2_smul_T0 {X : VermaD α lam} (hX : X ∈ T0D α lam) : genD α (.F 2) • X ∈ T0D α lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hX
    exact Submodule.subset_span ⟨(a, b + 1), (F2_pow_F1_pow α lam a b _).symm⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genD_smul_comm_K]; exact Submodule.smul_mem _ _ hX

theorem F1_smul_T1 {X : VermaD α lam} (hX : X ∈ T1D α lam) : genD α (.F 1) • X ∈ T1D α lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨⟨a, b, t⟩, rfl⟩ := hX
    refine Submodule.subset_span ⟨(a + 1, b, t), ?_⟩
    simp only [uD, pow_succ', mul_smul]
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genD_smul_comm_K]; exact Submodule.smul_mem _ _ hX

theorem F2_smul_T1 {X : VermaD α lam} (hX : X ∈ T1D α lam) : genD α (.F 2) • X ∈ T1D α lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨⟨a, b, t⟩, rfl⟩ := hX
    exact Submodule.subset_span ⟨(a, b + 1, t), (F2_pow_F1_pow α lam a b _).symm⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genD_smul_comm_K]; exact Submodule.smul_mem _ _ hX

theorem V_smul_F2pow : ∀ (b : ℕ) (t : Fin 3 → Bool),
    genD α (.V t) • genD α (.F 2) ^ b • hwvD α lam ∈ T1D α lam
  | 0, t => Submodule.subset_span ⟨(0, 0, t), by simp [uD]⟩
  | b + 1, t => by
    rw [pow_succ', mul_smul, smul_V_F]
    refine Submodule.add_mem _ ?_ ?_
    · exact F2_smul_T1 α lam (V_smul_F2pow b t)
    · split_ifs
      · exact Submodule.neg_mem _ (V_smul_F2pow b _)
      · exact Submodule.zero_mem _

theorem V_smul_Fpow : ∀ (a b : ℕ) (t : Fin 3 → Bool),
    genD α (.V t) • genD α (.F 1) ^ a • genD α (.F 2) ^ b • hwvD α lam ∈ T1D α lam
  | 0, b, t => by rw [pow_zero, one_smul]; exact V_smul_F2pow α lam b t
  | a + 1, b, t => by
    rw [pow_succ', mul_smul, smul_V_F]
    refine Submodule.add_mem _ ?_ ?_
    · exact F1_smul_T1 α lam (V_smul_Fpow a b t)
    · split_ifs
      · exact Submodule.neg_mem _ (V_smul_Fpow a b _)
      · exact Submodule.zero_mem _

theorem V_smul_T0 (t : Fin 3 → Bool) {X : VermaD α lam} (hX : X ∈ T0D α lam) :
    genD α (.V t) • X ∈ T1D α lam := by
  induction hX using Submodule.span_induction with
  | mem X hX => obtain ⟨⟨a, b⟩, rfl⟩ := hX; exact V_smul_Fpow α lam a b t
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genD_smul_comm_K]; exact Submodule.smul_mem _ _ hX

theorem word_deg : ∀ l : List GenD, (∀ x ∈ l, IsNegD x) →
    wtLD l 0 ≤ 0 ∧ (wtLD l 0 = 0 → wordD α l • hwvD α lam ∈ T0D α lam) ∧
      (wtLD l 0 = -1 → wordD α l • hwvD α lam ∈ T1D α lam)
  | [], _ => by
    refine ⟨by simp [wtLD], fun _ => ?_, fun h => by simp [wtLD] at h⟩
    exact Submodule.subset_span ⟨(0, 0), by simp [wordD]⟩
  | x :: l, hl => by
    have hx : IsNegD x := hl x (List.mem_cons_self ..)
    obtain ⟨ih0, ih1, ih2⟩ := word_deg l (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    rw [wordD, mul_smul]
    cases x with
    | E i => exact False.elim hx
    | H i => exact False.elim hx
    | F i =>
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      · have e : wtLD (.F 0 :: l) 0 = -2 + wtLD l 0 := by simp [wtLD, wtGD]
        rw [e]
        refine ⟨by omega, fun h => by omega, fun h => by omega⟩
      · have e : wtLD (.F 1 :: l) 0 = wtLD l 0 := by simp [wtLD, wtGD]
        rw [e]
        exact ⟨ih0, fun h => F1_smul_T0 α lam (ih1 h), fun h => F1_smul_T1 α lam (ih2 h)⟩
      · have e : wtLD (.F 2 :: l) 0 = wtLD l 0 := by simp [wtLD, wtGD]
        rw [e]
        exact ⟨ih0, fun h => F2_smul_T0 α lam (ih1 h), fun h => F2_smul_T1 α lam (ih2 h)⟩
    | V t =>
      have ht : t 0 = false := hx
      have e : wtLD (.V t :: l) 0 = -1 + wtLD l 0 := by simp [wtLD, wtGD, ht]
      rw [e]
      exact ⟨by omega, fun h => by omega, fun h => V_smul_T0 α lam t (ih1 (by omega))⟩

end Classify

end OddSingularVector
