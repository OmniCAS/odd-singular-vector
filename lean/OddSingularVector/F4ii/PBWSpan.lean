/-
**Poincaré–Birkhoff–Witt spanning for the Verma module of `F(4)`, row (ii), in the degrees `0` and `-1`.**
This follows `F4/PBWSpan.lean`.

The degree of a weight `μ` of `M(λ)` is `2 (μ(T 0 0) - λ(T 0 0))`, twice the change of the coefficient of
`ε_1`; the lowering generators have the degrees `0` (the `yFii k`), `-1` (the `vLowFii b d`) and `-2`
(`T 1 0`, `T 2 0`, `Rm 0`, `Q 0 1`, `Q 0 2`). (`wZF 0`, twice the `T 0 0`-coordinate of the weight, is `0`,
`-1`, `-2` on them.)

* `wordYFii`, `sortYFii`, `wordYFii_perm`: words in the `yFii k`; two words with the same letters differ by
  shorter words, since `[yFii a, yFii b]` is a combination of the `yFii k` (`comm_yFii`, a kernel check of
  the table); so every word is a combination of ordered monomials (`wordYFii_mem_SQFii`).
* `T0Fii lam`, `T1Fii lam`: the spans of the `QuFii K n • v_λ` and of the
  `vLowFii b d • QuFii K n • v_λ`; the `yFii k` preserve both (`[yFii k, vLowFii b d]` is a combination of
  the `vLowFii b' d'`), and the `vLowFii b d` map the first into the second.
* `word_degFii`: a word in the lowering generators applied to `v_λ` has degree `≤ 0`, lies in `T0Fii` in
  the degree `0` and in `T1Fii` in the degree `-1`.
* `hasWeightF_QuFii`, `hasWeightF_VQuFii`: the weights of the two families.
* `pbwFii_span_deg0`, `pbwFii_span_deg1`: **a vector of weight `μ` with `μ(T 0 0) = λ(T 0 0)` (resp.
  `λ(T 0 0) - ½`) is a combination of the `QuFii K n • v_λ` (resp. `vLowFii b d • QuFii K n • v_λ`) of
  weight `μ`.**
-/
import OddSingularVector.F4ii.PBWWord

namespace OddSingularVector

open Finset

universe u

/-! ### The brackets of the degree-0 lowering letters -/

/-- The positions (of row (i)) of the `yFii k`. -/
def yPosLFii : List ℕ := (List.finRange 5).map fun k => posNF (yFii k)

/-- `[yFii a, yFii b]` is a combination of the `yFii k`: a check of the table. -/
theorem chk_yyFii : yPosLFii.all (fun m => yPosLFii.all fun n =>
    (brNF m n).all fun p => yPosLFii.contains p.1) = true := by
  decide +kernel

theorem exists_mem_brNFii {x y z : GenF} (h : bcF x y z ≠ 0) :
    ∃ p ∈ brNF (posNF x) (posNF y), p.1 = posNF z := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  exact h (by simp [bcF, bZF, cfF_eq_zero hc])

theorem bcF_yyFii {a b : Fin 5} {z : GenF} (h : bcF (yFii a) (yFii b) z ≠ 0) : ∃ k, z = yFii k := by
  obtain ⟨p, hp, e⟩ := exists_mem_brNFii h
  have k := chk_yyFii
  simp only [List.all_eq_true, List.contains_iff_mem] at k
  have hm := k _ (List.mem_map_of_mem (List.mem_finRange a)) _
    (List.mem_map_of_mem (List.mem_finRange b)) p hp
  obtain ⟨j, _, hj⟩ := List.mem_map.mp hm
  exact ⟨j, posNF_injective (e.symm.trans hj.symm)⟩

theorem bcF_yVFii {k : Fin 5} {b : Bool × Bool} {d : Bool} {z : GenF}
    (h : bcF (yFii k) (vLowFii b d) z ≠ 0) : ∃ b' d', z = vLowFii b' d' := by
  have hp := bcF_parity h
  rw [gparF_yFii, gparF_vLowFii] at hp
  have hl := bcF_lowerFii (isLowFii_yFii k) h
  have hlow : IsLowFii z :=
    (isLowFii_iff z).mpr (le_trans ((isLowFii_iff _).mp (isLowFii_vLowFii b d)) hl.le)
  rcases z with g | _ | _ | _ | ⟨t, d'⟩
  · simp [gparF] at hp
  · simp [gparF] at hp
  · simp [gparF] at hp
  · simp [gparF] at hp
  · simp only [IsLowFii] at hlow
    exact ⟨(t 1, t 2), d', V_eq_vLowFii hlow d'⟩

section Alg

variable {K : Type u} [Field K]

/-- The commutator of two `yFii` is a combination of the `yFii k`. -/
theorem comm_yFii [CharZero K] (a b : Fin 5) :
    genF K (yFii a) * genF K (yFii b) - genF K (yFii b) * genF K (yFii a)
      ∈ Submodule.span K (Set.range fun k => genF K (yFii k)) := by
  rw [genF_mul, sgF_yFii_left, one_smul, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun z _ => ?_
  by_cases h : bcF (yFii a) (yFii b) z = 0
  · rw [h, Rat.cast_zero, zero_smul]
    exact Submodule.zero_mem _
  · obtain ⟨k, rfl⟩ := bcF_yyFii h
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-! ### Words in the `yFii k` -/

variable (K) in
/-- The product along a word in the `yFii k`. -/
def wordYFii (L : List (Fin 5)) : UF4 K := (L.map fun k => genF K (yFii k)).prod

theorem wordYFii_nil : wordYFii K [] = 1 := rfl

theorem wordYFii_cons (k : Fin 5) (L : List (Fin 5)) :
    wordYFii K (k :: L) = genF K (yFii k) * wordYFii K L := by
  simp only [wordYFii, List.map_cons, List.prod_cons]

theorem wordYFii_append (L L' : List (Fin 5)) :
    wordYFii K (L ++ L') = wordYFii K L * wordYFii K L' := by
  simp only [wordYFii, List.map_append, List.prod_append]

theorem wordYFii_replicate (m : ℕ) (k : Fin 5) :
    wordYFii K (List.replicate m k) = genF K (yFii k) ^ m := by
  simp only [wordYFii, List.map_replicate, List.prod_replicate]

/-- The ordered word with the exponents `n`. -/
def sortYFii (n : Fin 5 → ℕ) : List (Fin 5) :=
  List.replicate (n 0) 0 ++ List.replicate (n 1) 1 ++ List.replicate (n 2) 2 ++
    List.replicate (n 3) 3 ++ List.replicate (n 4) 4

theorem wordYFii_sortYFii (n : Fin 5 → ℕ) : wordYFii K (sortYFii n) = QuFii K n := by
  simp only [sortYFii, wordYFii_append, wordYFii_replicate, QuFii]

theorem perm_sortYFii (L : List (Fin 5)) : L.Perm (sortYFii fun k => L.count k) := by
  rw [List.perm_iff_count]
  intro a
  fin_cases a <;> simp [sortYFii, List.count_append, List.count_replicate]

variable (K) in
/-- The span of the words of length at most `k` in the `yFii`. -/
def WdYFii (k : ℕ) : Submodule K (UF4 K) :=
  Submodule.span K {x | ∃ L : List (Fin 5), L.length ≤ k ∧ x = wordYFii K L}

theorem gen_mul_WdYFii (a : Fin 5) (k : ℕ) {x : UF4 K} (hx : x ∈ WdYFii K k) :
    genF K (yFii a) * x ∈ WdYFii K (k + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, rfl⟩ := hx
    refine Submodule.subset_span ⟨a :: L, ?_, (wordYFii_cons a L).symm⟩
    rw [List.length_cons]
    omega
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

theorem span_mul_WdYFii {y : UF4 K}
    (hy : y ∈ Submodule.span K (Set.range fun k => genF K (yFii k)))
    {k : ℕ} {x : UF4 K} (hx : x ∈ WdYFii K k) : y * x ∈ WdYFii K (k + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact gen_mul_WdYFii a k hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- Two words with the same letters differ by a combination of shorter words. -/
theorem wordYFii_perm [CharZero K] {L L' : List (Fin 5)} (h : L.Perm L') :
    wordYFii K L - wordYFii K L' ∈ WdYFii K (L.length - 1) := by
  induction h with
  | nil =>
    rw [sub_self]
    exact Submodule.zero_mem _
  | @cons x l₁ l₂ p ih =>
    rw [wordYFii_cons, wordYFii_cons, ← mul_sub]
    cases l₁ with
    | nil =>
      have e : l₂ = [] := List.perm_nil.mp p.symm
      subst e
      rw [sub_self, mul_zero]
      exact Submodule.zero_mem _
    | cons a l =>
      have := gen_mul_WdYFii x _ ih
      have e : (a :: l).length - 1 + 1 = (x :: a :: l).length - 1 := by
        simp only [List.length_cons]
        omega
      rwa [e] at this
  | swap x y l =>
    have hl : wordYFii K l ∈ WdYFii K l.length := Submodule.subset_span ⟨l, le_refl _, rfl⟩
    rw [wordYFii_cons, wordYFii_cons, wordYFii_cons, wordYFii_cons, ← mul_assoc, ← mul_assoc,
      ← sub_mul]
    have := span_mul_WdYFii (comm_yFii (K := K) y x) hl
    have e : l.length + 1 = (y :: x :: l).length - 1 := by
      simp only [List.length_cons]
      omega
    rwa [e] at this
  | @trans l₁ l₂ l₃ p₁ _ ih₁ ih₂ =>
    have e : wordYFii K l₁ - wordYFii K l₃
        = (wordYFii K l₁ - wordYFii K l₂) + (wordYFii K l₂ - wordYFii K l₃) := by abel
    rw [e]
    refine Submodule.add_mem _ ih₁ ?_
    rwa [p₁.length_eq.symm] at ih₂

variable (K) in
/-- The span of the ordered monomials. -/
def SQFii : Submodule K (UF4 K) := Submodule.span K (Set.range (QuFii K))

/-- **PBW spanning in `U` of the degree-0 lowering subalgebra**: every word in the `yFii k` is a
combination of ordered monomials. -/
theorem wordYFii_mem_SQFii [CharZero K] : ∀ (n : ℕ) (L : List (Fin 5)), L.length = n →
    wordYFii K L ∈ SQFii K := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have hL : L = [] := List.length_eq_zero_iff.mp hn
      subst hL
      rw [wordYFii_nil, ← QuFii_zero]
      exact Submodule.subset_span ⟨_, rfl⟩
    have h1 : wordYFii K (sortYFii fun k => L.count k) ∈ SQFii K := by
      rw [wordYFii_sortYFii]
      exact Submodule.subset_span ⟨_, rfl⟩
    have h2 : wordYFii K L - wordYFii K (sortYFii fun k => L.count k) ∈ SQFii K := by
      have hd := wordYFii_perm (K := K) (perm_sortYFii L)
      refine (Submodule.span_le.mpr ?_ : WdYFii K (L.length - 1) ≤ SQFii K) hd
      rintro x ⟨L₂, hL₂, rfl⟩
      exact ih L₂.length (by omega) L₂ rfl
    have e : wordYFii K L = wordYFii K (sortYFii fun k => L.count k)
        + (wordYFii K L - wordYFii K (sortYFii fun k => L.count k)) := by abel
    rw [e]
    exact Submodule.add_mem _ h1 h2

theorem yFii_mul_QuFii_mem [CharZero K] (k : Fin 5) (n : Fin 5 → ℕ) :
    genF K (yFii k) * QuFii K n ∈ SQFii K := by
  rw [← wordYFii_sortYFii, ← wordYFii_cons]
  exact wordYFii_mem_SQFii _ _ rfl

end Alg

/-! ### The spans of degree `0` and `-1` -/

section Verma

variable {K : Type u} [Field K] (lam : Fin 4 → K)

/-- The span of the `QuFii K n • v_λ`. -/
def T0Fii : Submodule K (VermaFii lam) :=
  Submodule.span K (Set.range fun n : Fin 5 → ℕ => QuFii K n • hwvFii lam)

/-- The span of the `vLowFii b d • QuFii K n • v_λ`. -/
def T1Fii : Submodule K (VermaFii lam) :=
  Submodule.span K (Set.range fun q : (Bool × Bool) × Bool × (Fin 5 → ℕ) =>
    genF K (vLowFii q.1 q.2.1) • QuFii K q.2.2 • hwvFii lam)

theorem SQFii_smul_hwvFii {u : UF4 K} (hu : u ∈ SQFii K) : u • hwvFii lam ∈ T0Fii lam := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨n, rfl⟩ := hu
    exact Submodule.subset_span ⟨n, rfl⟩
  | zero => rw [zero_smul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_smul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_assoc]; exact Submodule.smul_mem _ c ha

theorem yFii_smul_T0Fii [CharZero K] (k : Fin 5) {X : VermaFii lam} (hX : X ∈ T0Fii lam) :
    genF K (yFii k) • X ∈ T0Fii lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨n, rfl⟩ := hX
    rw [smul_smul]
    exact SQFii_smul_hwvFii lam (yFii_mul_QuFii_mem k n)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genF_smul_comm_KF]; exact Submodule.smul_mem _ _ hX

theorem V_smul_T0Fii (b : Bool × Bool) (d : Bool) {X : VermaFii lam} (hX : X ∈ T0Fii lam) :
    genF K (vLowFii b d) • X ∈ T1Fii lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨n, rfl⟩ := hX
    exact Submodule.subset_span ⟨(b, d, n), rfl⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genF_smul_comm_KF]; exact Submodule.smul_mem _ _ hX

theorem yFii_smul_T1Fii [CharZero K] (k : Fin 5) {X : VermaFii lam} (hX : X ∈ T1Fii lam) :
    genF K (yFii k) • X ∈ T1Fii lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨⟨b, d, n⟩, rfl⟩ := hX
    show genF K (yFii k) • genF K (vLowFii b d) • QuFii K n • hwvFii lam ∈ T1Fii lam
    rw [smul_smul, genF_mul, sgF_yFii_left, one_smul, add_smul, mul_smul, Finset.sum_smul]
    refine Submodule.add_mem _ (V_smul_T0Fii lam b d (yFii_smul_T0Fii lam k
      (Submodule.subset_span ⟨n, rfl⟩))) (Submodule.sum_mem _ fun z _ => ?_)
    by_cases h : bcF (yFii k) (vLowFii b d) z = 0
    · rw [h, Rat.cast_zero, zero_smul, zero_smul]
      exact Submodule.zero_mem _
    · obtain ⟨b', d', rfl⟩ := bcF_yVFii h
      rw [smul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b', d', n), rfl⟩)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genF_smul_comm_KF]; exact Submodule.smul_mem _ _ hX

/-- A word in the lowering generators of row (ii) applied to `v_λ` has degree `≤ 0` (`wtLF l 0` is
twice the `T 0 0`-coordinate of its weight); in the degree `0` it lies in `T0Fii`, in the degree `-1`
in `T1Fii`. -/
theorem word_degFii [CharZero K] : ∀ l : List GenF, (∀ x ∈ l, IsLowFii x) →
    wtLF l 0 ≤ 0 ∧ (wtLF l 0 = 0 → wordF K l • hwvFii lam ∈ T0Fii lam) ∧
      (wtLF l 0 = -1 → wordF K l • hwvFii lam ∈ T1Fii lam)
  | [], _ => by
    refine ⟨by simp [wtLF], fun _ => ?_, fun h => by simp [wtLF] at h⟩
    rw [wordF_nil]
    exact Submodule.subset_span ⟨fun _ => 0, by
      show QuFii K (fun _ => 0) • hwvFii lam = _
      rw [QuFii_zero]⟩
  | x :: l, hl => by
    obtain ⟨ih0, ih1, ih2⟩ := word_degFii l (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have e : wtLF (x :: l) 0 = wZF 0 (posNF x) + wtLF l 0 := wtLF_cons x l 0
    rw [wordF_cons, mul_smul, e]
    rcases isLowFii_cases (hl x List.mem_cons_self) with ⟨k, rfl⟩ | ⟨b, d, rfl⟩ | h2
    · rw [wZF_zero_yFii, zero_add]
      exact ⟨ih0, fun h => yFii_smul_T0Fii lam k (ih1 h), fun h => yFii_smul_T1Fii lam k (ih2 h)⟩
    · rw [wZF_zero_vLowFii]
      exact ⟨by omega, fun h => by omega, fun h => V_smul_T0Fii lam b d (ih1 (by omega))⟩
    · rw [h2]
      exact ⟨by omega, fun h => by omega, fun h => by omega⟩

/-! ### The weights of the two families -/

/-- **The weight of `QuFii K n • v_λ`** is `λ + ∑ n_k wt(yFii k)`. -/
theorem hasWeightF_QuFii [CharZero K] (n : Fin 5 → ℕ) :
    HasWeightF (fun i => lam i + (wtNFii n i : K)) (QuFii K n • hwvFii lam) :=
  hasWeightF_QuFii_smul (pbwFii_hasWeight_hwv lam) n

/-- **The weight of `vLowFii b d • QuFii K n • v_λ`** is `λ + wt(vLowFii b d) + ∑ n_k wt(yFii k)`. -/
theorem hasWeightF_VQuFii [CharZero K] (b : Bool × Bool) (d : Bool) (n : Fin 5 → ℕ) :
    HasWeightF (fun i => lam i + (wt2VFii b d i : K) / 2 + (wtNFii n i : K))
      (genF K (vLowFii b d) • QuFii K n • hwvFii lam) := by
  refine (hasWeightF_genF (hasWeightF_QuFii lam n) (vLowFii b d)).congrF ?_
  funext i
  rw [wtStF_vLowFii]
  ring

/-! ### Spanning -/

theorem mem_span_words_weightFii [CharZero K] {mu : Fin 4 → K} {X : VermaFii lam}
    (hX : HasWeightF mu X) :
    X ∈ Submodule.span K
      ((fun l : {l : List GenF // ∀ x ∈ l, IsLowFii x} => wordF K l.1 • hwvFii lam)
        '' {l | (fun i => lam i + (wtLF l.1 i : K) / 2) = mu}) := by
  have h0 := mem_SpanWFii lam X
  unfold SpanWFii at h0
  exact mem_span_weightF (M := VermaFii lam)
    (fun l : {l : List GenF // ∀ x ∈ l, IsLowFii x} => wordF K l.1 • hwvFii lam)
    (fun l i => lam i + (wtLF l.1 i : K) / 2)
    (fun l => hasWeightF_wordF (pbwFii_hasWeight_hwv lam) l.1) h0 hX

/-- **PBW spanning in the degree `0`.** A vector of weight `μ` with `μ(T 0 0) = λ(T 0 0)` is a
combination of the `QuFii K n • v_λ` with `λ + ∑ n_k wt(yFii k) = μ`. -/
theorem pbwFii_span_deg0 [CharZero K] {mu : Fin 4 → K} {X : VermaFii lam} (hX : HasWeightF mu X)
    (h0 : mu 0 = lam 0) :
    X ∈ Submodule.span K ((fun n : Fin 5 → ℕ => QuFii K n • hwvFii lam) ''
      {n | (fun i => lam i + (wtNFii n i : K)) = mu}) := by
  have hT : X ∈ T0Fii lam := by
    refine (Submodule.span_le.mpr ?_ : _ ≤ T0Fii lam) (mem_span_words_weightFii lam hX)
    rintro _ ⟨⟨l, hl⟩, hlm, rfl⟩
    have e := congrFun hlm 0
    simp only at e
    rw [h0] at e
    have e' : ((wtLF l 0 : ℤ) : K) = ((0 : ℤ) : K) := by
      push_cast
      linear_combination 2 * e
    exact (word_degFii lam l hl).2.1 (Int.cast_injective e')
  unfold T0Fii at hT
  exact mem_span_weightF (M := VermaFii lam) (fun n : Fin 5 → ℕ => QuFii K n • hwvFii lam)
    (fun n i => lam i + (wtNFii n i : K)) (hasWeightF_QuFii lam) hT hX

/-- **PBW spanning in the degree `-1`.** A vector of weight `μ` with `μ(T 0 0) = λ(T 0 0) - ½` is a
combination of the `vLowFii b d • QuFii K n • v_λ` with `λ + wt(vLowFii b d) + ∑ n_k wt(yFii k) = μ`. -/
theorem pbwFii_span_deg1 [CharZero K] {mu : Fin 4 → K} {X : VermaFii lam} (hX : HasWeightF mu X)
    (h0 : mu 0 = lam 0 - 1 / 2) :
    X ∈ Submodule.span K ((fun q : (Bool × Bool) × Bool × (Fin 5 → ℕ) =>
        genF K (vLowFii q.1 q.2.1) • QuFii K q.2.2 • hwvFii lam) ''
      {q | (fun i => lam i + (wt2VFii q.1 q.2.1 i : K) / 2 + (wtNFii q.2.2 i : K)) = mu}) := by
  have hT : X ∈ T1Fii lam := by
    refine (Submodule.span_le.mpr ?_ : _ ≤ T1Fii lam) (mem_span_words_weightFii lam hX)
    rintro _ ⟨⟨l, hl⟩, hlm, rfl⟩
    have e := congrFun hlm 0
    simp only at e
    rw [h0] at e
    have e' : ((wtLF l 0 : ℤ) : K) = ((-1 : ℤ) : K) := by
      push_cast
      linear_combination 2 * e
    exact (word_degFii lam l hl).2.2 (Int.cast_injective e')
  unfold T1Fii at hT
  exact mem_span_weightF (M := VermaFii lam)
    (fun q : (Bool × Bool) × Bool × (Fin 5 → ℕ) =>
      genF K (vLowFii q.1 q.2.1) • QuFii K q.2.2 • hwvFii lam)
    (fun q i => lam i + (wt2VFii q.1 q.2.1 i : K) / 2 + (wtNFii q.2.2 i : K))
    (fun q => hasWeightF_VQuFii lam q.1 q.2.1 q.2.2) hT hX

end Verma

end OddSingularVector
