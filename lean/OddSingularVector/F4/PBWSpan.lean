/-
**Poincaré–Birkhoff–Witt spanning for the Verma module of `F(4)` in the degrees `0` and `-1`.**
This follows `G3/PBWSpan.lean`.

The degree of a weight `μ` of `M(λ)` is `μ(H) - λ(H)`; the lowering generators have the degrees
`0` (the `yF4 k`), `-1` (the `V s true`) and `-2` (`F`). (`wZF 3`, twice the `H`-coordinate of the
weight, is `0`, `-2`, `-4` on them.)

* `wordYF4`, `sortYF4`, `wordYF4_perm`: words in the `yF4 k`; two words with the same letters
  differ by shorter words, since `[yF4 a, yF4 b]` is a combination of the `yF4 k` (`comm_yF4`, a
  kernel check of the table); so every word is a combination of ordered monomials
  (`wordYF4_mem_SQF`).
* `T0F lam`, `T1F lam`: the spans of the `QuF K n • v_λ` and of the `V s true • QuF K n • v_λ`;
  the `yF4 k` preserve both (`[yF4 k, V s true]` is a combination of the `V s' true`), and the
  `V s true` map the first into the second.
* `word_degF`: a word in the lowering generators applied to `v_λ` has degree `≤ 0`, lies in `T0F`
  in the degree `0` and in `T1F` in the degree `-1`.
* `hasWeightF_QuF`, `hasWeightF_VQuF`: the weights of the two families.
* `pbwF_span_deg0`, `pbwF_span_deg1`: **a vector of weight `μ` with `μ(H) = λ(H)` (resp.
  `λ(H) - 1`) is a combination of the `QuF K n • v_λ` (resp. `V s true • QuF K n • v_λ`) of weight
  `μ`.**
-/
import OddSingularVector.F4.PBWWord

namespace OddSingularVector

open Finset

universe u

/-! ### The brackets of the lowering generators of `so(7)` -/

/-- The positions of the `yF4 k`. -/
def yPosLF : List ℕ := (List.finRange 9).map fun k => posNF (yF4 k)

/-- `[yF4 a, yF4 b]` is a combination of the `yF4 k`: a check of the table. -/
theorem chk_yyF4 : yPosLF.all (fun m => yPosLF.all fun n =>
    (brNF m n).all fun p => yPosLF.contains p.1) = true := by
  decide +kernel

theorem exists_mem_brNF {x y z : GenF} (h : bcF x y z ≠ 0) :
    ∃ p ∈ brNF (posNF x) (posNF y), p.1 = posNF z := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  exact h (by simp [bcF, bZF, cfF_eq_zero hc])

theorem bcF_yy {a b : Fin 9} {z : GenF} (h : bcF (yF4 a) (yF4 b) z ≠ 0) : ∃ k, z = yF4 k := by
  obtain ⟨p, hp, e⟩ := exists_mem_brNF h
  have k := chk_yyF4
  simp only [List.all_eq_true, List.contains_iff_mem] at k
  have hm := k _ (List.mem_map_of_mem (List.mem_finRange a)) _
    (List.mem_map_of_mem (List.mem_finRange b)) p hp
  obtain ⟨j, _, hj⟩ := List.mem_map.mp hm
  exact ⟨j, posNF_injective (e.symm.trans hj.symm)⟩

theorem bcF_yV {k : Fin 9} {s : SpinF} {z : GenF} (h : bcF (yF4 k) (.V s true) z ≠ 0) :
    ∃ s', z = .V s' true := by
  have hp := bcF_parity h
  rw [gparF_yF4] at hp
  have hl := bcF_lower (isLowF_yF4 k) h
  have hlow : IsLowF z :=
    (isLowF_iff z).mpr (le_trans ((isLowF_iff _).mp (isLowF_V s)) hl.le)
  rcases z with g | _ | _ | _ | ⟨t, d⟩
  · simp [gparF] at hp
  · simp [gparF] at hp
  · simp [gparF] at hp
  · simp [gparF] at hp
  · simp only [IsLowF] at hlow
    subst hlow
    exact ⟨t, rfl⟩

section Alg

variable {K : Type u} [Field K]

/-- The commutator of two `yF4` is a combination of the `yF4 k`. -/
theorem comm_yF4 [CharZero K] (a b : Fin 9) :
    genF K (yF4 a) * genF K (yF4 b) - genF K (yF4 b) * genF K (yF4 a)
      ∈ Submodule.span K (Set.range fun k => genF K (yF4 k)) := by
  rw [genF_mul, sgF_yF4_left, one_smul, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun z _ => ?_
  by_cases h : bcF (yF4 a) (yF4 b) z = 0
  · rw [h, Rat.cast_zero, zero_smul]
    exact Submodule.zero_mem _
  · obtain ⟨k, rfl⟩ := bcF_yy h
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-! ### Words in the `yF4 k` -/

variable (K) in
/-- The product along a word in the `yF4 k`. -/
def wordYF4 (L : List (Fin 9)) : UF4 K := (L.map fun k => genF K (yF4 k)).prod

theorem wordYF4_nil : wordYF4 K [] = 1 := rfl

theorem wordYF4_cons (k : Fin 9) (L : List (Fin 9)) :
    wordYF4 K (k :: L) = genF K (yF4 k) * wordYF4 K L := by
  simp only [wordYF4, List.map_cons, List.prod_cons]

theorem wordYF4_append (L L' : List (Fin 9)) :
    wordYF4 K (L ++ L') = wordYF4 K L * wordYF4 K L' := by
  simp only [wordYF4, List.map_append, List.prod_append]

theorem wordYF4_replicate (m : ℕ) (k : Fin 9) :
    wordYF4 K (List.replicate m k) = genF K (yF4 k) ^ m := by
  simp only [wordYF4, List.map_replicate, List.prod_replicate]

/-- The ordered word with the exponents `n`. -/
def sortYF4 (n : Fin 9 → ℕ) : List (Fin 9) :=
  List.replicate (n 0) 0 ++ List.replicate (n 1) 1 ++ List.replicate (n 2) 2 ++
    List.replicate (n 3) 3 ++ List.replicate (n 4) 4 ++ List.replicate (n 5) 5 ++
    List.replicate (n 6) 6 ++ List.replicate (n 7) 7 ++ List.replicate (n 8) 8

theorem wordYF4_sortYF4 (n : Fin 9 → ℕ) : wordYF4 K (sortYF4 n) = QuF K n := by
  simp only [sortYF4, wordYF4_append, wordYF4_replicate, QuF]

theorem perm_sortYF4 (L : List (Fin 9)) : L.Perm (sortYF4 fun k => L.count k) := by
  rw [List.perm_iff_count]
  intro a
  fin_cases a <;> simp [sortYF4, List.count_append, List.count_replicate]

variable (K) in
/-- The span of the words of length at most `k` in the `yF4`. -/
def WdYF4 (k : ℕ) : Submodule K (UF4 K) :=
  Submodule.span K {x | ∃ L : List (Fin 9), L.length ≤ k ∧ x = wordYF4 K L}

theorem gen_mul_WdYF4 (a : Fin 9) (k : ℕ) {x : UF4 K} (hx : x ∈ WdYF4 K k) :
    genF K (yF4 a) * x ∈ WdYF4 K (k + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, rfl⟩ := hx
    refine Submodule.subset_span ⟨a :: L, ?_, (wordYF4_cons a L).symm⟩
    rw [List.length_cons]
    omega
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

theorem span_mul_WdYF4 {y : UF4 K}
    (hy : y ∈ Submodule.span K (Set.range fun k => genF K (yF4 k)))
    {k : ℕ} {x : UF4 K} (hx : x ∈ WdYF4 K k) : y * x ∈ WdYF4 K (k + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact gen_mul_WdYF4 a k hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- Two words with the same letters differ by a combination of shorter words. -/
theorem wordYF4_perm [CharZero K] {L L' : List (Fin 9)} (h : L.Perm L') :
    wordYF4 K L - wordYF4 K L' ∈ WdYF4 K (L.length - 1) := by
  induction h with
  | nil =>
    rw [sub_self]
    exact Submodule.zero_mem _
  | @cons x l₁ l₂ p ih =>
    rw [wordYF4_cons, wordYF4_cons, ← mul_sub]
    cases l₁ with
    | nil =>
      have e : l₂ = [] := List.perm_nil.mp p.symm
      subst e
      rw [sub_self, mul_zero]
      exact Submodule.zero_mem _
    | cons a l =>
      have := gen_mul_WdYF4 x _ ih
      have e : (a :: l).length - 1 + 1 = (x :: a :: l).length - 1 := by
        simp only [List.length_cons]
        omega
      rwa [e] at this
  | swap x y l =>
    have hl : wordYF4 K l ∈ WdYF4 K l.length := Submodule.subset_span ⟨l, le_refl _, rfl⟩
    rw [wordYF4_cons, wordYF4_cons, wordYF4_cons, wordYF4_cons, ← mul_assoc, ← mul_assoc,
      ← sub_mul]
    have := span_mul_WdYF4 (comm_yF4 (K := K) y x) hl
    have e : l.length + 1 = (y :: x :: l).length - 1 := by
      simp only [List.length_cons]
      omega
    rwa [e] at this
  | @trans l₁ l₂ l₃ p₁ _ ih₁ ih₂ =>
    have e : wordYF4 K l₁ - wordYF4 K l₃
        = (wordYF4 K l₁ - wordYF4 K l₂) + (wordYF4 K l₂ - wordYF4 K l₃) := by abel
    rw [e]
    refine Submodule.add_mem _ ih₁ ?_
    rwa [p₁.length_eq.symm] at ih₂

variable (K) in
/-- The span of the ordered monomials. -/
def SQF : Submodule K (UF4 K) := Submodule.span K (Set.range (QuF K))

/-- **PBW spanning in `U(n⁻)` of `so(7)`**: every word in the `yF4 k` is a combination of ordered
monomials. -/
theorem wordYF4_mem_SQF [CharZero K] : ∀ (n : ℕ) (L : List (Fin 9)), L.length = n →
    wordYF4 K L ∈ SQF K := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have hL : L = [] := List.length_eq_zero_iff.mp hn
      subst hL
      rw [wordYF4_nil, ← QuF_zero]
      exact Submodule.subset_span ⟨_, rfl⟩
    have h1 : wordYF4 K (sortYF4 fun k => L.count k) ∈ SQF K := by
      rw [wordYF4_sortYF4]
      exact Submodule.subset_span ⟨_, rfl⟩
    have h2 : wordYF4 K L - wordYF4 K (sortYF4 fun k => L.count k) ∈ SQF K := by
      have hd := wordYF4_perm (K := K) (perm_sortYF4 L)
      refine (Submodule.span_le.mpr ?_ : WdYF4 K (L.length - 1) ≤ SQF K) hd
      rintro x ⟨L₂, hL₂, rfl⟩
      exact ih L₂.length (by omega) L₂ rfl
    have e : wordYF4 K L = wordYF4 K (sortYF4 fun k => L.count k)
        + (wordYF4 K L - wordYF4 K (sortYF4 fun k => L.count k)) := by abel
    rw [e]
    exact Submodule.add_mem _ h1 h2

theorem yF4_mul_QuF_mem [CharZero K] (k : Fin 9) (n : Fin 9 → ℕ) :
    genF K (yF4 k) * QuF K n ∈ SQF K := by
  rw [← wordYF4_sortYF4, ← wordYF4_cons]
  exact wordYF4_mem_SQF _ _ rfl

end Alg

/-! ### The spans of degree `0` and `-1` -/

section Verma

variable {K : Type u} [Field K] (lam : Fin 4 → K)

/-- The span of the `QuF K n • v_λ`. -/
def T0F : Submodule K (VermaF lam) :=
  Submodule.span K (Set.range fun n : Fin 9 → ℕ => QuF K n • hwvF lam)

/-- The span of the `V s true • QuF K n • v_λ`. -/
def T1F : Submodule K (VermaF lam) :=
  Submodule.span K (Set.range fun qn : SpinF × (Fin 9 → ℕ) =>
    genF K (.V qn.1 true) • QuF K qn.2 • hwvF lam)

theorem SQF_smul_hwvF {u : UF4 K} (hu : u ∈ SQF K) : u • hwvF lam ∈ T0F lam := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨n, rfl⟩ := hu
    exact Submodule.subset_span ⟨n, rfl⟩
  | zero => rw [zero_smul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_smul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_assoc]; exact Submodule.smul_mem _ c ha

theorem yF4_smul_T0F [CharZero K] (k : Fin 9) {X : VermaF lam} (hX : X ∈ T0F lam) :
    genF K (yF4 k) • X ∈ T0F lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨n, rfl⟩ := hX
    rw [smul_smul]
    exact SQF_smul_hwvF lam (yF4_mul_QuF_mem k n)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genF_smul_comm_KF]; exact Submodule.smul_mem _ _ hX

theorem V_smul_T0F (s : SpinF) {X : VermaF lam} (hX : X ∈ T0F lam) :
    genF K (.V s true) • X ∈ T1F lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨n, rfl⟩ := hX
    exact Submodule.subset_span ⟨(s, n), rfl⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genF_smul_comm_KF]; exact Submodule.smul_mem _ _ hX

theorem yF4_smul_T1F [CharZero K] (k : Fin 9) {X : VermaF lam} (hX : X ∈ T1F lam) :
    genF K (yF4 k) • X ∈ T1F lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨⟨s, n⟩, rfl⟩ := hX
    show genF K (yF4 k) • genF K (.V s true) • QuF K n • hwvF lam ∈ T1F lam
    rw [smul_smul, genF_mul, sgF_yF4_left, one_smul, add_smul, mul_smul, Finset.sum_smul]
    refine Submodule.add_mem _ (V_smul_T0F lam s (yF4_smul_T0F lam k
      (Submodule.subset_span ⟨n, rfl⟩))) (Submodule.sum_mem _ fun z _ => ?_)
    by_cases h : bcF (yF4 k) (.V s true) z = 0
    · rw [h, Rat.cast_zero, zero_smul, zero_smul]
      exact Submodule.zero_mem _
    · obtain ⟨s', rfl⟩ := bcF_yV h
      rw [smul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(s', n), rfl⟩)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genF_smul_comm_KF]; exact Submodule.smul_mem _ _ hX

/-- A word in the lowering generators applied to `v_λ` has degree `≤ 0` (`wtLF l 3` is twice the
degree); in the degree `0` it lies in `T0F`, in the degree `-1` in `T1F`. -/
theorem word_degF [CharZero K] : ∀ l : List GenF, (∀ x ∈ l, IsLowF x) →
    wtLF l 3 ≤ 0 ∧ (wtLF l 3 = 0 → wordF K l • hwvF lam ∈ T0F lam) ∧
      (wtLF l 3 = -2 → wordF K l • hwvF lam ∈ T1F lam)
  | [], _ => by
    refine ⟨by simp [wtLF], fun _ => ?_, fun h => by simp [wtLF] at h⟩
    rw [wordF_nil]
    exact Submodule.subset_span ⟨fun _ => 0, by
      show QuF K (fun _ => 0) • hwvF lam = _
      rw [QuF_zero]⟩
  | x :: l, hl => by
    obtain ⟨ih0, ih1, ih2⟩ := word_degF l (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have e : wtLF (x :: l) 3 = wZF 3 (posNF x) + wtLF l 3 := wtLF_cons x l 3
    rw [wordF_cons, mul_smul, e]
    rcases isLowF_cases (hl x List.mem_cons_self) with ⟨k, rfl⟩ | ⟨s, rfl⟩ | rfl
    · rw [wZF_three_yF4, zero_add]
      exact ⟨ih0, fun h => yF4_smul_T0F lam k (ih1 h), fun h => yF4_smul_T1F lam k (ih2 h)⟩
    · rw [wZF_three_V]
      exact ⟨by omega, fun h => by omega, fun h => V_smul_T0F lam s (ih1 (by omega))⟩
    · rw [wZF_three_F]
      exact ⟨by omega, fun h => by omega, fun h => by omega⟩

/-! ### The weights of the two families -/

/-- **The weight of `QuF K n • v_λ`** is `λ + ∑ n_k wt(yF4 k)`. -/
theorem hasWeightF_QuF [CharZero K] (n : Fin 9 → ℕ) :
    HasWeightF (fun i => lam i + (wtNF n i : K)) (QuF K n • hwvF lam) :=
  hasWeightF_QuF_smul (pbw_hasWeightF_hwvF lam) n

/-- **The weight of `V s true • QuF K n • v_λ`** is `λ + wt(V s true) + ∑ n_k wt(yF4 k)`. -/
theorem hasWeightF_VQuF [CharZero K] (s : SpinF) (n : Fin 9 → ℕ) :
    HasWeightF (fun i => lam i + (wt2VF s i : K) / 2 + (wtNF n i : K))
      (genF K (.V s true) • QuF K n • hwvF lam) := by
  refine (hasWeightF_genF (hasWeightF_QuF lam n) (.V s true)).congrF ?_
  funext i
  rw [wtStF_V]
  ring

/-! ### Spanning -/

theorem mem_span_words_weightF [CharZero K] {mu : Fin 4 → K} {X : VermaF lam}
    (hX : HasWeightF mu X) :
    X ∈ Submodule.span K ((fun l : {l : List GenF // ∀ x ∈ l, IsLowF x} => wordF K l.1 • hwvF lam)
      '' {l | (fun i => lam i + (wtLF l.1 i : K) / 2) = mu}) := by
  have h0 := mem_SpanWF lam X
  unfold SpanWF at h0
  exact mem_span_weightF (M := VermaF lam)
    (fun l : {l : List GenF // ∀ x ∈ l, IsLowF x} => wordF K l.1 • hwvF lam)
    (fun l i => lam i + (wtLF l.1 i : K) / 2)
    (fun l => hasWeightF_wordF (pbw_hasWeightF_hwvF lam) l.1) h0 hX

/-- **PBW spanning in the degree `0`.** A vector of weight `μ` with `μ(H) = λ(H)` is a combination
of the `QuF K n • v_λ` with `λ + ∑ n_k wt(yF4 k) = μ`. -/
theorem pbwF_span_deg0 [CharZero K] {mu : Fin 4 → K} {X : VermaF lam} (hX : HasWeightF mu X)
    (h3 : mu 3 = lam 3) :
    X ∈ Submodule.span K ((fun n : Fin 9 → ℕ => QuF K n • hwvF lam) ''
      {n | (fun i => lam i + (wtNF n i : K)) = mu}) := by
  have h0 : X ∈ T0F lam := by
    refine (Submodule.span_le.mpr ?_ : _ ≤ T0F lam) (mem_span_words_weightF lam hX)
    rintro _ ⟨⟨l, hl⟩, hlm, rfl⟩
    have e := congrFun hlm 3
    simp only at e
    rw [h3] at e
    have e' : ((wtLF l 3 : ℤ) : K) = ((0 : ℤ) : K) := by
      push_cast
      linear_combination 2 * e
    exact (word_degF lam l hl).2.1 (Int.cast_injective e')
  unfold T0F at h0
  exact mem_span_weightF (M := VermaF lam) (fun n : Fin 9 → ℕ => QuF K n • hwvF lam)
    (fun n i => lam i + (wtNF n i : K)) (hasWeightF_QuF lam) h0 hX

/-- **PBW spanning in the degree `-1`.** A vector of weight `μ` with `μ(H) = λ(H) - 1` is a
combination of the `V s true • QuF K n • v_λ` with `λ + wt(V s true) + ∑ n_k wt(yF4 k) = μ`. -/
theorem pbwF_span_deg1 [CharZero K] {mu : Fin 4 → K} {X : VermaF lam} (hX : HasWeightF mu X)
    (h3 : mu 3 = lam 3 - 1) :
    X ∈ Submodule.span K
      ((fun qn : SpinF × (Fin 9 → ℕ) => genF K (.V qn.1 true) • QuF K qn.2 • hwvF lam) ''
        {qn | (fun i => lam i + (wt2VF qn.1 i : K) / 2 + (wtNF qn.2 i : K)) = mu}) := by
  have h1 : X ∈ T1F lam := by
    refine (Submodule.span_le.mpr ?_ : _ ≤ T1F lam) (mem_span_words_weightF lam hX)
    rintro _ ⟨⟨l, hl⟩, hlm, rfl⟩
    have e := congrFun hlm 3
    simp only at e
    rw [h3] at e
    have e' : ((wtLF l 3 : ℤ) : K) = ((-2 : ℤ) : K) := by
      push_cast
      linear_combination 2 * e
    exact (word_degF lam l hl).2.2 (Int.cast_injective e')
  unfold T1F at h1
  exact mem_span_weightF (M := VermaF lam)
    (fun qn : SpinF × (Fin 9 → ℕ) => genF K (.V qn.1 true) • QuF K qn.2 • hwvF lam)
    (fun qn i => lam i + (wt2VF qn.1 i : K) / 2 + (wtNF qn.2 i : K))
    (fun qn => hasWeightF_VQuF lam qn.1 qn.2) h1 hX

end Verma

end OddSingularVector
