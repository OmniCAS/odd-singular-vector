/-
**Poincaré–Birkhoff–Witt spanning for the Verma module of `G(3)` in the degrees `0` and `-1`.**

The degree of a weight `μ` of `M(λ)` is `μ(H) - λ(H)`; the lowering generators have the degrees
`0` (the `yG k`), `-1` (the `V q true`) and `-2` (`F`).

* `wordYG`, `sortYG`, `wordYG_perm`: words in the `yG k`; two words with the same letters differ
  by shorter words, since `[yG a, yG b]` is a combination of the `yG k` (`comm_yG`, a kernel check
  of the table); so every word is a combination of ordered monomials (`wordYG_mem_SQG`).
* `T0G lam`, `T1G lam`: the spans of the `QuG K n • v_λ` and of the `V q true • QuG K n • v_λ`;
  the `yG k` preserve both (`[yG k, V q true]` is a combination of the `V q' true`), and the
  `V q true` map the first into the second.
* `word_degG`: a word in the lowering generators applied to `v_λ` has degree `≤ 0`, lies in `T0G`
  in the degree `0` and in `T1G` in the degree `-1`.
* `hasWeightG_QuG`, `hasWeightG_VQuG`: the weights of the two families.
* `pbwG_span_deg0`, `pbwG_span_deg1`: **a vector of weight `μ` with `μ(H) = λ(H)` (resp.
  `λ(H) - 1`) is a combination of the `QuG K n • v_λ` (resp. `V q true • QuG K n • v_λ`) of weight
  `μ`.**
-/
import OddSingularVector.G3.PBWWord

namespace OddSingularVector

open Finset

universe u

/-! ### The brackets of the lowering generators of `G_2` -/

/-- The positions of the `yG k`. -/
def yPosLG : List ℕ := (List.finRange 6).map fun k => posNG (yG k)

/-- `[yG a, yG b]` is a combination of the `yG k`: a check of the table. -/
theorem chk_yyG : yPosLG.all (fun m => yPosLG.all fun n =>
    (brNG m n).all fun p => yPosLG.contains p.1) = true := by
  decide +kernel

theorem exists_mem_brNG {x y z : GenG} (h : bcG x y z ≠ 0) :
    ∃ p ∈ brNG (posNG x) (posNG y), p.1 = posNG z := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  exact h (by simp [bcG, bZG, cfG_eq_zero hc])

theorem bcG_yy {a b : Fin 6} {z : GenG} (h : bcG (yG a) (yG b) z ≠ 0) : ∃ k, z = yG k := by
  obtain ⟨p, hp, e⟩ := exists_mem_brNG h
  have k := chk_yyG
  simp only [List.all_eq_true, List.contains_iff_mem] at k
  have hm := k _ (List.mem_map_of_mem (List.mem_finRange a)) _
    (List.mem_map_of_mem (List.mem_finRange b)) p hp
  obtain ⟨j, _, hj⟩ := List.mem_map.mp hm
  exact ⟨j, posNG_injective (e.symm.trans hj.symm)⟩

theorem bcG_yV {k : Fin 6} {q : W7} {z : GenG} (h : bcG (yG k) (.V q true) z ≠ 0) :
    ∃ q', z = .V q' true := by
  have hp := bcG_parity h
  rw [gparG_yG] at hp
  have hl := bcG_lower (isLowG_yG k) h
  have hlow : IsLowG z :=
    (isLowG_iff z).mpr (le_trans ((isLowG_iff _).mp (isLowG_V q)) hl.le)
  rcases z with g | _ | _ | _ | ⟨p, d⟩
  · simp [gparG] at hp
  · simp [gparG] at hp
  · simp [gparG] at hp
  · simp [gparG] at hp
  · simp only [IsLowG] at hlow
    subst hlow
    exact ⟨p, rfl⟩

section Alg

variable {K : Type u} [Field K]

/-- The commutator of two `yG` is a combination of the `yG k`. -/
theorem comm_yG [CharZero K] (a b : Fin 6) :
    genG K (yG a) * genG K (yG b) - genG K (yG b) * genG K (yG a)
      ∈ Submodule.span K (Set.range fun k => genG K (yG k)) := by
  rw [genG_mul, sgG_yG_left, one_smul, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun z _ => ?_
  by_cases h : bcG (yG a) (yG b) z = 0
  · rw [h, Rat.cast_zero, zero_smul]
    exact Submodule.zero_mem _
  · obtain ⟨k, rfl⟩ := bcG_yy h
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-! ### Words in the `yG k` -/

variable (K) in
/-- The product along a word in the `yG k`. -/
def wordYG (L : List (Fin 6)) : UG K := (L.map fun k => genG K (yG k)).prod

theorem wordYG_nil : wordYG K [] = 1 := rfl

theorem wordYG_cons (k : Fin 6) (L : List (Fin 6)) :
    wordYG K (k :: L) = genG K (yG k) * wordYG K L := by
  simp only [wordYG, List.map_cons, List.prod_cons]

theorem wordYG_append (L L' : List (Fin 6)) : wordYG K (L ++ L') = wordYG K L * wordYG K L' := by
  simp only [wordYG, List.map_append, List.prod_append]

theorem wordYG_replicate (m : ℕ) (k : Fin 6) :
    wordYG K (List.replicate m k) = genG K (yG k) ^ m := by
  simp only [wordYG, List.map_replicate, List.prod_replicate]

/-- The ordered word with the exponents `n`. -/
def sortYG (n : Fin 6 → ℕ) : List (Fin 6) :=
  List.replicate (n 0) 0 ++ List.replicate (n 1) 1 ++ List.replicate (n 2) 2 ++
    List.replicate (n 3) 3 ++ List.replicate (n 4) 4 ++ List.replicate (n 5) 5

theorem wordYG_sortYG (n : Fin 6 → ℕ) : wordYG K (sortYG n) = QuG K n := by
  simp only [sortYG, wordYG_append, wordYG_replicate, QuG]

theorem perm_sortYG (L : List (Fin 6)) : L.Perm (sortYG fun k => L.count k) := by
  rw [List.perm_iff_count]
  intro a
  fin_cases a <;> simp [sortYG, List.count_append, List.count_replicate]

variable (K) in
/-- The span of the words of length at most `k` in the `yG`. -/
def WdYG (k : ℕ) : Submodule K (UG K) :=
  Submodule.span K {x | ∃ L : List (Fin 6), L.length ≤ k ∧ x = wordYG K L}

theorem gen_mul_WdYG (a : Fin 6) (k : ℕ) {x : UG K} (hx : x ∈ WdYG K k) :
    genG K (yG a) * x ∈ WdYG K (k + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, rfl⟩ := hx
    refine Submodule.subset_span ⟨a :: L, ?_, (wordYG_cons a L).symm⟩
    rw [List.length_cons]
    omega
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

theorem span_mul_WdYG {y : UG K} (hy : y ∈ Submodule.span K (Set.range fun k => genG K (yG k)))
    {k : ℕ} {x : UG K} (hx : x ∈ WdYG K k) : y * x ∈ WdYG K (k + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact gen_mul_WdYG a k hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- Two words with the same letters differ by a combination of shorter words. -/
theorem wordYG_perm [CharZero K] {L L' : List (Fin 6)} (h : L.Perm L') :
    wordYG K L - wordYG K L' ∈ WdYG K (L.length - 1) := by
  induction h with
  | nil =>
    rw [sub_self]
    exact Submodule.zero_mem _
  | @cons x l₁ l₂ p ih =>
    rw [wordYG_cons, wordYG_cons, ← mul_sub]
    cases l₁ with
    | nil =>
      have e : l₂ = [] := List.perm_nil.mp p.symm
      subst e
      rw [sub_self, mul_zero]
      exact Submodule.zero_mem _
    | cons a l =>
      have := gen_mul_WdYG x _ ih
      have e : (a :: l).length - 1 + 1 = (x :: a :: l).length - 1 := by
        simp only [List.length_cons]
        omega
      rwa [e] at this
  | swap x y l =>
    have hl : wordYG K l ∈ WdYG K l.length := Submodule.subset_span ⟨l, le_refl _, rfl⟩
    rw [wordYG_cons, wordYG_cons, wordYG_cons, wordYG_cons, ← mul_assoc, ← mul_assoc, ← sub_mul]
    have := span_mul_WdYG (comm_yG (K := K) y x) hl
    have e : l.length + 1 = (y :: x :: l).length - 1 := by
      simp only [List.length_cons]
      omega
    rwa [e] at this
  | @trans l₁ l₂ l₃ p₁ _ ih₁ ih₂ =>
    have e : wordYG K l₁ - wordYG K l₃
        = (wordYG K l₁ - wordYG K l₂) + (wordYG K l₂ - wordYG K l₃) := by abel
    rw [e]
    refine Submodule.add_mem _ ih₁ ?_
    rwa [p₁.length_eq.symm] at ih₂

variable (K) in
/-- The span of the ordered monomials. -/
def SQG : Submodule K (UG K) := Submodule.span K (Set.range (QuG K))

/-- **PBW spanning in `U(n⁻)` of `G_2`**: every word in the `yG k` is a combination of ordered
monomials. -/
theorem wordYG_mem_SQG [CharZero K] : ∀ (n : ℕ) (L : List (Fin 6)), L.length = n →
    wordYG K L ∈ SQG K := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have hL : L = [] := List.length_eq_zero_iff.mp hn
      subst hL
      rw [wordYG_nil, ← QuG_zero]
      exact Submodule.subset_span ⟨_, rfl⟩
    have h1 : wordYG K (sortYG fun k => L.count k) ∈ SQG K := by
      rw [wordYG_sortYG]
      exact Submodule.subset_span ⟨_, rfl⟩
    have h2 : wordYG K L - wordYG K (sortYG fun k => L.count k) ∈ SQG K := by
      have hd := wordYG_perm (K := K) (perm_sortYG L)
      refine (Submodule.span_le.mpr ?_ : WdYG K (L.length - 1) ≤ SQG K) hd
      rintro x ⟨L₂, hL₂, rfl⟩
      exact ih L₂.length (by omega) L₂ rfl
    have e : wordYG K L = wordYG K (sortYG fun k => L.count k)
        + (wordYG K L - wordYG K (sortYG fun k => L.count k)) := by abel
    rw [e]
    exact Submodule.add_mem _ h1 h2

theorem yG_mul_QuG_mem [CharZero K] (k : Fin 6) (n : Fin 6 → ℕ) :
    genG K (yG k) * QuG K n ∈ SQG K := by
  rw [← wordYG_sortYG, ← wordYG_cons]
  exact wordYG_mem_SQG _ _ rfl

end Alg

/-! ### The spans of degree `0` and `-1` -/

section Verma

variable {K : Type u} [Field K] (lam : Fin 3 → K)

/-- The span of the `QuG K n • v_λ`. -/
def T0G : Submodule K (VermaG lam) :=
  Submodule.span K (Set.range fun n : Fin 6 → ℕ => QuG K n • hwvG lam)

/-- The span of the `V q true • QuG K n • v_λ`. -/
def T1G : Submodule K (VermaG lam) :=
  Submodule.span K (Set.range fun qn : W7 × (Fin 6 → ℕ) =>
    genG K (.V qn.1 true) • QuG K qn.2 • hwvG lam)

theorem SQG_smul_hwvG {u : UG K} (hu : u ∈ SQG K) : u • hwvG lam ∈ T0G lam := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨n, rfl⟩ := hu
    exact Submodule.subset_span ⟨n, rfl⟩
  | zero => rw [zero_smul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_smul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_assoc]; exact Submodule.smul_mem _ c ha

theorem yG_smul_T0G [CharZero K] (k : Fin 6) {X : VermaG lam} (hX : X ∈ T0G lam) :
    genG K (yG k) • X ∈ T0G lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨n, rfl⟩ := hX
    rw [smul_smul]
    exact SQG_smul_hwvG lam (yG_mul_QuG_mem k n)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genG_smul_comm_KG]; exact Submodule.smul_mem _ _ hX

theorem V_smul_T0G (q : W7) {X : VermaG lam} (hX : X ∈ T0G lam) :
    genG K (.V q true) • X ∈ T1G lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨n, rfl⟩ := hX
    exact Submodule.subset_span ⟨(q, n), rfl⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genG_smul_comm_KG]; exact Submodule.smul_mem _ _ hX

theorem yG_smul_T1G [CharZero K] (k : Fin 6) {X : VermaG lam} (hX : X ∈ T1G lam) :
    genG K (yG k) • X ∈ T1G lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨⟨q, n⟩, rfl⟩ := hX
    show genG K (yG k) • genG K (.V q true) • QuG K n • hwvG lam ∈ T1G lam
    rw [smul_smul, genG_mul, sgG_yG_left, one_smul, add_smul, mul_smul, Finset.sum_smul]
    refine Submodule.add_mem _ (V_smul_T0G lam q (yG_smul_T0G lam k
      (Submodule.subset_span ⟨n, rfl⟩))) (Submodule.sum_mem _ fun z _ => ?_)
    by_cases h : bcG (yG k) (.V q true) z = 0
    · rw [h, Rat.cast_zero, zero_smul, zero_smul]
      exact Submodule.zero_mem _
    · obtain ⟨q', rfl⟩ := bcG_yV h
      rw [smul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(q', n), rfl⟩)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genG_smul_comm_KG]; exact Submodule.smul_mem _ _ hX

/-- A word in the lowering generators applied to `v_λ` has degree `≤ 0`; in the degree `0` it lies
in `T0G`, in the degree `-1` in `T1G`. -/
theorem word_degG [CharZero K] : ∀ l : List GenG, (∀ x ∈ l, IsLowG x) →
    wtLG l 2 ≤ 0 ∧ (wtLG l 2 = 0 → wordG K l • hwvG lam ∈ T0G lam) ∧
      (wtLG l 2 = -1 → wordG K l • hwvG lam ∈ T1G lam)
  | [], _ => by
    refine ⟨by simp [wtLG], fun _ => ?_, fun h => by simp [wtLG] at h⟩
    rw [wordG_nil]
    exact Submodule.subset_span ⟨fun _ => 0, by
      show QuG K (fun _ => 0) • hwvG lam = _
      rw [QuG_zero]⟩
  | x :: l, hl => by
    obtain ⟨ih0, ih1, ih2⟩ := word_degG l (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have e : wtLG (x :: l) 2 = wZG 2 (posNG x) + wtLG l 2 := wtLG_cons x l 2
    rw [wordG_cons, mul_smul, e]
    rcases isLowG_cases (hl x List.mem_cons_self) with ⟨k, rfl⟩ | ⟨q, rfl⟩ | rfl
    · rw [wZG_two_yG, zero_add]
      exact ⟨ih0, fun h => yG_smul_T0G lam k (ih1 h), fun h => yG_smul_T1G lam k (ih2 h)⟩
    · rw [wZG_two_V]
      exact ⟨by omega, fun h => by omega, fun h => V_smul_T0G lam q (ih1 (by omega))⟩
    · rw [wZG_two_F]
      exact ⟨by omega, fun h => by omega, fun h => by omega⟩

/-! ### The weights of the two families -/

/-- **The weight of `QuG K n • v_λ`** is `λ + ∑ n_k wt(yG k)`. -/
theorem hasWeightG_QuG [CharZero K] (n : Fin 6 → ℕ) :
    HasWeightG (fun i => lam i + (wtNG n i : K)) (QuG K n • hwvG lam) :=
  hasWeightG_QuG_smul (pbw_hasWeightG_hwvG lam) n

/-- **The weight of `V q true • QuG K n • v_λ`** is `λ + wt(V q true) + ∑ n_k wt(yG k)`. -/
theorem hasWeightG_VQuG [CharZero K] (q : W7) (n : Fin 6 → ℕ) :
    HasWeightG (fun i => lam i + (wtVG q i : K) + (wtNG n i : K))
      (genG K (.V q true) • QuG K n • hwvG lam) := by
  refine (hasWeightG_genG (hasWeightG_QuG lam n) (.V q true)).congrG ?_
  funext i
  simp only [wtStG, wZG_V]
  ring

/-! ### Spanning -/

theorem mem_span_words_weight [CharZero K] {mu : Fin 3 → K} {X : VermaG lam}
    (hX : HasWeightG mu X) :
    X ∈ Submodule.span K ((fun l : {l : List GenG // ∀ x ∈ l, IsLowG x} => wordG K l.1 • hwvG lam)
      '' {l | (fun i => lam i + (wtLG l.1 i : K)) = mu}) := by
  have h0 := mem_SpanWG lam X
  unfold SpanWG at h0
  exact mem_span_weightG (M := VermaG lam)
    (fun l : {l : List GenG // ∀ x ∈ l, IsLowG x} => wordG K l.1 • hwvG lam)
    (fun l i => lam i + (wtLG l.1 i : K)) (fun l => hasWeightG_wordG (pbw_hasWeightG_hwvG lam) l.1)
    h0 hX

/-- **PBW spanning in the degree `0`.** A vector of weight `μ` with `μ(H) = λ(H)` is a combination
of the `QuG K n • v_λ` with `λ + ∑ n_k wt(yG k) = μ`. -/
theorem pbwG_span_deg0 [CharZero K] {mu : Fin 3 → K} {X : VermaG lam} (hX : HasWeightG mu X)
    (h2 : mu 2 = lam 2) :
    X ∈ Submodule.span K ((fun n : Fin 6 → ℕ => QuG K n • hwvG lam) ''
      {n | (fun i => lam i + (wtNG n i : K)) = mu}) := by
  have h0 : X ∈ T0G lam := by
    refine (Submodule.span_le.mpr ?_ : _ ≤ T0G lam) (mem_span_words_weight lam hX)
    rintro _ ⟨⟨l, hl⟩, hlm, rfl⟩
    have e := congrFun hlm 2
    simp only at e
    rw [h2, add_eq_left] at e
    exact (word_degG lam l hl).2.1 (by exact_mod_cast e)
  unfold T0G at h0
  exact mem_span_weightG (M := VermaG lam) (fun n : Fin 6 → ℕ => QuG K n • hwvG lam)
    (fun n i => lam i + (wtNG n i : K)) (hasWeightG_QuG lam) h0 hX

/-- **PBW spanning in the degree `-1`.** A vector of weight `μ` with `μ(H) = λ(H) - 1` is a
combination of the `V q true • QuG K n • v_λ` with `λ + wt(V q true) + ∑ n_k wt(yG k) = μ`. -/
theorem pbwG_span_deg1 [CharZero K] {mu : Fin 3 → K} {X : VermaG lam} (hX : HasWeightG mu X)
    (h2 : mu 2 = lam 2 - 1) :
    X ∈ Submodule.span K
      ((fun qn : W7 × (Fin 6 → ℕ) => genG K (.V qn.1 true) • QuG K qn.2 • hwvG lam) ''
        {qn | (fun i => lam i + (wtVG qn.1 i : K) + (wtNG qn.2 i : K)) = mu}) := by
  have h1 : X ∈ T1G lam := by
    refine (Submodule.span_le.mpr ?_ : _ ≤ T1G lam) (mem_span_words_weight lam hX)
    rintro _ ⟨⟨l, hl⟩, hlm, rfl⟩
    have e := congrFun hlm 2
    simp only at e
    rw [h2] at e
    have e' : ((wtLG l 2 : ℤ) : K) = ((-1 : ℤ) : K) := by
      push_cast
      linear_combination e
    exact (word_degG lam l hl).2.2 (Int.cast_injective e')
  unfold T1G at h1
  exact mem_span_weightG (M := VermaG lam)
    (fun qn : W7 × (Fin 6 → ℕ) => genG K (.V qn.1 true) • QuG K qn.2 • hwvG lam)
    (fun qn i => lam i + (wtVG qn.1 i : K) + (wtNG qn.2 i : K))
    (fun qn => hasWeightG_VQuG lam qn.1 qn.2) h1 hX

end Verma

end OddSingularVector
