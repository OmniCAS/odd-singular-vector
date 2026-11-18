/-
The Poincaré–Birkhoff–Witt theorem for the part of the Verma module of `osp` that is needed for the
odd roots: the vectors `u v` with `u` a product of even lowering generators of `g_0 = gl(N) ⊕ so`
(`δ`-degree 0), and the vectors `f u v` with `f` an odd lowering generator (`δ`-degree `-1`).

* `IsLE`, `IsLO`: the even lowering generators of `g_0` and the odd lowering generators.
* `comm_LE`, `comm_LE_LO`: their brackets, from `gen_bracket_low` and the `δ`-degree.
* `gprod_perm`: two words with the same letters differ by shorter words.
* `Qu`: the linear map from the polynomial ring on the even lowering generators to the enveloping
  algebra that sends a monomial to a word with these letters.
-/
import OddSingularVector.OSP.Lower
import OddSingularVector.OSP.Unique
import OddSingularVector.Model.Degree

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The lowering generators of `δ`-degree `0` and `-1` -/

/-- The even lowering generators of `g_0 = gl(N) ⊕ so`: `T a b` with `b < a` in the same block,
`Q a b` with `a < b` both `ε`, and `Rm a` with `a` an `ε`. -/
def IsLE (odd : Bool) : Gen N M → Prop
  | .T a b => b < a ∧ ((b : ℕ) < N → (a : ℕ) < N)
  | .Q a b => N ≤ (a : ℕ) ∧ a < b
  | .Rm a => odd = true ∧ N ≤ (a : ℕ)
  | _ => False

/-- The odd lowering generators: `T a b` (`a` an `ε`, `b` a `δ`), `Q a b` (`a` a `δ`, `b` an
`ε`), `Rm a` (`a` a `δ`). -/
def IsLO (odd : Bool) : Gen N M → Prop
  | .T a b => (b : ℕ) < N ∧ N ≤ (a : ℕ)
  | .Q a b => (a : ℕ) < N ∧ N ≤ (b : ℕ)
  | .Rm a => odd = true ∧ (a : ℕ) < N
  | _ => False

theorem dO_f (a : Idx N M) :
    dO (some (false, a) : IdxO N M) = if (a : ℕ) < N then 1 else 0 := rfl

theorem dO_t (a : Idx N M) :
    dO (some (true, a) : IdxO N M) = if (a : ℕ) < N then -1 else 0 := rfl

theorem dO_n : dO (none : IdxO N M) = 0 := rfl

theorem IsLE.low {odd : Bool} {g : Gen N M} (h : IsLE odd g) : LowM (mat K odd g) := by
  cases g with
  | T a b => exact lowM_T odd h.1
  | Q a b => exact lowM_Q odd a b
  | Rm a => exact lowM_Rm odd a
  | P a b => exact h.elim
  | Rp a => exact h.elim

theorem IsLO.low {odd : Bool} {g : Gen N M} (h : IsLO odd g) : LowM (mat K odd g) := by
  cases g with
  | T a b => exact lowM_T odd (Fin.lt_def.mpr (lt_of_lt_of_le h.1 h.2))
  | Q a b => exact lowM_Q odd a b
  | Rm a => exact lowM_Rm odd a
  | P a b => exact h.elim
  | Rp a => exact h.elim

theorem IsLE.deg {odd : Bool} {g : Gen N M} (h : IsLE odd g) : DegM 0 (mat K odd g) := by
  cases g with
  | T a b =>
    have h1 : (b : ℕ) < a := Fin.lt_def.mp h.1
    have e1 : dO (some (false, a) : IdxO N M) - dO (some (false, b)) = 0 := by
      rw [dO_f, dO_f]
      by_cases ha : (a : ℕ) < N
      · rw [ite_pos' ha, ite_pos' (lt_trans h1 ha)]; rfl
      · rw [ite_neg' ha, ite_neg' (fun hb => ha (h.2 hb))]; rfl
    have e2 : dO (some (true, b) : IdxO N M) - dO (some (true, a)) = 0 := by
      rw [dO_t, dO_t]
      by_cases ha : (a : ℕ) < N
      · rw [ite_pos' ha, ite_pos' (lt_trans h1 ha)]; rfl
      · rw [ite_neg' ha, ite_neg' (fun hb => ha (h.2 hb))]; rfl
    exact (degM_single e1 1).add ((degM_single e2 1).smul _)
  | Q a b =>
    have ha : ¬ (a : ℕ) < N := not_lt.mpr h.1
    have hb : ¬ (b : ℕ) < N := not_lt.mpr (le_trans h.1 (le_of_lt (Fin.lt_def.mp h.2)))
    have e1 : dO (some (true, a) : IdxO N M) - dO (some (false, b)) = 0 := by
      rw [dO_t, dO_f, ite_neg' ha, ite_neg' hb]; rfl
    have e2 : dO (some (true, b) : IdxO N M) - dO (some (false, a)) = 0 := by
      rw [dO_t, dO_f, ite_neg' ha, ite_neg' hb]; rfl
    exact (degM_single e1 1).add ((degM_single e2 1).smul _)
  | Rm a =>
    obtain ⟨rfl, h2⟩ := h
    have ha : ¬ (a : ℕ) < N := not_lt.mpr h2
    have e1 : dO (some (true, a) : IdxO N M) - dO (none : IdxO N M) = 0 := by
      rw [dO_t, dO_n, ite_neg' ha]; rfl
    have e2 : dO (none : IdxO N M) - dO (some (false, a) : IdxO N M) = 0 := by
      rw [dO_f, dO_n, ite_neg' ha]; rfl
    exact (degM_single e1 1).sub (degM_single e2 1)
  | P a b => exact h.elim
  | Rp a => exact h.elim

theorem IsLO.deg {odd : Bool} {g : Gen N M} (h : IsLO odd g) : DegM (-1) (mat K odd g) := by
  cases g with
  | T a b =>
    have ha : ¬ (a : ℕ) < N := not_lt.mpr h.2
    have e1 : dO (some (false, a) : IdxO N M) - dO (some (false, b)) = -1 := by
      rw [dO_f, dO_f, ite_neg' ha, ite_pos' h.1]; rfl
    have e2 : dO (some (true, b) : IdxO N M) - dO (some (true, a)) = -1 := by
      rw [dO_t, dO_t, ite_neg' ha, ite_pos' h.1]; rfl
    exact (degM_single e1 1).add ((degM_single e2 1).smul _)
  | Q a b =>
    have hb : ¬ (b : ℕ) < N := not_lt.mpr h.2
    have e1 : dO (some (true, a) : IdxO N M) - dO (some (false, b)) = -1 := by
      rw [dO_t, dO_f, ite_pos' h.1, ite_neg' hb]; rfl
    have e2 : dO (some (true, b) : IdxO N M) - dO (some (false, a)) = -1 := by
      rw [dO_t, dO_f, ite_pos' h.1, ite_neg' hb]; rfl
    exact (degM_single e1 1).add ((degM_single e2 1).smul _)
  | Rm a =>
    obtain ⟨rfl, h2⟩ := h
    have e1 : dO (some (true, a) : IdxO N M) - dO (none : IdxO N M) = -1 := by
      rw [dO_t, dO_n, ite_pos' h2]; rfl
    have e2 : dO (none : IdxO N M) - dO (some (false, a) : IdxO N M) = -1 := by
      rw [dO_f, dO_n, ite_pos' h2]; rfl
    exact (degM_single e1 1).sub (degM_single e2 1)
  | P a b => exact h.elim
  | Rp a => exact h.elim

theorem IsLE.par {odd : Bool} {g : Gen N M} (h : IsLE odd g) : gpar g = false := by
  cases g with
  | T a b =>
    have h1 : (b : ℕ) < a := Fin.lt_def.mp h.1
    show (decide ((a : ℕ) < N) != decide ((b : ℕ) < N)) = false
    by_cases ha : (a : ℕ) < N
    · simp [ha, lt_trans h1 ha]
    · have hb : ¬ (b : ℕ) < N := fun hb => ha (h.2 hb)
      simp [ha, hb]
  | Q a b =>
    have ha : ¬ (a : ℕ) < N := not_lt.mpr h.1
    have hb : ¬ (b : ℕ) < N := not_lt.mpr (le_trans h.1 (le_of_lt (Fin.lt_def.mp h.2)))
    show (decide ((a : ℕ) < N) != decide ((b : ℕ) < N)) = false
    simp [ha, hb]
  | Rm a =>
    show decide ((a : ℕ) < N) = false
    simp [not_lt.mpr h.2]
  | P a b => exact h.elim
  | Rp a => exact h.elim

theorem IsLO.par {odd : Bool} {g : Gen N M} (h : IsLO odd g) : gpar g = true := by
  cases g with
  | T a b =>
    show (decide ((a : ℕ) < N) != decide ((b : ℕ) < N)) = true
    simp [not_lt.mpr h.2, h.1]
  | Q a b =>
    show (decide ((a : ℕ) < N) != decide ((b : ℕ) < N)) = true
    simp [not_lt.mpr h.2, h.1]
  | Rm a =>
    show decide ((a : ℕ) < N) = true
    simp [h.2]
  | P a b => exact h.elim
  | Rp a => exact h.elim

/-! ### Brackets -/

theorem sgO_of_even_left {x : Gen N M} (h : gpar x = false) (y : Gen N M) : sgO K x y = 1 := by
  unfold sgO
  rw [h]
  rfl

/-- The commutator of two even lowering generators of `g_0` is a combination of such
generators. -/
theorem comm_LE [CharZero K] (odd : Bool) {g g' : Gen N M} (hg : IsLE odd g)
    (hg' : IsLE odd g') :
    gen K odd g * gen K odd g' - gen K odd g' * gen K odd g
      ∈ Submodule.span K (gen K odd '' {h | IsLE odd h}) := by
  have e := gen_bracket_low (K := K) odd g g' hg.low hg'.low
  rw [sgO_of_even_left hg.par, one_smul] at e
  rw [e]
  have hd : DegM 0 (mat K odd g * mat K odd g' - (1 : K) • (mat K odd g' * mat K odd g)) := by
    have := (hg.deg (K := K)).mul (hg'.deg (K := K))
    have h2 := (hg'.deg (K := K)).mul (hg.deg (K := K))
    rw [add_zero] at this h2
    exact this.sub (h2.smul _)
  refine lincomb_cL_mem _ odd _ _ ?_ ?_ ?_ ?_
  · intro a b hba hne
    have d := hd _ _ hne
    rw [dO_f, dO_f] at d
    refine ⟨hba, fun hb => ?_⟩
    by_contra ha
    rw [ite_neg' ha, ite_pos' hb] at d
    norm_num at d
  · intro a b hab hne
    have d := hd _ _ hne
    rw [dO_t, dO_f] at d
    refine ⟨?_, hab⟩
    by_contra ha
    rw [ite_pos' (not_le.mp ha)] at d
    split_ifs at d <;> norm_num at d
  · intro a ha hne
    have d := hd _ _ hne
    rw [dO_t, dO_f, ite_pos' ha, ite_pos' ha] at d
    norm_num at d
  · intro ho a hne
    have d := hd _ _ hne
    rw [dO_t, dO_n] at d
    refine ⟨ho, ?_⟩
    by_contra ha
    rw [ite_pos' (not_le.mp ha)] at d
    norm_num at d

/-- The commutator of an even lowering generator of `g_0` with an odd lowering generator is a
combination of odd lowering generators. -/
theorem comm_LE_LO [CharZero K] (odd : Bool) {g c : Gen N M} (hg : IsLE odd g)
    (hc : IsLO odd c) :
    gen K odd g * gen K odd c - gen K odd c * gen K odd g
      ∈ Submodule.span K (gen K odd '' {h | IsLO odd h}) := by
  have e := gen_bracket_low (K := K) odd g c hg.low hc.low
  rw [sgO_of_even_left hg.par, one_smul] at e
  rw [e]
  have hd : DegM (-1) (mat K odd g * mat K odd c - (1 : K) • (mat K odd c * mat K odd g)) := by
    have := (hg.deg (K := K)).mul (hc.deg (K := K))
    have h2 := (hc.deg (K := K)).mul (hg.deg (K := K))
    rw [zero_add] at this
    rw [add_zero] at h2
    exact this.sub (h2.smul _)
  refine lincomb_cL_mem _ odd _ _ ?_ ?_ ?_ ?_
  · intro a b _ hne
    have d := hd _ _ hne
    rw [dO_f, dO_f] at d
    by_cases ha : (a : ℕ) < N
    · rw [ite_pos' ha] at d
      split_ifs at d <;> norm_num at d
    · by_cases hb : (b : ℕ) < N
      · exact ⟨hb, not_lt.mp ha⟩
      · rw [ite_neg' ha, ite_neg' hb] at d
        norm_num at d
  · intro a b hab hne
    have d := hd _ _ hne
    rw [dO_t, dO_f] at d
    by_cases ha : (a : ℕ) < N
    · by_cases hb : (b : ℕ) < N
      · rw [ite_pos' ha, ite_pos' hb] at d
        norm_num at d
      · exact ⟨ha, not_lt.mp hb⟩
    · have hb : ¬ (b : ℕ) < N := fun hb => ha (lt_trans (Fin.lt_def.mp hab) hb)
      rw [ite_neg' ha, ite_neg' hb] at d
      norm_num at d
  · intro a ha hne
    have d := hd _ _ hne
    rw [dO_t, dO_f, ite_pos' ha, ite_pos' ha] at d
    norm_num at d
  · intro ho a hne
    have d := hd _ _ hne
    rw [dO_t, dO_n] at d
    refine ⟨ho, ?_⟩
    by_contra ha
    rw [ite_neg' ha] at d
    norm_num at d

/-! ### Words -/

variable (K) in
/-- The product of the generators along a list. -/
def gprod (odd : Bool) (L : List (Gen N M)) : UO K odd N M := (L.map (gen K odd)).prod

theorem gprod_nil (odd : Bool) : gprod K odd ([] : List (Gen N M)) = 1 := rfl

theorem gprod_cons (odd : Bool) (g : Gen N M) (L : List (Gen N M)) :
    gprod K odd (g :: L) = gen K odd g * gprod K odd L := by
  unfold gprod
  rw [List.map_cons, List.prod_cons]

variable (K) in
/-- The span of the words of length at most `k` in the letters of `S`. -/
def Wd (odd : Bool) (S : Set (Gen N M)) (k : ℕ) : Submodule K (UO K odd N M) :=
  Submodule.span K
    {x | ∃ L : List (Gen N M), (∀ g ∈ L, g ∈ S) ∧ L.length ≤ k ∧ x = gprod K odd L}

theorem Wd_mono (odd : Bool) (S : Set (Gen N M)) {k k' : ℕ} (h : k ≤ k') :
    Wd K odd S k ≤ Wd K odd S k' :=
  Submodule.span_mono (by
    rintro x ⟨L, hL, hk, rfl⟩
    exact ⟨L, hL, hk.trans h, rfl⟩)

theorem gen_mul_Wd (odd : Bool) (S : Set (Gen N M)) {g : Gen N M} (hg : g ∈ S) (k : ℕ) :
    Wd K odd S k ≤ (Wd K odd S (k + 1)).comap (LinearMap.mulLeft K (gen K odd g)) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨L, hL, hk, rfl⟩
  refine Submodule.subset_span ⟨g :: L, ?_, ?_, ?_⟩
  · intro g' hg'
    rcases List.mem_cons.mp hg' with rfl | h
    · exact hg
    · exact hL g' h
  · rw [List.length_cons]
    omega
  · rw [LinearMap.mulLeft_apply, gprod_cons]

theorem span_mul_Wd (odd : Bool) (S : Set (Gen N M)) {y : UO K odd N M}
    (hy : y ∈ Submodule.span K (gen K odd '' S)) {k : ℕ} {x : UO K odd N M}
    (hx : x ∈ Wd K odd S k) : y * x ∈ Wd K odd S (k + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, hg, rfl⟩ := hy
    exact gen_mul_Wd odd S hg k hx
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [add_mul]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c ha

/-- Two words with the same letters differ by a combination of shorter words, when the
commutators of the letters are combinations of letters. -/
theorem gprod_perm (odd : Bool) (S : Set (Gen N M))
    (hS : ∀ g g', g ∈ S → g' ∈ S →
      gen K odd g * gen K odd g' - gen K odd g' * gen K odd g
        ∈ Submodule.span K (gen K odd '' S))
    {L L' : List (Gen N M)} (h : L.Perm L') (hL : ∀ g ∈ L, g ∈ S) :
    gprod K odd L - gprod K odd L' ∈ Wd K odd S (L.length - 1) := by
  induction h with
  | nil =>
    rw [sub_self]
    exact Submodule.zero_mem _
  | @cons x l₁ l₂ p ih =>
    have hx : x ∈ S := hL x List.mem_cons_self
    have hl : ∀ g ∈ l₁, g ∈ S := fun g hg => hL g (List.mem_cons_of_mem _ hg)
    rw [gprod_cons, gprod_cons, ← mul_sub]
    cases l₁ with
    | nil =>
      have e : l₂ = [] := List.perm_nil.mp p.symm
      subst e
      rw [sub_self, mul_zero]
      exact Submodule.zero_mem _
    | cons a l =>
      have := gen_mul_Wd odd S hx _ (ih hl)
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at this
      have e : (a :: l).length - 1 + 1 = (x :: a :: l).length - 1 := by
        simp only [List.length_cons]
        omega
      rwa [e] at this
  | swap x y l =>
    have hy : y ∈ S := hL y List.mem_cons_self
    have hx : x ∈ S := hL x (List.mem_cons_of_mem _ List.mem_cons_self)
    have hl : gprod K odd l ∈ Wd K odd S l.length :=
      Submodule.subset_span ⟨l, fun g hg =>
        hL g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg)), le_refl _, rfl⟩
    rw [gprod_cons, gprod_cons, gprod_cons, gprod_cons, ← mul_assoc, ← mul_assoc, ← sub_mul]
    have := span_mul_Wd odd S (hS y x hy hx) hl
    have e : l.length + 1 = (y :: x :: l).length - 1 := by
      simp only [List.length_cons]
      omega
    rwa [e] at this
  | @trans l₁ l₂ l₃ p₁ p₂ ih₁ ih₂ =>
    have e : gprod K odd l₁ - gprod K odd l₃
        = (gprod K odd l₁ - gprod K odd l₂) + (gprod K odd l₂ - gprod K odd l₃) := by abel
    rw [e]
    refine Submodule.add_mem _ (ih₁ hL) ?_
    have := ih₂ (fun g hg => hL g (p₁.mem_iff.mpr hg))
    rwa [p₁.length_eq.symm] at this

/-! ### Quantisation -/

/-- The type of the even lowering generators of `g_0`. -/
abbrev LE (odd : Bool) (N M : ℕ) : Type := {g : Gen N M // IsLE odd g}

/-- A word whose letters are given, with multiplicities, by an exponent vector. -/
noncomputable def cword (odd : Bool) (e : LE odd N M →₀ ℕ) : List (Gen N M) :=
  (Finsupp.toMultiset e).toList.map Subtype.val

variable (K) in
/-- The quantisation map: a monomial in the even lowering generators goes to a word with these
letters. -/
noncomputable def Qu (odd : Bool) : MvPolynomial (LE odd N M) K →ₗ[K] UO K odd N M :=
  (MvPolynomial.basisMonomials (LE odd N M) K).constr K (fun e => gprod K odd (cword odd e))

theorem Qu_monomial (odd : Bool) (e : LE odd N M →₀ ℕ) :
    Qu K odd (MvPolynomial.monomial e 1) = gprod K odd (cword odd e) := by
  have h := (MvPolynomial.basisMonomials (LE odd N M) K).constr_basis K
    (fun e => gprod K odd (cword odd e)) e
  rwa [MvPolynomial.coe_basisMonomials] at h

theorem cword_mem (odd : Bool) (e : LE odd N M →₀ ℕ) : ∀ g ∈ cword odd e, IsLE odd g := by
  intro g hg
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hg
  exact x.2

theorem cword_length (odd : Bool) (e : LE odd N M →₀ ℕ) :
    (cword odd e).length = e.sum fun _ n => n := by
  unfold cword
  rw [List.length_map, Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

/-- Every word in the even lowering generators of `g_0` is the quantisation of a polynomial of
degree at most its length. -/
theorem word_mem_Qu [CharZero K] (odd : Bool) : ∀ (n : ℕ) (L : List (Gen N M)), L.length = n →
    (∀ g ∈ L, IsLE odd g) →
    gprod K odd L ∈ Submodule.map (Qu K odd)
      (MvPolynomial.restrictTotalDegree (LE odd N M) K n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hn hL
    classical
    set L' : List (LE odd N M) := L.attach.map (fun x => ⟨x.1, hL x.1 x.2⟩) with hL'
    set e : LE odd N M →₀ ℕ := Multiset.toFinsupp (L' : Multiset (LE odd N M)) with he
    have hval : L'.map Subtype.val = L := by
      rw [hL', List.map_map]
      exact List.attach_map_subtype_val L
    have hperm : (cword odd e).Perm L := by
      unfold cword
      rw [he, Multiset.toFinsupp_toMultiset]
      have h1 : ((L' : Multiset (LE odd N M)).toList).Perm L' :=
        Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
      have h2 := h1.map Subtype.val
      rwa [hval] at h2
    have hdeg : (e.sum fun _ k => k) = n := by
      rw [← cword_length odd e, hperm.length_eq, hn]
    have h1 : gprod K odd (cword odd e) ∈ Submodule.map (Qu K odd)
        (MvPolynomial.restrictTotalDegree (LE odd N M) K n) := by
      refine ⟨MvPolynomial.monomial e 1, ?_, Qu_monomial odd e⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree,
        MvPolynomial.totalDegree_monomial e one_ne_zero, hdeg]
    have h2 : gprod K odd L - gprod K odd (cword odd e) ∈ Submodule.map (Qu K odd)
        (MvPolynomial.restrictTotalDegree (LE odd N M) K n) := by
      have hd := gprod_perm (K := K) odd {h | IsLE odd h}
        (fun g g' hg hg' => comm_LE odd hg hg') hperm.symm hL
      rw [hn] at hd
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        have hLn : L = [] := List.length_eq_zero_iff.mp hn
        have hc : cword odd e = [] := List.perm_nil.mp (hLn ▸ hperm)
        rw [hLn, hc, sub_self]
        exact Submodule.zero_mem _
      · refine (Submodule.span_le.mpr ?_ : Wd K odd {h | IsLE odd h} (n - 1) ≤ _) hd
        rintro x ⟨L₂, hL₂, hk, rfl⟩
        have hlt : L₂.length < n := by omega
        have := ih L₂.length hlt L₂ rfl hL₂
        refine Submodule.map_mono ?_ this
        intro q hq
        rw [MvPolynomial.mem_restrictTotalDegree] at hq ⊢
        omega
    have e2 : gprod K odd L = gprod K odd (cword odd e)
        + (gprod K odd L - gprod K odd (cword odd e)) := by abel
    rw [e2]
    exact Submodule.add_mem _ h1 h2

/-! ### Leading terms in the model -/

theorem dite_pos' {α : Sort*} {c : Prop} [Decidable c] (h : c) (a : c → α) (b : ¬c → α) :
    dite c a b = a h := by simp [h]

theorem dite_neg' {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) (a : c → α) (b : ¬c → α) :
    dite c a b = b h := by simp [h]

theorem Theta_eq_sum (lam : Idx N M → K) (X : Matrix (IdxO N M) (IdxO N M) K) :
    Theta lam X = ∑ i, ∑ j, X i j • rhoV lam i j := rfl

/-- The creation part of the operator of a matrix. -/
noncomputable def ellM (X : Matrix (IdxO N M) (IdxO N M) K) : Op K (DV N M) 0 :=
  ∑ i, ∑ j, X i j • y ((posV i, posV j) : Var (DV N M) 0)

theorem opLe_Theta (lam : Idx N M → K) (X : Matrix (IdxO N M) (IdxO N M) K) :
    OpLe K (DV N M) 0 1 (Theta lam X) := by
  rw [Theta_eq_sum]
  exact OpLe.sum _ fun _ _ => OpLe.sum _ fun _ _ => (opLe_rho _ _ _).smul _

theorem opLe_ellM (X : Matrix (IdxO N M) (IdxO N M) K) : OpLe K (DV N M) 0 1 (ellM X) :=
  OpLe.sum _ fun _ _ => OpLe.sum _ fun _ _ => (opLe_y _).smul _

/-- For a lower matrix, the operator and its creation part differ by an operator of degree at
most `0`. -/
theorem opLe_Theta_sub_ellM (lam : Idx N M → K) {X : Matrix (IdxO N M) (IdxO N M) K}
    (hX : LowM X) : OpLe K (DV N M) 0 0 (Theta lam X - ellM X) := by
  have e : Theta lam X - ellM X
      = ∑ i, ∑ j, X i j • (rhoV lam i j - y ((posV i, posV j) : Var (DV N M) 0)) := by
    rw [Theta_eq_sum, ellM, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub]
  rw [e]
  refine OpLe.sum _ fun i _ => OpLe.sum _ fun j _ => ?_
  by_cases h : X i j = 0
  · rw [h, zero_smul]
    exact opLe_zero 0
  · exact (opLe_rho_sub_y (LamV lam) (hX i j h)).smul _

/-- The operator of a lower matrix does not depend on the highest weight. -/
theorem Theta_low_indep (lam lam' : Idx N M → K) {X : Matrix (IdxO N M) (IdxO N M) K}
    (hX : LowM X) : Theta lam X = Theta lam' X := by
  rw [Theta_eq_sum, Theta_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : X i j = 0
  · rw [h, zero_smul, zero_smul]
  · unfold rhoV
    rw [rho_low_indep (LamV lam) (LamV lam') (hX i j h)]

theorem ftm_add_left (p q : MvPolynomial (BVar (DV N M) 0) K)
    (w : ExteriorAlgebra K (FVar (DV N M) 0 → K)) : ftm (p + q) w = ftm p w + ftm q w :=
  Fock.add_tmul p q w

theorem ftm_smul_left (c : K) (p : MvPolynomial (BVar (DV N M) 0) K)
    (w : ExteriorAlgebra K (FVar (DV N M) 0 → K)) : ftm (c • p) w = c • ftm p w :=
  Fock.smul_tmul c p w

theorem ftm_zero_left (w : ExteriorAlgebra K (FVar (DV N M) 0 → K)) :
    ftm (0 : MvPolynomial (BVar (DV N M) 0) K) w = 0 :=
  Fock.zero_tmul w

theorem ftm_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (BVar (DV N M) 0) K)
    (w : ExteriorAlgebra K (FVar (DV N M) 0 → K)) :
    ftm (∑ i ∈ s, f i) w = ∑ i ∈ s, ftm (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ftm_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ftm_add_left, ih]

/-- The linear polynomial of a matrix in the even variables of the Fock space. -/
noncomputable def lpolM (X : Matrix (IdxO N M) (IdxO N M) K) :
    MvPolynomial (BVar (DV N M) 0) K :=
  ∑ i, ∑ j, if h : pv ((posV i, posV j) : Var (DV N M) 0) = false then
    X i j • MvPolynomial.X (⟨(posV i, posV j), h⟩ : BVar (DV N M) 0) else 0

/-- For an even matrix, the creation part is the multiplication by the linear polynomial. -/
theorem ellM_ftm {X : Matrix (IdxO N M) (IdxO N M) K} (hX : ∀ i j, X i j ≠ 0 → pvV i j = false)
    (p : MvPolynomial (BVar (DV N M) 0) K) (w : ExteriorAlgebra K (FVar (DV N M) 0 → K)) :
    ellM X (ftm p w) = ftm (lpolM X * p) w := by
  unfold ellM lpolM
  rw [LinearMap.sum_apply, Finset.sum_mul, ftm_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.sum_apply, Finset.sum_mul, ftm_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply]
  by_cases h : pv ((posV i, posV j) : Var (DV N M) 0) = false
  · rw [dite_pos' h, y_of_even h, smul_mul_assoc, ftm_smul_left]
    rfl
  · have hx : X i j = 0 := by
      by_contra hne
      exact h (hX i j hne)
    rw [dite_neg' h, hx, zero_smul, zero_mul, ftm_zero_left]

theorem word_mem_Fle (odd : Bool) (lam : Idx N M → K) : ∀ L : List (Gen N M),
    repO odd lam (gprod K odd L) vac ∈ Fle K (DV N M) 0 (L.length : ℤ)
  | [] => by
    rw [gprod_nil, map_one, Module.End.one_apply]
    exact vac_mem_Fle
  | g :: L => by
    rw [gprod_cons, map_mul, repO_gen, Module.End.mul_apply]
    have := opLe_Theta lam (mat K odd g) _ _ (word_mem_Fle odd lam L)
    rwa [List.length_cons, Nat.cast_add, Nat.cast_one]

/-- The leading term of a word in the even lowering generators of `g_0`: the product of the
linear polynomials of its letters. -/
theorem word_top (odd : Bool) (lam : Idx N M → K) : ∀ L : List (Gen N M),
    (∀ g ∈ L, IsLE odd g) →
    repO odd lam (gprod K odd L) vac
        - ftm ((L.map (fun g => lpolM (mat K odd g))).prod) 1
      ∈ Fle K (DV N M) 0 ((L.length : ℤ) - 1)
  | [], _ => by
    rw [gprod_nil, map_one, Module.End.one_apply, List.map_nil, List.prod_nil]
    have : (vac : Fock K (DV N M) 0) - ftm 1 1 = 0 := sub_self _
    rw [this]
    exact Submodule.zero_mem _
  | g :: L, hL => by
    have hg : IsLE odd g := hL g List.mem_cons_self
    have ih := word_top odd lam L (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))
    have hu := word_mem_Fle (K := K) odd lam L
    rw [gprod_cons, map_mul, repO_gen, Module.End.mul_apply, List.map_cons, List.prod_cons,
      ← ellM_ftm (fun i j h => (mat_parity odd g i j h).trans hg.par)]
    set u := repO odd lam (gprod K odd L) vac with hu'
    set P := (L.map (fun g => lpolM (mat K odd g))).prod with hP
    have e : Theta lam (mat K odd g) u - ellM (mat K odd g) (ftm P 1)
        = (Theta lam (mat K odd g) - ellM (mat K odd g)) u
          + ellM (mat K odd g) (u - ftm P 1) := by
      rw [LinearMap.sub_apply, map_sub]
      abel
    rw [e]
    have e2 : (((g :: L).length : ℕ) : ℤ) - 1 = (L.length : ℤ) := by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    rw [e2]
    refine Submodule.add_mem _ ?_ ?_
    · have := opLe_Theta_sub_ellM lam (hg.low (K := K)) _ _ hu
      rwa [add_zero] at this
    · have := opLe_ellM (mat K odd g) _ _ ih
      rwa [sub_add_cancel] at this

/-! ### The symbol of the quantisation -/

noncomputable instance : Fintype (Gen N M) :=
  Fintype.ofEquiv
    ((Idx N M × Idx N M) ⊕ (Idx N M × Idx N M) ⊕ (Idx N M × Idx N M) ⊕ Idx N M ⊕ Idx N M)
    { toFun := fun x => match x with
        | .inl p => .T p.1 p.2
        | .inr (.inl p) => .P p.1 p.2
        | .inr (.inr (.inl p)) => .Q p.1 p.2
        | .inr (.inr (.inr (.inl a))) => .Rp a
        | .inr (.inr (.inr (.inr a))) => .Rm a
      invFun := fun g => match g with
        | .T a b => .inl (a, b)
        | .P a b => .inr (.inl (a, b))
        | .Q a b => .inr (.inr (.inl (a, b)))
        | .Rp a => .inr (.inr (.inr (.inl a)))
        | .Rm a => .inr (.inr (.inr (.inr a)))
      left_inv := by rintro (p | p | p | a | a) <;> rfl
      right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl }

variable (K) in
/-- The symbol map: a polynomial in the even lowering generators goes to the polynomial in the
variables of the Fock space obtained by substituting the linear polynomials of the generators. -/
noncomputable def Lpoly (odd : Bool) :
    MvPolynomial (LE odd N M) K →ₐ[K] MvPolynomial (BVar (DV N M) 0) K :=
  MvPolynomial.aeval (fun g => lpolM (mat K odd g.1))

theorem cword_prod (odd : Bool) (e : LE odd N M →₀ ℕ) :
    ((cword odd e).map (fun g => lpolM (mat K odd g))).prod
      = Lpoly K odd (MvPolynomial.monomial e 1) := by
  unfold cword Lpoly
  rw [List.map_map, MvPolynomial.aeval_monomial, map_one, one_mul, ← Multiset.prod_coe,
    ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

theorem lpolM_isHomogeneous (X : Matrix (IdxO N M) (IdxO N M) K) :
    (lpolM X).IsHomogeneous 1 := by
  unfold lpolM
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  split_ifs with h
  · rw [MvPolynomial.smul_eq_C_mul]
    exact MvPolynomial.isHomogeneous_C_mul_X _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem Lpoly_isHomogeneous (odd : Bool) {p : MvPolynomial (LE odd N M) K} {k : ℕ}
    (hp : p.IsHomogeneous k) : (Lpoly K odd p).IsHomogeneous k := by
  have := hp.aeval (fun g : LE odd N M => lpolM (mat K odd g.1))
    (fun g => lpolM_isHomogeneous _)
  rwa [one_mul] at this

theorem mono_smul {σ : Type*} (e : σ →₀ ℕ) (c : K) :
    MvPolynomial.monomial e c = c • MvPolynomial.monomial e (1 : K) := by
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

theorem Qu_monomial_mem (odd : Bool) (lam : Idx N M → K) (e : LE odd N M →₀ ℕ) :
    repO odd lam (Qu K odd (MvPolynomial.monomial e 1)) vac
      ∈ Fle K (DV N M) 0 ((e.sum fun _ n => n : ℕ) : ℤ) := by
  rw [Qu_monomial, ← cword_length odd e]
  exact word_mem_Fle odd lam _

theorem Qu_monomial_top (odd : Bool) (lam : Idx N M → K) (e : LE odd N M →₀ ℕ) :
    repO odd lam (Qu K odd (MvPolynomial.monomial e 1)) vac
        - ftm (Lpoly K odd (MvPolynomial.monomial e 1)) 1
      ∈ Fle K (DV N M) 0 (((e.sum fun _ n => n : ℕ) : ℤ) - 1) := by
  rw [Qu_monomial, ← cword_length odd e, ← cword_prod]
  exact word_top odd lam _ (cword_mem odd e)

/-- The quantisation of a polynomial of degree at most `k` has degree at most `k`. -/
theorem Qu_mem_Fle (odd : Bool) (lam : Idx N M → K) (p : MvPolynomial (LE odd N M) K) :
    repO odd lam (Qu K odd p) vac ∈ Fle K (DV N M) 0 (p.totalDegree : ℤ) := by
  have e : repO odd lam (Qu K odd p) vac
      = ∑ e ∈ p.support, p.coeff e • repO odd lam (Qu K odd (MvPolynomial.monomial e 1)) vac := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mono_smul, map_smul, map_smul, LinearMap.smul_apply]
  rw [e]
  refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
  refine Fle_mono ?_ (Qu_monomial_mem odd lam e)
  exact_mod_cast MvPolynomial.le_totalDegree he

/-- **The leading term of the quantisation.** For a polynomial of degree at most `k`, the vector
`Qu p · vac` and the symbol of the homogeneous component of degree `k` differ by a vector of degree
at most `k - 1`. -/
theorem Qu_top (odd : Bool) (lam : Idx N M → K) (k : ℕ) (p : MvPolynomial (LE odd N M) K)
    (hp : p.totalDegree ≤ k) :
    repO odd lam (Qu K odd p) vac
        - ftm (Lpoly K odd (MvPolynomial.homogeneousComponent k p)) 1
      ∈ Fle K (DV N M) 0 ((k : ℤ) - 1) := by
  classical
  have e1 : repO odd lam (Qu K odd p) vac
      = ∑ e ∈ p.support, p.coeff e • repO odd lam (Qu K odd (MvPolynomial.monomial e 1)) vac := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mono_smul, map_smul, map_smul, LinearMap.smul_apply]
  have e2 : ftm (Lpoly K odd (MvPolynomial.homogeneousComponent k p)) 1
      = ∑ e ∈ p.support, if e.degree = k then
          p.coeff e • ftm (Lpoly K odd (MvPolynomial.monomial e 1)) 1 else 0 := by
    rw [MvPolynomial.homogeneousComponent_apply, map_sum, ftm_sum_left, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [mono_smul, map_smul, ftm_smul_left]
    · rfl
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun e he => ?_
  have hle : (e.sum fun _ n => n) ≤ k := (MvPolynomial.le_totalDegree he).trans hp
  split_ifs with hd
  · rw [← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    have := Qu_monomial_top (K := K) odd lam e
    have hd' : (e.sum fun _ n => n) = k := hd
    rwa [hd'] at this
  · rw [sub_zero]
    refine Submodule.smul_mem _ _ (Fle_mono ?_ (Qu_monomial_mem odd lam e))
    have hd' : (e.sum fun _ n => n) ≠ k := hd
    have : (e.sum fun _ n => n) < k := lt_of_le_of_ne hle hd'
    omega

/-! ### The symbol map is injective -/

/-- The leading entry of the matrix of a generator. -/
def leadI : Gen N M → IdxO N M × IdxO N M
  | .T a b => (some (false, a), some (false, b))
  | .P a b => (some (false, a), some (true, b))
  | .Q a b => (some (true, a), some (false, b))
  | .Rp a => (some (false, a), none)
  | .Rm a => (some (true, a), none)

/-- The normalised lowering generators: `T a b` with `b < a`, `Q a b` with `a < b`, `Rm a`. -/
def IsNL (odd : Bool) : Gen N M → Prop
  | .T a b => b < a
  | .Q a b => a < b
  | .Rm _ => odd = true
  | _ => False

theorem IsLE.nl {odd : Bool} {g : Gen N M} (h : IsLE odd g) : IsNL odd g := by
  cases g with
  | T a b => exact h.1
  | Q a b => exact h.2
  | Rm a => exact h.1
  | P a b => exact h.elim
  | Rp a => exact h.elim

theorem IsLO.nl {odd : Bool} {g : Gen N M} (h : IsLO odd g) : IsNL odd g := by
  cases g with
  | T a b => exact Fin.lt_def.mpr (lt_of_lt_of_le h.1 h.2)
  | Q a b => exact Fin.lt_def.mpr (lt_of_lt_of_le h.1 h.2)
  | Rm a => exact h.1
  | P a b => exact h.elim
  | Rp a => exact h.elim

/-- The matrix of a normalised lowering generator `g'` has the entry `1` at the leading entry of
`g' ` and `0` at the leading entries of the other normalised lowering generators. -/
theorem mat_lead (odd : Bool) {g g' : Gen N M} (hg : IsNL odd g) (hg' : IsNL odd g') :
    mat K odd g' (leadI g).1 (leadI g).2 = if g' = g then 1 else 0 := by
  cases g with
  | T a b =>
    cases g' with
    | T c d =>
      show mat K odd (.T c d) (some (false, a)) (some (false, b)) = _
      rw [mat_T_ff]
      simp only [Gen.T.injEq]
    | Q c d =>
      show mat K odd (.Q c d) (some (false, a)) (some (false, b)) = _
      rw [mat_Q_ff]
      simp
    | Rm c =>
      show mat K odd (.Rm c) (some (false, a)) (some (false, b)) = _
      rw [mat_Rm_ff]
      simp
    | P c d => exact hg'.elim
    | Rp c => exact hg'.elim
  | Q a b =>
    cases g' with
    | T c d =>
      show mat K odd (.T c d) (some (true, a)) (some (false, b)) = _
      rw [mat_T_tf]
      simp
    | Q c d =>
      show mat K odd (.Q c d) (some (true, a)) (some (false, b)) = _
      rw [mat_Q_tf]
      have h2 : ¬ (d = a ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        exact lt_asymm hg hg'
      rw [ite_neg' h2, mul_zero, add_zero]
      simp only [Gen.Q.injEq]
    | Rm c =>
      show mat K odd (.Rm c) (some (true, a)) (some (false, b)) = _
      rw [mat_Rm_tf]
      simp
    | P c d => exact hg'.elim
    | Rp c => exact hg'.elim
  | Rm a =>
    cases g' with
    | T c d =>
      show mat K odd (.T c d) (some (true, a)) none = _
      rw [mat_T_tn]
      simp
    | Q c d =>
      show mat K odd (.Q c d) (some (true, a)) none = _
      rw [mat_Q_tn]
      simp
    | Rm c =>
      have ho : odd = true := hg
      subst ho
      show mat K true (.Rm c) (some (true, a)) none = _
      rw [mat_Rm_tn]
      simp only [Gen.Rm.injEq]
    | P c d => exact hg'.elim
    | Rp c => exact hg'.elim
  | P a b => exact hg.elim
  | Rp a => exact hg.elim

noncomputable instance (odd : Bool) : DecidablePred (IsLE (N := N) (M := M) odd) :=
  fun _ => Classical.propDecidable _

variable (K) in
/-- A left inverse of the symbol map: the leading variable of `g` goes to `g`, the other variables
to `0`. -/
noncomputable def tauL (odd : Bool) :
    MvPolynomial (BVar (DV N M) 0) K →ₐ[K] MvPolynomial (LE odd N M) K :=
  MvPolynomial.aeval (fun v => ∑ g : LE odd N M,
    if ((posV (leadI g.1).1, posV (leadI g.1).2) : Var (DV N M) 0) = v.1
      then MvPolynomial.X g else 0)

theorem tauL_lpolM (odd : Bool) (X : Matrix (IdxO N M) (IdxO N M) K) :
    tauL K odd (lpolM X)
      = ∑ g : LE odd N M, X (leadI g.1).1 (leadI g.1).2 • MvPolynomial.X g := by
  classical
  unfold lpolM tauL
  have key : ∀ i j : IdxO N M,
      MvPolynomial.aeval (fun v : BVar (DV N M) 0 => ∑ g : LE odd N M,
          if ((posV (leadI g.1).1, posV (leadI g.1).2) : Var (DV N M) 0) = v.1
            then (MvPolynomial.X g : MvPolynomial (LE odd N M) K) else 0)
        (if h : pv ((posV i, posV j) : Var (DV N M) 0) = false then
          X i j • (MvPolynomial.X (⟨(posV i, posV j), h⟩ : BVar (DV N M) 0) :
            MvPolynomial (BVar (DV N M) 0) K) else 0)
      = ∑ g : LE odd N M, if (leadI g.1).1 = i ∧ (leadI g.1).2 = j
          then X i j • (MvPolynomial.X g : MvPolynomial (LE odd N M) K) else 0 := by
    intro i j
    have conv : ∀ g : LE odd N M,
        (((posV (leadI g.1).1, posV (leadI g.1).2) : Var (DV N M) 0) = (posV i, posV j))
          ↔ ((leadI g.1).1 = i ∧ (leadI g.1).2 = j) := by
      intro g
      rw [Prod.mk.injEq, posV_injective.eq_iff, posV_injective.eq_iff]
    by_cases h : pv ((posV i, posV j) : Var (DV N M) 0) = false
    · rw [dite_pos' h, map_smul, MvPolynomial.aeval_X, Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [conv g]
      split_ifs
      · rfl
      · rw [smul_zero]
    · rw [dite_neg' h, map_zero]
      symm
      refine Finset.sum_eq_zero fun g _ => ?_
      split_ifs with hc
      · exfalso
        obtain ⟨rfl, rfl⟩ := hc
        apply h
        have hne : mat K odd g.1 (leadI g.1).1 (leadI g.1).2 ≠ 0 := by
          rw [mat_lead odd g.2.nl g.2.nl, ite_pos' rfl]
          exact one_ne_zero
        exact (mat_parity odd g.1 _ _ hne).trans g.2.par
      · rfl
  rw [map_sum]
  simp only [map_sum, key]
  have e2 : ∀ i : IdxO N M, (∑ j : IdxO N M, ∑ g : LE odd N M,
      if (leadI g.1).1 = i ∧ (leadI g.1).2 = j
        then X i j • (MvPolynomial.X g : MvPolynomial (LE odd N M) K) else 0)
      = ∑ g : LE odd N M, ∑ j : IdxO N M,
        if (leadI g.1).1 = i ∧ (leadI g.1).2 = j
          then X i j • (MvPolynomial.X g : MvPolynomial (LE odd N M) K) else 0 :=
    fun i => Finset.sum_comm
  rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have e3 : ∀ i j : IdxO N M,
      (if (leadI g.1).1 = i ∧ (leadI g.1).2 = j
        then X i j • (MvPolynomial.X g : MvPolynomial (LE odd N M) K) else 0)
      = if i = (leadI g.1).1 ∧ j = (leadI g.1).2
        then X i j • (MvPolynomial.X g : MvPolynomial (LE odd N M) K) else 0 := by
    intro i j
    by_cases h : (leadI g.1).1 = i ∧ (leadI g.1).2 = j
    · rw [ite_pos' h, ite_pos' ⟨h.1.symm, h.2.symm⟩]
    · rw [ite_neg' h, ite_neg' (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e3 i j]
  exact sum_sum_ite_and (fun i j => X i j • (MvPolynomial.X g : MvPolynomial (LE odd N M) K)) _ _

theorem tauL_Lpoly (odd : Bool) (p : MvPolynomial (LE odd N M) K) :
    tauL K odd (Lpoly K odd p) = p := by
  classical
  have h : (tauL K odd).comp (Lpoly K odd) = AlgHom.id K (MvPolynomial (LE odd N M) K) := by
    refine MvPolynomial.algHom_ext fun g0 => ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    unfold Lpoly
    rw [MvPolynomial.aeval_X, tauL_lpolM]
    have e : ∀ g : LE odd N M,
        mat K odd g0.1 (leadI g.1).1 (leadI g.1).2 • (MvPolynomial.X g : MvPolynomial (LE odd N M) K)
          = if g = g0 then MvPolynomial.X g else 0 := by
      intro g
      rw [mat_lead odd g.2.nl g0.2.nl]
      by_cases hg : g = g0
      · rw [ite_pos' (congrArg Subtype.val hg).symm, ite_pos' hg, one_smul]
      · rw [ite_neg' (fun h' => hg (Subtype.ext h'.symm)), ite_neg' hg, zero_smul]
    simp only [e]
    rw [Finset.sum_ite_eq' Finset.univ g0, ite_pos' (Finset.mem_univ _)]
  exact congrArg (fun f : MvPolynomial (LE odd N M) K →ₐ[K] MvPolynomial (LE odd N M) K => f p) h

theorem Lpoly_injective (odd : Bool) : Function.Injective (Lpoly K odd (N := N) (M := M)) :=
  Function.LeftInverse.injective (tauL_Lpoly odd)

/-! ### Independence of the leading terms -/

theorem hc_totalDegree_ne_zero {σ : Type*} (p : MvPolynomial σ K) (hp : p ≠ 0) :
    MvPolynomial.homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨e, he, hd⟩ := Finset.exists_mem_eq_sup p.support
    (MvPolynomial.support_nonempty.mpr hp) (fun s => s.sum fun _ e => e)
  intro h
  have hdeg : e.degree = p.totalDegree := hd.symm
  have hc : (MvPolynomial.homogeneousComponent p.totalDegree p).coeff e = 0 := by
    rw [h]
    rfl
  rw [MvPolynomial.coeff_homogeneousComponent, ite_pos' hdeg] at hc
  exact (MvPolynomial.mem_support_iff.mp he) hc

/-- If the quantisation of a polynomial of degree at most `k` has degree at most `k - 1` on the
vacuum, then the polynomial has no component of degree `k`. -/
theorem Qu_lead [CharZero K] (odd : Bool) (lam : Idx N M → K) (k : ℕ)
    (p : MvPolynomial (LE odd N M) K) (hp : p.totalDegree ≤ k)
    (h : repO odd lam (Qu K odd p) vac ∈ Fle K (DV N M) 0 ((k : ℤ) - 1)) :
    MvPolynomial.homogeneousComponent k p = 0 := by
  have h1 := Qu_top odd lam k p hp
  have h2 : ftm (Lpoly K odd (MvPolynomial.homogeneousComponent k p)) 1
      ∈ Fle K (DV N M) 0 ((k : ℤ) - 1) := by
    have := Submodule.sub_mem _ h h1
    rwa [sub_sub_cancel] at this
  have h3 := eq_zero_of_isHomogeneous_of_mem_Fle k _
    (Lpoly_isHomogeneous odd (MvPolynomial.homogeneousComponent_isHomogeneous k p)) h2
  exact Lpoly_injective odd (h3.trans (map_zero _).symm)

/-- The quantisation map is injective on the vacuum: the vectors `g₁ ⋯ g_k · vac`, for the ordered
words in the even lowering generators of `g₀`, are linearly independent. -/
theorem Qu_vac_injective [CharZero K] (odd : Bool) (lam : Idx N M → K)
    (p : MvPolynomial (LE odd N M) K) (h : repO odd lam (Qu K odd p) vac = 0) : p = 0 := by
  by_contra hp
  refine hc_totalDegree_ne_zero p hp (Qu_lead odd lam _ p le_rfl ?_)
  rw [h]
  exact Submodule.zero_mem _

/-- The odd lowering generators, as a type. -/
abbrev LO (odd : Bool) (N M : ℕ) : Type := {g : Gen N M // IsLO odd g}

noncomputable instance (odd : Bool) : DecidablePred (IsLO (N := N) (M := M) odd) :=
  fun _ => Classical.propDecidable _

theorem d_odd_ftm_one {v : Var (DV N M) 0} (hv : pv v = true)
    (P : MvPolynomial (BVar (DV N M) 0) K) :
    d v (ftm P (1 : ExteriorAlgebra K (FVar (DV N M) 0 → K))) = 0 := by
  rw [d_of_odd hv]
  show dF _ (Fock.tmul P 1) = 0
  rw [dF_tmul, CliffordAlgebra.contractLeft_one, Fock.tmul_zero]

theorem pv_lead (odd : Bool) {c : Gen N M} (hc : IsLO odd c) :
    pv ((posV (leadI c).1, posV (leadI c).2) : Var (DV N M) 0) = true := by
  have hne : mat ℚ odd c (leadI c).1 (leadI c).2 ≠ 0 := by
    rw [mat_lead odd hc.nl hc.nl, ite_pos' rfl]
    exact one_ne_zero
  exact (mat_parity odd c _ _ hne).trans hc.par

/-- The annihilation operator of the leading variable of `c₀` picks the term of `c₀`. -/
theorem d_lead_ellM (odd : Bool) {c c₀ : Gen N M} (hc : IsLO odd c) (hc₀ : IsLO odd c₀)
    (P : MvPolynomial (BVar (DV N M) 0) K) :
    d ((posV (leadI c₀).1, posV (leadI c₀).2) : Var (DV N M) 0)
        (ellM (mat K odd c) (ftm P 1))
      = if c = c₀ then ftm P 1 else 0 := by
  classical
  have key : ∀ i j : IdxO N M,
      d ((posV (leadI c₀).1, posV (leadI c₀).2) : Var (DV N M) 0)
        ((mat K odd c i j • y ((posV i, posV j) : Var (DV N M) 0)) (ftm P 1))
      = if i = (leadI c₀).1 ∧ j = (leadI c₀).2 then mat K odd c i j • ftm P 1 else 0 := by
    intro i j
    by_cases hz : mat K odd c i j = 0
    · rw [hz, zero_smul, LinearMap.zero_apply, map_zero, zero_smul]
      split_ifs <;> rfl
    · rw [LinearMap.smul_apply, map_smul, d_y_apply', d_odd_ftm_one (pv_lead odd hc₀),
        map_zero, smul_zero, zero_add]
      by_cases he : i = (leadI c₀).1 ∧ j = (leadI c₀).2
      · rw [ite_pos' he, ite_pos' (by rw [he.1, he.2])]
      · rw [ite_neg' he, ite_neg' (fun h => he ⟨(posV_injective (congrArg Prod.fst h)).symm,
          (posV_injective (congrArg Prod.snd h)).symm⟩), smul_zero]
  unfold ellM
  rw [LinearMap.sum_apply, map_sum]
  have e1 : ∀ i : IdxO N M,
      d ((posV (leadI c₀).1, posV (leadI c₀).2) : Var (DV N M) 0)
        ((∑ j, mat K odd c i j • y ((posV i, posV j) : Var (DV N M) 0)) (ftm P 1))
      = ∑ j, if i = (leadI c₀).1 ∧ j = (leadI c₀).2 then mat K odd c i j • ftm P 1 else 0 := by
    intro i
    rw [LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => key i j
  rw [Finset.sum_congr rfl fun i _ => e1 i,
    sum_sum_ite_and (fun i j => mat K odd c i j • ftm P 1) _ _, mat_lead odd hc₀.nl hc.nl]
  by_cases h : c = c₀
  · rw [ite_pos' h, ite_pos' h, one_smul]
  · rw [ite_neg' h, ite_neg' h, zero_smul]

/-- **Independence in the degree `-1`.** If a combination `∑_c f_c · Qu(p_c) · vac`, over the odd
lowering generators `f_c` and with polynomials of degree at most `k`, has degree at most `k`, then
no `p_c` has a component of degree `k`. -/
theorem QuO_lead [CharZero K] (odd : Bool) (lam : Idx N M → K) (k : ℕ)
    (p : LO odd N M → MvPolynomial (LE odd N M) K) (hp : ∀ c, (p c).totalDegree ≤ k)
    (h : ∑ c, Theta lam (mat K odd c.1) (repO odd lam (Qu K odd (p c)) vac)
      ∈ Fle K (DV N M) 0 (k : ℤ)) (c₀ : LO odd N M) :
    MvPolynomial.homogeneousComponent k (p c₀) = 0 := by
  classical
  have dec : ∀ c : LO odd N M,
      d ((posV (leadI c₀.1).1, posV (leadI c₀.1).2) : Var (DV N M) 0)
          (Theta lam (mat K odd c.1) (repO odd lam (Qu K odd (p c)) vac))
        - (if c = c₀ then
            ftm (Lpoly K odd (MvPolynomial.homogeneousComponent k (p c))) 1 else 0)
      ∈ Fle K (DV N M) 0 ((k : ℤ) - 1) := by
    intro c
    set u := repO odd lam (Qu K odd (p c)) vac with hu
    set P := Lpoly K odd (MvPolynomial.homogeneousComponent k (p c)) with hP
    have hu_mem : u ∈ Fle K (DV N M) 0 (k : ℤ) :=
      Fle_mono (by exact_mod_cast hp c) (Qu_mem_Fle odd lam (p c))
    have htop : u - ftm P 1 ∈ Fle K (DV N M) 0 ((k : ℤ) - 1) := Qu_top odd lam k (p c) (hp c)
    have e : Theta lam (mat K odd c.1) u
        = (Theta lam (mat K odd c.1) - ellM (mat K odd c.1)) u
          + ellM (mat K odd c.1) (u - ftm P 1) + ellM (mat K odd c.1) (ftm P 1) := by
      rw [LinearMap.sub_apply, map_sub]
      abel
    have t1 : d ((posV (leadI c₀.1).1, posV (leadI c₀.1).2) : Var (DV N M) 0)
        ((Theta lam (mat K odd c.1) - ellM (mat K odd c.1)) u)
        ∈ Fle K (DV N M) 0 ((k : ℤ) - 1) := by
      have a := opLe_Theta_sub_ellM lam (c.2.low (K := K)) _ _ hu_mem
      have b := opLe_d (K := K) ((posV (leadI c₀.1).1, posV (leadI c₀.1).2) : Var (DV N M) 0) _ _ a
      have e' : (k : ℤ) + 0 + -1 = (k : ℤ) - 1 := by ring
      rwa [e'] at b
    have t2 : d ((posV (leadI c₀.1).1, posV (leadI c₀.1).2) : Var (DV N M) 0)
        (ellM (mat K odd c.1) (u - ftm P 1)) ∈ Fle K (DV N M) 0 ((k : ℤ) - 1) := by
      have a := opLe_ellM (mat K odd c.1) _ _ htop
      have b := opLe_d (K := K) ((posV (leadI c₀.1).1, posV (leadI c₀.1).2) : Var (DV N M) 0) _ _ a
      have e' : (k : ℤ) - 1 + 1 + -1 = (k : ℤ) - 1 := by ring
      rwa [e'] at b
    rw [e, map_add, map_add, d_lead_ellM odd c.2 c₀.2]
    have hite : (if c.1 = c₀.1 then ftm P (1 : ExteriorAlgebra K (FVar (DV N M) 0 → K)) else 0)
        = if c = c₀ then ftm P 1 else 0 := by
      by_cases hcc : c = c₀
      · rw [ite_pos' hcc, ite_pos' (congrArg Subtype.val hcc)]
      · rw [ite_neg' hcc, ite_neg' (fun h' => hcc (Subtype.ext h'))]
    rw [hite, add_sub_cancel_right]
    exact Submodule.add_mem _ t1 t2
  have hd := opLe_d (K := K) ((posV (leadI c₀.1).1, posV (leadI c₀.1).2) : Var (DV N M) 0) _ _ h
  rw [map_sum] at hd
  have hsum : ∑ c : LO odd N M,
      (d ((posV (leadI c₀.1).1, posV (leadI c₀.1).2) : Var (DV N M) 0)
          (Theta lam (mat K odd c.1) (repO odd lam (Qu K odd (p c)) vac))
        - (if c = c₀ then
            ftm (Lpoly K odd (MvPolynomial.homogeneousComponent k (p c))) 1 else 0))
      ∈ Fle K (DV N M) 0 ((k : ℤ) - 1) := Submodule.sum_mem _ fun c _ => dec c
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ c₀, ite_pos' (Finset.mem_univ _)]
    at hsum
  have e' : (k : ℤ) + -1 = (k : ℤ) - 1 := by ring
  rw [e'] at hd
  have h2 : ftm (Lpoly K odd (MvPolynomial.homogeneousComponent k (p c₀))) 1
      ∈ Fle K (DV N M) 0 ((k : ℤ) - 1) := by
    have := Submodule.sub_mem _ hd hsum
    rwa [sub_sub_cancel] at this
  have h3 := eq_zero_of_isHomogeneous_of_mem_Fle k _
    (Lpoly_isHomogeneous odd (MvPolynomial.homogeneousComponent_isHomogeneous k (p c₀))) h2
  exact Lpoly_injective odd (h3.trans (map_zero _).symm)

theorem totalDegree_le_of_hc {σ : Type*} (p : MvPolynomial σ K) (k : ℕ)
    (hp : p.totalDegree ≤ k + 1) (h : MvPolynomial.homogeneousComponent (k + 1) p = 0) :
    p.totalDegree ≤ k := by
  classical
  refine Finset.sup_le fun e he => ?_
  have h1 : (e.sum fun _ n => n) ≤ k + 1 := (MvPolynomial.le_totalDegree he).trans hp
  have h2 : (e.sum fun _ n => n) ≠ k + 1 := by
    intro hd
    have hdeg : e.degree = k + 1 := hd
    have hc : (MvPolynomial.homogeneousComponent (k + 1) p).coeff e = 0 := by
      rw [h]
      rfl
    rw [MvPolynomial.coeff_homogeneousComponent, ite_pos' hdeg] at hc
    exact (MvPolynomial.mem_support_iff.mp he) hc
  omega

theorem eq_zero_of_hc_zero {σ : Type*} (p : MvPolynomial σ K) (hp : p.totalDegree ≤ 0)
    (h : MvPolynomial.homogeneousComponent 0 p = 0) : p = 0 := by
  by_contra hne
  have h0 : p.totalDegree = 0 := Nat.le_zero.mp hp
  have := hc_totalDegree_ne_zero p hne
  rw [h0] at this
  exact this h

/-- **Independence in the degree `-1`.** The vectors `f_c · g₁ ⋯ g_k · vac`, for the odd lowering
generators `f_c` and the ordered words in the even lowering generators of `g₀`, are linearly
independent. -/
theorem QuO_vac_injective [CharZero K] (odd : Bool) (lam : Idx N M → K) :
    ∀ (k : ℕ) (p : LO odd N M → MvPolynomial (LE odd N M) K), (∀ c, (p c).totalDegree ≤ k) →
      ∑ c, Theta lam (mat K odd c.1) (repO odd lam (Qu K odd (p c)) vac) = 0 → ∀ c, p c = 0 := by
  intro k
  induction k with
  | zero =>
    intro p hp h c
    refine eq_zero_of_hc_zero (p c) (hp c) (QuO_lead odd lam 0 p hp ?_ c)
    rw [h]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro p hp h
    refine ih p (fun c => totalDegree_le_of_hc (p c) k (hp c) (QuO_lead odd lam (k + 1) p hp ?_ c)) h
    rw [h]
    exact Submodule.zero_mem _

end OddSingularVector
