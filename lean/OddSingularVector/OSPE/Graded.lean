/-
The `ε`-grading of the Verma module of `osp(2M|2N)` for the Borel subalgebra (II), and the form of
the vectors of `ε`-degree `0`, `-1` and of positive degree.

This is `OSP/Graded.lean` with the `δ`-degree replaced by the `ε`-degree `dE`, the Verma module
`VermaO` by `VermaE`, and the lowering generators by those of (II). The statements about all the
matrices (`mat_false_eq_FM`, `ec`, `wtG`, `gen_Tdiag_comm`, `dictG`, `cAll`, `decAll`,
`gen_bracket_all`) do not depend on the Borel subalgebra and are used from `OSP/Graded.lean`.

`g = osp(2M|2N)` is graded by the eigenvalues of `ad C_ε`, `C_ε = ∑_{a an ε} T a a` (`CdE`): the
`ε`-degree of a generator is `gdegE`. The Verma module is spanned by the words in the lowering
generators of (II) applied to the highest weight vector (`verma_mem_iSup_ZsE`), a word of degree `d`
is an eigenvector of `C_ε` of eigenvalue `∑_{a an ε} λ_a + d` (`CdE_smul_ZsE`), and so, in
characteristic zero, an eigenvector of `C_ε` lies in the span of the words of its degree
(`mem_ZsE_of_CdE`). Hence:

* `verma_deg_zeroE`: a vector of degree `0` is `QuE p · v`, with `p` a polynomial in the even
  lowering generators of `g_0 = gl(M) ⊕ sp(2N)`;
* `verma_deg_neg_oneE`: a vector of degree `-1` is `∑_c f_c · QuE (p c) · v`, over the odd
  lowering generators `f_c`;
* `verma_deg_posE`: a vector of positive degree is `0`.
-/
import OddSingularVector.OSPE.PBW
import OddSingularVector.OSPE.Weight

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The `ε`-degree of the generators and `C_ε` -/

/-- The `ε`-degree of a generator. -/
def gdegE (g : Gen N M) : ℤ := dE (leadI g).1 - dE (leadI g).2

variable (K N M) in
/-- The sum of the diagonal generators of the `ε`'s. -/
def CdE : UO K false N M :=
  ∑ c : Idx N M, if N ≤ (c : ℕ) then gen K false (.T c c) else 0

theorem sum_ecE (i : IdxO N M) :
    (∑ c : Idx N M, if N ≤ (c : ℕ) then ec K c i else 0) = ((dE i : ℤ) : K) := by
  rcases i with _ | ⟨_ | _, a⟩
  · show (∑ c : Idx N M, if N ≤ (c : ℕ) then (0 : K) else 0) = ((0 : ℤ) : K)
    simp
  · show (∑ c : Idx N M, if N ≤ (c : ℕ) then (if a = c then (1 : K) else 0) else 0)
      = (((if N ≤ (a : ℕ) then 1 else 0 : ℤ)) : K)
    rw [Finset.sum_eq_single a]
    · by_cases ha : N ≤ (a : ℕ)
      · simp [ha]
      · simp [ha]
    · intro c _ hc
      have : ¬ a = c := fun h => hc h.symm
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ a) h
  · show (∑ c : Idx N M, if N ≤ (c : ℕ) then (if a = c then (-1 : K) else 0) else 0)
      = (((if N ≤ (a : ℕ) then -1 else 0 : ℤ)) : K)
    rw [Finset.sum_eq_single a]
    · by_cases ha : N ≤ (a : ℕ)
      · simp [ha]
      · simp [ha]
    · intro c _ hc
      have : ¬ a = c := fun h => hc h.symm
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ a) h

theorem sum_wtGE (g : Gen N M) :
    (∑ c : Idx N M, if N ≤ (c : ℕ) then wtG K g c else 0) = ((gdegE g : ℤ) : K) := by
  have e : ∀ c : Idx N M, (if N ≤ (c : ℕ) then wtG K g c else 0)
      = (if N ≤ (c : ℕ) then ec K c (leadI g).1 else 0)
        - (if N ≤ (c : ℕ) then ec K c (leadI g).2 else 0) := by
    intro c
    unfold wtG
    split_ifs
    · rfl
    · rw [sub_zero]
  rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_sub_distrib, sum_ecE, sum_ecE]
  unfold gdegE
  rw [Int.cast_sub]

/-- `C_ε` acts on the generators by their `ε`-degree. -/
theorem CdE_comm (g : Gen N M) :
    CdE K N M * gen K false g
      = gen K false g * CdE K N M + ((gdegE g : ℤ) : K) • gen K false g := by
  unfold CdE
  rw [Finset.sum_mul, Finset.mul_sum, ← sum_wtGE, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · exact gen_Tdiag_comm false c g
  · rw [zero_mul, mul_zero, zero_smul, add_zero]

/-! ### The degree of the matrices of the generators -/

theorem dE_bar (i : IdxO N M) : dE (barO i) = -dE i := by
  rcases i with _ | ⟨_ | _, a⟩
  · show (0 : ℤ) = -0
    rw [neg_zero]
  · show (if N ≤ (a : ℕ) then (-1 : ℤ) else 0) = -(if N ≤ (a : ℕ) then 1 else 0)
    split_ifs <;> simp
  · show (if N ≤ (a : ℕ) then (1 : ℤ) else 0) = -(if N ≤ (a : ℕ) then -1 else 0)
    split_ifs <;> simp

theorem degME_zero (k : ℤ) : DegME k (0 : Matrix (IdxO N M) (IdxO N M) K) :=
  fun _ _ h => absurd rfl h

theorem degME_FM_single (i j : IdxO N M) :
    DegME (dE i - dE j) (FM K (Matrix.single i j (1 : K))) := by
  rw [FM_single]
  refine (degME_single rfl 1).add ((degME_single ?_ 1).smul _)
  rw [dE_bar, dE_bar]
  ring

theorem degME_mat (g : Gen N M) : DegME (gdegE g) (mat K false g) := by
  rcases mat_false_eq_FM (K := K) g with h | h
  · rw [h]
    exact degME_FM_single _ _
  · rw [h]
    exact degME_zero _

/-! ### The action of a bracket on a vector -/

/-- If every generator of degree `k` maps `u` into `Z`, so does the combination `cAll X` for a
matrix `X` of degree `k`. -/
theorem cAll_smul_memE {V : Type v} [AddCommGroup V] [Module K V]
    [Module (UO K false N M) V] [IsScalarTower K (UO K false N M) V]
    (X : Matrix (IdxO N M) (IdxO N M) K) (k : ℤ) (hX : DegME k X) (u : V) (Z : Submodule K V)
    (h : ∀ g : Gen N M, gdegE g = k → gen K false g • u ∈ Z) :
    (Finsupp.linearCombination K (gen K false) (cAll X)) • u ∈ Z := by
  have key : ∀ i j : IdxO N M, dE i - dE j = k →
      (Finsupp.linearCombination K (gen K false) (dictG K i j)) • u ∈ Z := by
    intro i j hd
    rcases i with _ | ⟨_ | _, a⟩ <;> rcases j with _ | ⟨_ | _, b⟩
    · show (Finsupp.linearCombination K (gen K false) 0) • u ∈ Z
      rw [map_zero, zero_smul]
      exact Submodule.zero_mem _
    · show (Finsupp.linearCombination K (gen K false) (Finsupp.single (.Rm b) (-1))) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      refine Submodule.smul_mem _ _ (h _ ?_)
      rw [← hd]
      show dE (some (true, b) : IdxO N M) - dE (none : IdxO N M)
        = dE (none : IdxO N M) - dE (some (false, b))
      rw [dE_t, dE_f, dE_n]
      split_ifs <;> norm_num
    · show (Finsupp.linearCombination K (gen K false)
        (Finsupp.single (.Rp b) (rhoP K b))) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      refine Submodule.smul_mem _ _ (h _ ?_)
      rw [← hd]
      show dE (some (false, b) : IdxO N M) - dE (none : IdxO N M)
        = dE (none : IdxO N M) - dE (some (true, b))
      rw [dE_t, dE_f, dE_n]
      split_ifs <;> norm_num
    · show (Finsupp.linearCombination K (gen K false) (Finsupp.single (.Rp a) 1)) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      exact Submodule.smul_mem _ _ (h _ hd)
    · show (Finsupp.linearCombination K (gen K false) (Finsupp.single (.T a b) 1)) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      exact Submodule.smul_mem _ _ (h _ hd)
    · show (Finsupp.linearCombination K (gen K false) (Finsupp.single (.P a b) 1)) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      exact Submodule.smul_mem _ _ (h _ hd)
    · show (Finsupp.linearCombination K (gen K false) (Finsupp.single (.Rm a) 1)) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      exact Submodule.smul_mem _ _ (h _ hd)
    · show (Finsupp.linearCombination K (gen K false) (Finsupp.single (.Q a b) 1)) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      exact Submodule.smul_mem _ _ (h _ hd)
    · show (Finsupp.linearCombination K (gen K false)
        (Finsupp.single (.T b a) (sigT K b a))) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      refine Submodule.smul_mem _ _ (h _ ?_)
      rw [← hd]
      show dE (some (false, b) : IdxO N M) - dE (some (false, a) : IdxO N M)
        = dE (some (true, a) : IdxO N M) - dE (some (true, b))
      rw [dE_t, dE_f, dE_t, dE_f]
      split_ifs <;> norm_num
  unfold cAll
  rw [map_smul, map_sum, smul_assoc, Finset.sum_smul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
  rw [map_sum, Finset.sum_smul]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, smul_assoc]
  by_cases hne : X i j = 0
  · rw [hne, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (key i j (hX i j hne))

/-! ### Words in the lowering generators of (II) -/

/-- The lowering generators of (II): `T a b` with `ordE b < ordE a`, and all `Q a b`. -/
def IsLowE : Gen N M → Prop
  | .T a b => ordE b < ordE a
  | .Q _ _ => True
  | _ => False

/-- When `odd = false` the generators `Rp a`, `Rm a` are zero in the enveloping algebra. -/
theorem gen_Rp_zero (a : Idx N M) : gen K false (.Rp a : Gen N M) = 0 := by
  have h := gen_lin (K := K) false (Finsupp.single (.Rp a) 1) (by
    rw [Finsupp.linearCombination_single, one_smul]
    rfl)
  rwa [Finsupp.linearCombination_single, one_smul] at h

theorem gen_Rm_zero (a : Idx N M) : gen K false (.Rm a : Gen N M) = 0 := by
  have h := gen_lin (K := K) false (Finsupp.single (.Rm a) 1) (by
    rw [Finsupp.linearCombination_single, one_smul]
    rfl)
  rwa [Finsupp.linearCombination_single, one_smul] at h

theorem not_low_casesE (g : Gen N M) (h : ¬ IsLowE g) :
    IsPosE g ∨ (∃ a, g = .T a a) ∨ gen K false g = 0 := by
  cases g with
  | T a b =>
    rcases lt_trichotomy (ordE a) (ordE b) with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨a, by rw [ordE_injective h1]⟩)
    · exact absurd h1 h
  | P a b => exact Or.inl trivial
  | Q a b => exact absurd trivial h
  | Rp a => exact Or.inr (Or.inr (gen_Rp_zero a))
  | Rm a => exact Or.inr (Or.inr (gen_Rm_zero a))

theorem IsLowE.lowME {g : Gen N M} (h : IsLowE g) : LowME (mat K false g) := by
  cases g with
  | T a b => exact lowME_T h
  | Q a b => exact lowME_Q a b
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

theorem gdegE_T (a b : Idx N M) :
    gdegE (.T a b : Gen N M)
      = (if N ≤ (a : ℕ) then 1 else 0) - (if N ≤ (b : ℕ) then 1 else 0) :=
  rfl

theorem gdegE_Q (a b : Idx N M) :
    gdegE (.Q a b : Gen N M)
      = (if N ≤ (a : ℕ) then -1 else 0) - (if N ≤ (b : ℕ) then 1 else 0) :=
  rfl

theorem gdegE_P (a b : Idx N M) :
    gdegE (.P a b : Gen N M)
      = (if N ≤ (a : ℕ) then 1 else 0) - (if N ≤ (b : ℕ) then -1 else 0) :=
  rfl

theorem gdegE_Tdiag (a : Idx N M) : gdegE (.T a a : Gen N M) = 0 := by
  rw [gdegE_T, sub_self]

theorem IsLowE.gdeg_le {g : Gen N M} (h : IsLowE g) : gdegE g ≤ 0 := by
  cases g with
  | T a b =>
    rw [gdegE_T]
    by_cases ha : N ≤ (a : ℕ)
    · have hb := ordE_lt_of_ge_N h ha
      rw [ite_pos' ha, ite_pos' hb]
      omega
    · split_ifs <;> omega
  | Q a b =>
    rw [gdegE_Q]
    split_ifs <;> omega
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

/-- The degree of a word. -/
def wdegE (L : List (Gen N M)) : ℤ := (L.map gdegE).sum

theorem wdegE_nil : wdegE ([] : List (Gen N M)) = 0 := rfl

theorem wdegE_cons (g : Gen N M) (L : List (Gen N M)) :
    wdegE (g :: L) = gdegE g + wdegE L := by
  unfold wdegE
  rw [List.map_cons, List.sum_cons]

theorem wdegE_le : ∀ L : List (Gen N M), (∀ g ∈ L, IsLowE g) → wdegE L ≤ 0
  | [], _ => le_rfl
  | g :: L, h => by
    rw [wdegE_cons]
    have h1 := (h g List.mem_cons_self).gdeg_le
    have h2 := wdegE_le L fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    omega

/-- The span of the words of `ε`-degree `d` in the lowering generators of (II), applied to the
highest weight vector. -/
def ZsE (lam : Idx N M → K) (d : ℤ) : Submodule K (VermaE lam) :=
  Submodule.span K {x | ∃ L : List (Gen N M), (∀ g ∈ L, IsLowE g) ∧ wdegE L = d ∧
    x = gprod K false L • hwvE lam}

theorem word_mem_ZsE (lam : Idx N M → K) (L : List (Gen N M))
    (hL : ∀ g ∈ L, IsLowE g) : gprod K false L • hwvE lam ∈ ZsE lam (wdegE L) :=
  Submodule.subset_span ⟨L, hL, rfl, rfl⟩

theorem hwvE_mem_ZsE (lam : Idx N M → K) : hwvE lam ∈ ZsE lam 0 := by
  have := word_mem_ZsE (K := K) lam [] (fun g hg => absurd hg (List.not_mem_nil))
  rwa [gprod_nil, one_smul, wdegE_nil] at this

theorem gen_low_ZsE (lam : Idx N M → K) {g : Gen N M} (hg : IsLowE g) {d : ℤ}
    {x : VermaE lam} (hx : x ∈ ZsE lam d) :
    gen K false g • x ∈ ZsE lam (gdegE g + d) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, hd, rfl⟩ := hx
    refine Submodule.subset_span ⟨g :: L, ?_, ?_, ?_⟩
    · intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | h'
      · exact hg
      · exact hL g' h'
    · rw [wdegE_cons, hd]
    · rw [gprod_cons, mul_smul]
  | zero =>
    rw [smul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [smul_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_alg_comm]
    exact Submodule.smul_mem _ _ hx

/-- A generator maps a word of degree `d` into the span of the words of degree `d` plus the degree
of the generator. -/
theorem gen_word_ZsE [CharZero K] (lam : Idx N M → K) :
    ∀ (n : ℕ) (L : List (Gen N M)), L.length = n → (∀ g ∈ L, IsLowE g) → ∀ g : Gen N M,
      gen K false g • gprod K false L • hwvE lam ∈ ZsE lam (gdegE g + wdegE L) := by
  intro n
  induction n with
  | zero =>
    intro L hlen hL g
    have hnil : L = [] := List.length_eq_zero_iff.mp hlen
    subst hnil
    by_cases hg : IsLowE g
    · exact gen_low_ZsE lam hg (word_mem_ZsE lam [] hL)
    · rw [gprod_nil, one_smul, wdegE_nil, add_zero]
      rcases not_low_casesE (K := K) g hg with hpos | ⟨a, rfl⟩ | h0
      · rw [isPrimitiveE_hwvE lam g hpos]
        exact Submodule.zero_mem _
      · rw [hasWeightO_hwvE lam a, algebraMap_smul, gdegE_Tdiag]
        exact Submodule.smul_mem _ _ (hwvE_mem_ZsE lam)
      · rw [h0, zero_smul]
        exact Submodule.zero_mem _
  | succ n ih =>
    intro L hlen hL g
    by_cases hg : IsLowE g
    · exact gen_low_ZsE lam hg (word_mem_ZsE lam L hL)
    · obtain ⟨g₁, L', rfl⟩ : ∃ g₁ L', L = g₁ :: L' := by
        cases L with
        | nil => exact absurd hlen (by simp)
        | cons g₁ L' => exact ⟨g₁, L', rfl⟩
      have hlen' : L'.length = n := by
        rw [List.length_cons] at hlen
        omega
      have hL' : ∀ g' ∈ L', IsLowE g' := fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
      have hg₁ : IsLowE g₁ := hL g₁ List.mem_cons_self
      rw [gprod_cons, mul_smul, smul_of_bracket (gen_bracket_all (K := K) false g g₁),
        wdegE_cons]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
      · refine cAll_smul_memE _ (gdegE g + gdegE g₁) ?_ _ _ fun h hh => ?_
        · have h1 := (degME_mat (K := K) g).mul (degME_mat (K := K) g₁)
          have h2 := (degME_mat (K := K) g₁).mul (degME_mat (K := K) g)
          rw [add_comm] at h2
          exact h1.sub (h2.smul _)
        · have := ih L' hlen' hL' h
          rwa [hh, add_assoc] at this
      · have := gen_low_ZsE lam hg₁ (ih L' hlen' hL' g)
        rwa [add_left_comm] at this

/-- The Verma module of (II) is spanned by the words in the lowering generators applied to the
highest weight vector. -/
theorem verma_mem_iSup_ZsE [CharZero K] (lam : Idx N M → K) (w : VermaE lam) :
    w ∈ ⨆ d : ℤ, ZsE lam d := by
  have key : ∀ x : UO K false N M, ∀ u ∈ ⨆ d : ℤ, ZsE lam d,
      x • u ∈ ⨆ d : ℤ, ZsE lam d := by
    intro x
    induction x using UO_induction with
    | h0 c =>
      intro u hu
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ _ hu
    | h1 g =>
      intro u hu
      refine Submodule.iSup_induction (p := fun d : ℤ => ZsE lam d)
        (motive := fun u => gen K false g • u ∈ ⨆ d : ℤ, ZsE lam d) hu ?_ ?_ ?_
      · intro d u hu
        induction hu using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨L, hL, _, rfl⟩ := hu
          exact Submodule.mem_iSup_of_mem _ (gen_word_ZsE lam _ L rfl hL g)
        | zero =>
          rw [smul_zero]
          exact Submodule.zero_mem _
        | add x y _ _ hx hy =>
          rw [smul_add]
          exact Submodule.add_mem _ hx hy
        | smul c x _ hx =>
          rw [smul_alg_comm]
          exact Submodule.smul_mem _ _ hx
      · rw [smul_zero]
        exact Submodule.zero_mem _
      · intro x y hx hy
        rw [smul_add]
        exact Submodule.add_mem _ hx hy
    | hmul x y hx hy =>
      intro u hu
      rw [mul_smul]
      exact hx _ (hy u hu)
    | hadd x y hx hy =>
      intro u hu
      rw [add_smul]
      exact Submodule.add_mem _ (hx u hu) (hy u hu)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (vermaIdealE lam) w
  have e : (Submodule.Quotient.mk x : VermaE lam) = x • hwvE lam := by
    unfold hwvE
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [e]
  exact key x _ (Submodule.mem_iSup_of_mem 0 (hwvE_mem_ZsE lam))

/-! ### The eigenvalue of `C_ε` -/

/-- The sum of the `λ_a` over the `ε`'s. -/
def lamDE (lam : Idx N M → K) : K := ∑ c : Idx N M, if N ≤ (c : ℕ) then lam c else 0

theorem CdE_smul_hwvE (lam : Idx N M → K) :
    CdE K N M • hwvE lam = lamDE lam • hwvE lam := by
  unfold CdE lamDE
  rw [Finset.sum_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [hasWeightO_hwvE lam c, algebraMap_smul]
  · rw [zero_smul, zero_smul]

theorem CdE_smul_word (lam : Idx N M → K) : ∀ L : List (Gen N M),
    CdE K N M • gprod K false L • hwvE lam
      = (lamDE lam + ((wdegE L : ℤ) : K)) • gprod K false L • hwvE lam
  | [] => by
    rw [gprod_nil, one_smul, CdE_smul_hwvE, wdegE_nil, Int.cast_zero, add_zero]
  | g :: L => by
    have ih := CdE_smul_word lam L
    have e1 : CdE K N M • gen K false g • gprod K false L • hwvE lam
        = gen K false g • CdE K N M • gprod K false L • hwvE lam
          + ((gdegE g : ℤ) : K) • gen K false g • gprod K false L • hwvE lam := by
      rw [← mul_smul, CdE_comm, add_smul, mul_smul, smul_assoc]
    rw [gprod_cons, mul_smul, e1, ih,
      smul_alg_comm (lamDE lam + ((wdegE L : ℤ) : K)) (gen K false g)
        (gprod K false L • hwvE lam),
      ← add_smul, wdegE_cons, Int.cast_add]
    congr 1
    ring

theorem CdE_smul_ZsE (lam : Idx N M → K) {d : ℤ} {u : VermaE lam}
    (hu : u ∈ ZsE lam d) : CdE K N M • u = (lamDE lam + (d : K)) • u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨L, _, hd, rfl⟩ := hu
    rw [CdE_smul_word, hd]
  | zero => rw [smul_zero, smul_zero]
  | add x y _ _ hx hy => rw [smul_add, hx, hy, smul_add]
  | smul c x _ hx => rw [smul_alg_comm c (CdE K N M) x, hx, smul_comm]

/-- In characteristic zero, an eigenvector of `C_ε` of eigenvalue `∑_{a an ε} λ_a + d` lies in the
span of the words of degree `d`. -/
theorem mem_ZsE_of_CdE [CharZero K] (lam : Idx N M → K) (d₀ : ℤ)
    {w : VermaE lam} (hC : CdE K N M • w = (lamDE lam + (d₀ : K)) • w) :
    w ∈ ZsE lam d₀ := by
  classical
  have hw' := verma_mem_iSup_ZsE lam w
  rw [iSup_split_single (fun d : ℤ => ZsE lam d) d₀] at hw'
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hw'
  let f : Module.End K (VermaE lam) := actO (VermaE lam) (CdE K N M)
  have haE : a ∈ f.eigenspace (lamDE lam + (d₀ : K)) :=
    Module.End.mem_eigenspace_iff.mpr (CdE_smul_ZsE lam ha)
  have hbE' : b ∈ ⨆ (μ) (_ : μ ≠ lamDE lam + (d₀ : K)), f.eigenspace μ := by
    refine (iSup₂_le fun d hd => ?_ : (⨆ (d : ℤ) (_ : d ≠ d₀), ZsE lam d)
      ≤ ⨆ (μ) (_ : μ ≠ lamDE lam + (d₀ : K)), f.eigenspace μ) hb
    have hne : lamDE lam + (d : K) ≠ lamDE lam + (d₀ : K) :=
      fun e => hd (Int.cast_injective (add_left_cancel e))
    exact le_trans (fun u hu => Module.End.mem_eigenspace_iff.mpr (CdE_smul_ZsE lam hu))
      (le_iSup₂_of_le (lamDE lam + (d : K)) hne le_rfl)
  have hbE : b ∈ f.eigenspace (lamDE lam + (d₀ : K)) := by
    have e : b = w - a := by rw [← hab]; abel
    rw [e]
    exact Submodule.sub_mem _ (Module.End.mem_eigenspace_iff.mpr hC) haE
  have hb0 : b = 0 :=
    Submodule.disjoint_def.mp ((Module.End.eigenspaces_iSupIndep f) (lamDE lam + (d₀ : K)))
      b hbE hbE'
  rw [← hab, hb0, add_zero]
  exact ha

/-! ### The vectors of positive degree -/

theorem ZsE_pos (lam : Idx N M → K) {d : ℤ} (hd : 0 < d) {w : VermaE lam}
    (hw : w ∈ ZsE lam d) : w = 0 := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨L, hL, hd', rfl⟩ := hu
    have := wdegE_le L hL
    omega
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul c x _ hx => rw [hx, smul_zero]

/-- A vector of positive `ε`-degree is zero. -/
theorem verma_deg_posE [CharZero K] (lam : Idx N M → K) (d : ℤ) (hd : 0 < d)
    {w : VermaE lam} (hC : CdE K N M • w = (lamDE lam + (d : K)) • w) : w = 0 :=
  ZsE_pos lam hd (mem_ZsE_of_CdE lam d hC)

/-! ### The lowering generators of degree `0` and `-1` -/

theorem lincomb_cLE_mem_LEE {A : Type*} [AddCommGroup A] [Module K A] (f : Gen N M → A)
    (X : Matrix (IdxO N M) (IdxO N M) K) (hd : DegME 0 X) :
    Finsupp.linearCombination K f (cLE X) ∈ Submodule.span K (f '' {h | IsLEE h}) := by
  refine lincomb_cLE_mem _ _ _ ?_ ?_ ?_
  · intro a b hba hne
    have d := hd _ _ hne
    rw [dE_f, dE_f] at d
    exact ⟨hba, block_iff_of_dE d⟩
  · intro a b hab hne
    have d := hd _ _ hne
    rw [dE_t, dE_f] at d
    refine ⟨?_, le_of_lt hab⟩
    split_ifs at d <;> omega
  · intro a ha _
    exact ⟨ha, le_refl a⟩

theorem lincomb_cLE_mem_LOE {A : Type*} [AddCommGroup A] [Module K A] (f : Gen N M → A)
    (X : Matrix (IdxO N M) (IdxO N M) K) (hd : DegME (-1) X) :
    Finsupp.linearCombination K f (cLE X) ∈ Submodule.span K (f '' {h | IsLOE h}) := by
  refine lincomb_cLE_mem _ _ _ ?_ ?_ ?_
  · intro a b _ hne
    have d := hd _ _ hne
    rw [dE_f, dE_f] at d
    refine ⟨?_, ?_⟩ <;> split_ifs at d <;> omega
  · intro a b hab hne
    have d := hd _ _ hne
    have hab' : (a : ℕ) < b := Fin.lt_def.mp hab
    rw [dE_t, dE_f] at d
    refine ⟨?_, ?_⟩ <;> split_ifs at d <;> omega
  · intro a ha hne
    have d := hd _ _ hne
    rw [dE_t, dE_f] at d
    exfalso
    split_ifs at d <;> omega

/-- A generator whose matrix is lower triangular for (II) is the combination `cLE` of the
normalised lowering generators. -/
theorem gen_eq_cLE [CharZero K] (g : Gen N M) (hl : LowME (mat K false g)) :
    gen K false g = Finsupp.linearCombination K (gen K false) (cLE (mat K false g)) := by
  have h := gen_lin (K := K) false (Finsupp.single g 1 - cLE (mat K false g)) (by
    rw [map_sub, Finsupp.linearCombination_single, one_smul,
      decLE _ (starM_mat false g) hl (fun i => mat_none g i), sub_self])
  rw [map_sub, Finsupp.linearCombination_single, one_smul] at h
  exact sub_eq_zero.mp h

theorem low_deg_zero_memE [CharZero K] {g : Gen N M} (hg : IsLowE g) (h0 : gdegE g = 0) :
    gen K false g ∈ Submodule.span K (gen K false '' {h | IsLEE h}) := by
  rw [gen_eq_cLE g hg.lowME]
  refine lincomb_cLE_mem_LEE _ _ ?_
  have := degME_mat (K := K) g
  rwa [h0] at this

theorem low_deg_neg_one_memE [CharZero K] {g : Gen N M} (hg : IsLowE g)
    (h1 : gdegE g = -1) :
    gen K false g ∈ Submodule.span K (gen K false '' {h | IsLOE h}) := by
  rw [gen_eq_cLE g hg.lowME]
  refine lincomb_cLE_mem_LOE _ _ ?_
  have := degME_mat (K := K) g
  rwa [h1] at this

/-! ### The vectors of degree `0` -/

theorem word_deg_zeroE [CharZero K] : ∀ L : List (Gen N M),
    (∀ g ∈ L, IsLowE g) → wdegE L = 0 → gprod K false L ∈ Wd K false {h | IsLEE h} L.length
  | [], _, _ =>
    Submodule.subset_span ⟨[], fun g hg => absurd hg List.not_mem_nil, le_rfl, rfl⟩
  | g :: L, hL, hd => by
    have hg := hL g List.mem_cons_self
    have hL' : ∀ g' ∈ L, IsLowE g' := fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
    rw [wdegE_cons] at hd
    have h1 := hg.gdeg_le
    have h2 := wdegE_le L hL'
    have hg0 : gdegE g = 0 := by omega
    have hL0 : wdegE L = 0 := by omega
    rw [gprod_cons, List.length_cons]
    exact span_mul_Wd false _ (low_deg_zero_memE hg hg0) (word_deg_zeroE L hL' hL0)

theorem Wd_formE [CharZero K] {k : ℕ} {x : UO K false N M}
    (hx : x ∈ Wd K false {h | IsLEE h} k) :
    ∃ p : MvPolynomial (LEE N M) K, x = QuE K p := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, _, rfl⟩ := hx
    have hm := word_mem_QuE (K := K) L.length L rfl hL
    obtain ⟨p, _, hp⟩ := Submodule.mem_map.mp hm
    exact ⟨p, hp.symm⟩
  | zero => exact ⟨0, (map_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, (map_add _ _ _).symm⟩
  | smul c x _ hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨c • p, (map_smul _ _ _).symm⟩

theorem ZsE_zero_form [CharZero K] (lam : Idx N M → K) {w : VermaE lam}
    (hw : w ∈ ZsE lam 0) :
    ∃ p : MvPolynomial (LEE N M) K, w = QuE K p • hwvE lam := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨L, hL, hd, rfl⟩ := hu
    obtain ⟨p, hp⟩ := Wd_formE (K := K) (word_deg_zeroE L hL hd)
    exact ⟨p, by rw [hp]⟩
  | zero => exact ⟨0, by rw [map_zero, zero_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, by rw [map_add, add_smul]⟩
  | smul c x _ hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨c • p, by rw [map_smul, smul_assoc]⟩

/-- **The vectors of `ε`-degree `0`.** An eigenvector of `C_ε` of eigenvalue `∑_{a an ε} λ_a` is
`QuE p · v` for a polynomial `p` in the even lowering generators of `g_0`. -/
theorem verma_deg_zeroE [CharZero K] (lam : Idx N M → K) {w : VermaE lam}
    (hC : CdE K N M • w = lamDE lam • w) :
    ∃ p : MvPolynomial (LEE N M) K, w = QuE K p • hwvE lam := by
  refine ZsE_zero_form lam (mem_ZsE_of_CdE lam 0 ?_)
  rw [hC, Int.cast_zero, add_zero]

/-! ### The vectors of degree `-1` -/

variable (K N M) in
/-- The span of the products of an odd lowering generator and a word in the even lowering
generators of `g_0`. -/
def M1E : Submodule K (UO K false N M) :=
  Submodule.span K {x | ∃ (c : Gen N M) (L : List (Gen N M)), IsLOE c ∧
    (∀ g ∈ L, IsLEE g) ∧ x = gen K false c * gprod K false L}

theorem LO_mul_wordE {z : UO K false N M}
    (hz : z ∈ Submodule.span K (gen K false '' {h | IsLOE h})) (L : List (Gen N M))
    (hL : ∀ g ∈ L, IsLEE g) : z * gprod K false L ∈ M1E K N M := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc, rfl⟩ := hz
    exact Submodule.subset_span ⟨c, L, hc, hL, rfl⟩
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ hx

theorem LO_mul_WdE {z : UO K false N M}
    (hz : z ∈ Submodule.span K (gen K false '' {h | IsLOE h})) {k : ℕ} {x : UO K false N M}
    (hx : x ∈ Wd K false {h | IsLEE h} k) : z * x ∈ M1E K N M := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, _, rfl⟩ := hx
    exact LO_mul_wordE hz L hL
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hx

theorem LE_mul_M1E [CharZero K] {y : UO K false N M}
    (hy : y ∈ Submodule.span K (gen K false '' {h | IsLEE h})) {x : UO K false N M}
    (hx : x ∈ M1E K N M) : y * x ∈ M1E K N M := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, hg, rfl⟩ := hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, L, hc, hL, rfl⟩ := hx
      have e : gen K false g * (gen K false c * gprod K false L)
          = gen K false c * gprod K false (g :: L)
            + (gen K false g * gen K false c - gen K false c * gen K false g)
              * gprod K false L := by
        rw [gprod_cons, sub_mul, mul_assoc, mul_assoc]
        abel
      rw [e]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨c, g :: L, hc, ?_, rfl⟩)
        (LO_mul_wordE (comm_LE_LOE hg hc) L hL)
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | h'
      · exact hg
      · exact hL g' h'
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ hx
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ hx

theorem word_deg_neg_oneE [CharZero K] : ∀ L : List (Gen N M),
    (∀ g ∈ L, IsLowE g) → wdegE L = -1 → gprod K false L ∈ M1E K N M
  | [], _, hd => by
    rw [wdegE_nil] at hd
    omega
  | g :: L, hL, hd => by
    have hg := hL g List.mem_cons_self
    have hL' : ∀ g' ∈ L, IsLowE g' := fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
    rw [wdegE_cons] at hd
    have h1 := hg.gdeg_le
    have h2 := wdegE_le L hL'
    rw [gprod_cons]
    by_cases hg0 : gdegE g = 0
    · exact LE_mul_M1E (low_deg_zero_memE hg hg0) (word_deg_neg_oneE L hL' (by omega))
    · have hg1 : gdegE g = -1 := by omega
      exact LO_mul_WdE (low_deg_neg_one_memE hg hg1) (word_deg_zeroE L hL' (by omega))

theorem M1_formE [CharZero K] {x : UO K false N M} (hx : x ∈ M1E K N M) :
    ∃ p : LOE N M → MvPolynomial (LEE N M) K,
      x = ∑ c, gen K false c.1 * QuE K (p c) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, L, hc, hL, rfl⟩ := hx
    have hm := word_mem_QuE (K := K) L.length L rfl hL
    obtain ⟨q, _, hq⟩ := Submodule.mem_map.mp hm
    refine ⟨fun c' => if c' = ⟨c, hc⟩ then q else 0, ?_⟩
    rw [Finset.sum_eq_single (⟨c, hc⟩ : LOE N M)]
    · show gen K false c * gprod K false L
        = gen K false c * QuE K (if (⟨c, hc⟩ : LOE N M) = ⟨c, hc⟩ then q else 0)
      rw [ite_pos' rfl, hq]
    · intro c' _ hne
      show gen K false c'.1 * QuE K (if c' = ⟨c, hc⟩ then q else 0) = 0
      rw [ite_neg' hne, map_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  | zero => exact ⟨fun _ => 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    refine ⟨fun c => p c + q c, ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [map_add, mul_add]
  | smul a x _ hx =>
    obtain ⟨p, rfl⟩ := hx
    refine ⟨fun c => a • p c, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, mul_smul_comm]

theorem ZsE_neg_one_form [CharZero K] (lam : Idx N M → K) {w : VermaE lam}
    (hw : w ∈ ZsE lam (-1)) :
    ∃ p : LOE N M → MvPolynomial (LEE N M) K,
      w = ∑ c, (gen K false c.1 * QuE K (p c)) • hwvE lam := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨L, hL, hd, rfl⟩ := hu
    obtain ⟨p, hp⟩ := M1_formE (K := K) (word_deg_neg_oneE L hL hd)
    exact ⟨p, by rw [hp, Finset.sum_smul]⟩
  | zero => exact ⟨fun _ => 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    refine ⟨fun c => p c + q c, ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [map_add, mul_add, add_smul]
  | smul a x _ hx =>
    obtain ⟨p, rfl⟩ := hx
    refine ⟨fun c => a • p c, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, mul_smul_comm, smul_assoc]

/-- **The vectors of `ε`-degree `-1`.** An eigenvector of `C_ε` of eigenvalue
`∑_{a an ε} λ_a - 1` is `∑_c f_c · QuE (p c) · v`, the sum over the odd lowering generators `f_c`
of (II), with polynomials `p c` in the even lowering generators of `g_0`. -/
theorem verma_deg_neg_oneE [CharZero K] (lam : Idx N M → K) {w : VermaE lam}
    (hC : CdE K N M • w = (lamDE lam - 1) • w) :
    ∃ p : LOE N M → MvPolynomial (LEE N M) K,
      w = ∑ c, (gen K false c.1 * QuE K (p c)) • hwvE lam := by
  refine ZsE_neg_one_form lam (mem_ZsE_of_CdE lam (-1) ?_)
  rw [hC, Int.cast_neg, Int.cast_one, sub_eq_add_neg]

end OddSingularVector
