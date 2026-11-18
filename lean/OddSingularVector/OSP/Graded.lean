/-
The `δ`-grading of the Verma module of `osp`, and the form of the vectors of `δ`-degree `0`, `-1`
and of positive degree.

`g = osp` is graded by the eigenvalues of `ad C_δ`, `C_δ = ∑_{a a δ} T a a`: the `δ`-degree of a
generator is `gdeg`. The Verma module is spanned by the words in the lowering generators applied to
the highest weight vector (`verma_mem_iSup_Zs`), a word of degree `d` is an eigenvector of `C_δ` of
eigenvalue `∑_{a a δ} λ_a + d` (`Cd_smul_Zs`), and so, in characteristic zero, an eigenvector of
`C_δ` lies in the span of the words of its degree (`mem_Zs_of_Cd`). Hence:

* `verma_deg_zero`: a vector of degree `0` is `Qu p · v`, with `p` a polynomial in the even
  lowering generators of `g_0`;
* `verma_deg_neg_one`: a vector of degree `-1` is `∑_c f_c · Qu (p c) · v`, over the odd lowering
  generators `f_c`;
* `verma_deg_pos`: a vector of positive degree is `0`.

The brackets of arbitrary generators are read off from the matrices with `cAll`, `decAll`, the
analogue for all matrices of `cL`, `decL`.
-/
import OddSingularVector.OSP.PBW

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The generators as `FM` of matrix units -/

theorem mat_true_eq_FM (g : Gen N M) :
    mat K true g = FM K (Matrix.single (leadI g).1 (leadI g).2 1) := by
  cases g with
  | T a b => exact (FM_ff true a b).symm
  | P a b => exact (FM_ft true a b).symm
  | Q a b => exact (FM_tf true a b).symm
  | Rp a => exact (FM_fn a).symm
  | Rm a => exact (FM_tn a).symm

theorem mat_false_eq_FM (g : Gen N M) :
    mat K false g = FM K (Matrix.single (leadI g).1 (leadI g).2 1) ∨ mat K false g = 0 := by
  cases g with
  | T a b => exact Or.inl (FM_ff false a b).symm
  | P a b => exact Or.inl (FM_ft false a b).symm
  | Q a b => exact Or.inl (FM_tf false a b).symm
  | Rp a => exact Or.inr rfl
  | Rm a => exact Or.inr rfl

theorem mat_eq_FM_or (odd : Bool) (g : Gen N M) :
    mat K odd g = FM K (Matrix.single (leadI g).1 (leadI g).2 1) ∨ mat K odd g = 0 := by
  cases odd
  · exact mat_false_eq_FM g
  · exact Or.inl (mat_true_eq_FM g)

/-! ### Diagonal matrices and weights -/

/-- A function on the basis that is odd under the bar. -/
theorem diag_comm_FM (ω : IdxO N M → K) (hω : ∀ i, ω (barO i) = -ω i) (i j : IdxO N M) :
    Matrix.diagonal ω * FM K (Matrix.single i j 1) - FM K (Matrix.single i j 1) * Matrix.diagonal ω
      = (ω i - ω j) • FM K (Matrix.single i j 1) := by
  rw [FM_single]
  ext a b
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply, smul_eq_mul,
    smul_eq_mul]
  by_cases h1 : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h1
    ring
  · by_cases h2 : barO j = a ∧ barO i = b
    · obtain ⟨rfl, rfl⟩ := h2
      rw [hω, hω]
      ring
    · rw [ite_neg' h1, ite_neg' h2]
      ring

variable (K) in
/-- The eigenvalue of `T c c` on a basis vector. -/
def ec (c : Idx N M) : IdxO N M → K
  | some (false, a) => if a = c then 1 else 0
  | some (true, a) => if a = c then -1 else 0
  | none => 0

theorem ec_bar (c : Idx N M) (i : IdxO N M) : ec K c (barO i) = -ec K c i := by
  rcases i with _ | ⟨_ | _, a⟩
  · show (0 : K) = -0
    rw [neg_zero]
  · show (if a = c then (-1 : K) else 0) = -(if a = c then 1 else 0)
    split_ifs <;> simp
  · show (if a = c then (1 : K) else 0) = -(if a = c then -1 else 0)
    split_ifs <;> simp

theorem mat_Tdiag (odd : Bool) (c : Idx N M) :
    mat K odd (.T c c) = Matrix.diagonal (ec K c) := by
  show Matrix.single (some (false, c)) (some (false, c)) 1
      + sigT K c c • Matrix.single (some (true, c)) (some (true, c)) 1 = _
  rw [sigT_self]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply,
    Matrix.diagonal_apply]
  rcases i with _ | ⟨_ | _, a⟩ <;> rcases j with _ | ⟨_ | _, b⟩
  · simp [ec]
  · simp
  · simp
  · simp
  · by_cases hab : a = b
    · subst hab
      by_cases hac : a = c
      · subst hac
        simp [ec]
      · have hca : ¬ c = a := fun h => hac h.symm
        simp [ec, hac, hca]
    · by_cases hca : c = a
      · subst hca
        simp [hab]
      · simp [hab, hca]
  · simp
  · simp
  · simp
  · by_cases hab : a = b
    · subst hab
      by_cases hac : a = c
      · subst hac
        simp [ec]
      · have hca : ¬ c = a := fun h => hac h.symm
        simp [ec, hac, hca]
    · by_cases hca : c = a
      · subst hca
        simp [hab]
      · simp [hab, hca]

variable (K) in
/-- The weight of a generator: the eigenvalue of `ad (T c c)`. -/
def wtG (g : Gen N M) (c : Idx N M) : K := ec K c (leadI g).1 - ec K c (leadI g).2

theorem mat_Tdiag_comm (odd : Bool) (c : Idx N M) (g : Gen N M) :
    mat K odd (.T c c) * mat K odd g - mat K odd g * mat K odd (.T c c)
      = wtG K g c • mat K odd g := by
  rw [mat_Tdiag]
  rcases mat_eq_FM_or (K := K) odd g with h | h
  · rw [h]
    exact diag_comm_FM _ (ec_bar c) _ _
  · rw [h, mul_zero, zero_mul, sub_self, smul_zero]

/-- The diagonal generators act on the generators by their weights. -/
theorem gen_Tdiag_comm (odd : Bool) (c : Idx N M) (g : Gen N M) :
    gen K odd (.T c c) * gen K odd g
      = gen K odd g * gen K odd (.T c c) + wtG K g c • gen K odd g := by
  have h := gen_bracket (K := K) odd (.T c c) g (Finsupp.single g (wtG K g c)) (by
    rw [sgO_Tdiag, one_smul, Finsupp.linearCombination_single]
    exact mat_Tdiag_comm odd c g)
  rw [sgO_Tdiag, one_smul, Finsupp.linearCombination_single] at h
  rw [← h]
  abel

/-- The `δ`-degree of a generator. -/
def gdeg (g : Gen N M) : ℤ := dO (leadI g).1 - dO (leadI g).2

variable (K N M) in
/-- The sum of the diagonal generators of the `δ`'s. -/
def Cd (odd : Bool) : UO K odd N M :=
  ∑ c : Idx N M, if (c : ℕ) < N then gen K odd (.T c c) else 0

theorem sum_ec (i : IdxO N M) :
    (∑ c : Idx N M, if (c : ℕ) < N then ec K c i else 0) = ((dO i : ℤ) : K) := by
  rcases i with _ | ⟨_ | _, a⟩
  · show (∑ c : Idx N M, if (c : ℕ) < N then (0 : K) else 0) = ((0 : ℤ) : K)
    simp
  · show (∑ c : Idx N M, if (c : ℕ) < N then (if a = c then (1 : K) else 0) else 0)
      = (((if (a : ℕ) < N then 1 else 0 : ℤ)) : K)
    rw [Finset.sum_eq_single a]
    · by_cases ha : (a : ℕ) < N
      · simp [ha]
      · simp [ha]
    · intro c _ hc
      have : ¬ a = c := fun h => hc h.symm
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ a) h
  · show (∑ c : Idx N M, if (c : ℕ) < N then (if a = c then (-1 : K) else 0) else 0)
      = (((if (a : ℕ) < N then -1 else 0 : ℤ)) : K)
    rw [Finset.sum_eq_single a]
    · by_cases ha : (a : ℕ) < N
      · simp [ha]
      · simp [ha]
    · intro c _ hc
      have : ¬ a = c := fun h => hc h.symm
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ a) h

theorem sum_wtG (g : Gen N M) :
    (∑ c : Idx N M, if (c : ℕ) < N then wtG K g c else 0) = ((gdeg g : ℤ) : K) := by
  have e : ∀ c : Idx N M, (if (c : ℕ) < N then wtG K g c else 0)
      = (if (c : ℕ) < N then ec K c (leadI g).1 else 0)
        - (if (c : ℕ) < N then ec K c (leadI g).2 else 0) := by
    intro c
    unfold wtG
    split_ifs
    · rfl
    · rw [sub_zero]
  rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_sub_distrib, sum_ec, sum_ec]
  unfold gdeg
  rw [Int.cast_sub]

/-- `C_δ` acts on the generators by their `δ`-degree. -/
theorem Cd_comm (odd : Bool) (g : Gen N M) :
    Cd K N M odd * gen K odd g = gen K odd g * Cd K N M odd + ((gdeg g : ℤ) : K) • gen K odd g := by
  unfold Cd
  rw [Finset.sum_mul, Finset.mul_sum, ← sum_wtG, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · exact gen_Tdiag_comm odd c g
  · rw [zero_mul, mul_zero, zero_smul, add_zero]

/-! ### The degree of the matrices of the generators -/

theorem dO_bar (i : IdxO N M) : dO (barO i) = -dO i := by
  rcases i with _ | ⟨_ | _, a⟩
  · show (0 : ℤ) = -0
    rw [neg_zero]
  · show (if (a : ℕ) < N then (-1 : ℤ) else 0) = -(if (a : ℕ) < N then 1 else 0)
    split_ifs <;> simp
  · show (if (a : ℕ) < N then (1 : ℤ) else 0) = -(if (a : ℕ) < N then -1 else 0)
    split_ifs <;> simp

theorem degM_zero (k : ℤ) : DegM k (0 : Matrix (IdxO N M) (IdxO N M) K) :=
  fun _ _ h => absurd rfl h

theorem degM_FM_single (i j : IdxO N M) :
    DegM (dO i - dO j) (FM K (Matrix.single i j (1 : K))) := by
  rw [FM_single]
  refine (degM_single rfl 1).add ((degM_single ?_ 1).smul _)
  rw [dO_bar, dO_bar]
  ring

theorem degM_mat (odd : Bool) (g : Gen N M) : DegM (gdeg g) (mat K odd g) := by
  rcases mat_eq_FM_or (K := K) odd g with h | h
  · rw [h]
    exact degM_FM_single _ _
  · rw [h]
    exact degM_zero _

/-! ### Every matrix of `osp` is a combination of the matrices of the generators -/

variable (K) in
/-- The generator, with a coefficient, whose matrix is `FM (E_{i,j})`. -/
noncomputable def dictG : IdxO N M → IdxO N M → (Gen N M →₀ K)
  | some (false, a), some (false, b) => Finsupp.single (.T a b) 1
  | some (true, a), some (true, b) => Finsupp.single (.T b a) (sigT K b a)
  | some (false, a), some (true, b) => Finsupp.single (.P a b) 1
  | some (true, a), some (false, b) => Finsupp.single (.Q a b) 1
  | some (false, a), none => Finsupp.single (.Rp a) 1
  | none, some (true, a) => Finsupp.single (.Rp a) (rhoP K a)
  | some (true, a), none => Finsupp.single (.Rm a) 1
  | none, some (false, a) => Finsupp.single (.Rm a) (-1)
  | none, none => 0

theorem lincomb_dictG_true (i j : IdxO N M) :
    Finsupp.linearCombination K (mat K true) (dictG K i j) = FM K (Matrix.single i j 1) := by
  rcases i with _ | ⟨_ | _, a⟩ <;> rcases j with _ | ⟨_ | _, b⟩
  · show Finsupp.linearCombination K (mat K true) 0 = _
    rw [map_zero, FM_nn]
  · show Finsupp.linearCombination K (mat K true) (Finsupp.single (.Rm b) (-1)) = _
    rw [Finsupp.linearCombination_single, FM_nf, neg_smul, one_smul]
  · show Finsupp.linearCombination K (mat K true) (Finsupp.single (.Rp b) (rhoP K b)) = _
    rw [Finsupp.linearCombination_single, FM_nt]
  · show Finsupp.linearCombination K (mat K true) (Finsupp.single (.Rp a) 1) = _
    rw [Finsupp.linearCombination_single, FM_fn, one_smul]
  · show Finsupp.linearCombination K (mat K true) (Finsupp.single (.T a b) 1) = _
    rw [Finsupp.linearCombination_single, FM_ff true, one_smul]
  · show Finsupp.linearCombination K (mat K true) (Finsupp.single (.P a b) 1) = _
    rw [Finsupp.linearCombination_single, FM_ft true, one_smul]
  · show Finsupp.linearCombination K (mat K true) (Finsupp.single (.Rm a) 1) = _
    rw [Finsupp.linearCombination_single, FM_tn, one_smul]
  · show Finsupp.linearCombination K (mat K true) (Finsupp.single (.Q a b) 1) = _
    rw [Finsupp.linearCombination_single, FM_tf true, one_smul]
  · show Finsupp.linearCombination K (mat K true) (Finsupp.single (.T b a) (sigT K b a)) = _
    rw [Finsupp.linearCombination_single, FM_tt true]

theorem lincomb_dictG_false (i j : IdxO N M) (hi : i ≠ none) (hj : j ≠ none) :
    Finsupp.linearCombination K (mat K false) (dictG K i j) = FM K (Matrix.single i j 1) := by
  rcases i with _ | ⟨_ | _, a⟩ <;> rcases j with _ | ⟨_ | _, b⟩
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hj
  · show Finsupp.linearCombination K (mat K false) (Finsupp.single (.T a b) 1) = _
    rw [Finsupp.linearCombination_single, FM_ff false, one_smul]
  · show Finsupp.linearCombination K (mat K false) (Finsupp.single (.P a b) 1) = _
    rw [Finsupp.linearCombination_single, FM_ft false, one_smul]
  · exact absurd rfl hj
  · show Finsupp.linearCombination K (mat K false) (Finsupp.single (.Q a b) 1) = _
    rw [Finsupp.linearCombination_single, FM_tf false, one_smul]
  · show Finsupp.linearCombination K (mat K false) (Finsupp.single (.T b a) (sigT K b a)) = _
    rw [Finsupp.linearCombination_single, FM_tt false]

/-- The coefficients of a matrix of `osp` on the generators. -/
noncomputable def cAll (X : Matrix (IdxO N M) (IdxO N M) K) : Gen N M →₀ K :=
  (2 : K)⁻¹ • ∑ i, ∑ j, X i j • dictG K i j

/-- A matrix of `osp` is the combination `cAll` of the matrices of the generators. -/
theorem decAll [CharZero K] (odd : Bool) (X : Matrix (IdxO N M) (IdxO N M) K)
    (hs : starM K X = -X)
    (hz : odd = false → ∀ i : IdxO N M, X none i = 0 ∧ X i none = 0) :
    Finsupp.linearCombination K (mat K odd) (cAll X) = X := by
  have key : ∀ i j : IdxO N M,
      X i j • Finsupp.linearCombination K (mat K odd) (dictG K i j)
        = X i j • FM K (Matrix.single i j 1) := by
    intro i j
    cases odd with
    | true => rw [lincomb_dictG_true]
    | false =>
      by_cases hi : i = none
      · subst hi
        rw [((hz rfl) j).1, zero_smul, zero_smul]
      · by_cases hj : j = none
        · subst hj
          rw [((hz rfl) i).2, zero_smul, zero_smul]
        · rw [lincomb_dictG_false i j hi hj]
  have e : ∑ i, ∑ j, X i j • FM K (Matrix.single i j (1 : K)) = FM K X := by
    conv_rhs => rw [Matrix.matrix_eq_sum_single X]
    rw [FM_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [FM_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← FM_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  unfold cAll
  rw [map_smul, map_sum]
  simp only [map_sum, map_smul, key]
  rw [e]
  unfold FM
  rw [hs, sub_neg_eq_add, ← two_smul K X, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- The super bracket of two generators, in the enveloping algebra, is the combination of
generators read off from the bracket of their matrices. -/
theorem gen_bracket_all [CharZero K] (odd : Bool) (x y : Gen N M) :
    gen K odd x * gen K odd y - sgO K x y • (gen K odd y * gen K odd x)
      = Finsupp.linearCombination K (gen K odd)
          (cAll (mat K odd x * mat K odd y - sgO K x y • (mat K odd y * mat K odd x))) := by
  refine gen_bracket odd x y _ (decAll odd _ ?_ ?_).symm
  · rw [sgO_eq]
    exact starM_sbr _ _ _ _ (mat_parity odd x) (mat_parity odd y) (starM_mat odd x)
      (starM_mat odd y)
  · rintro rfl i
    constructor
    · rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [(mat_none (K := K) _ _).1, zero_mul, Finset.sum_const_zero, smul_zero, sub_zero]
    · rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [(mat_none (K := K) _ _).2, mul_zero, Finset.sum_const_zero, smul_zero, sub_zero]

/-! ### The action of a bracket on a vector -/

/-- If every generator of degree `k` maps `u` into `Z`, so does the combination `cAll X` for a
matrix `X` of degree `k`. -/
theorem cAll_smul_mem {V : Type v} [AddCommGroup V] [Module K V] {odd : Bool}
    [Module (UO K odd N M) V] [IsScalarTower K (UO K odd N M) V]
    (X : Matrix (IdxO N M) (IdxO N M) K) (k : ℤ) (hX : DegM k X) (u : V) (Z : Submodule K V)
    (h : ∀ g : Gen N M, gdeg g = k → gen K odd g • u ∈ Z) :
    (Finsupp.linearCombination K (gen K odd) (cAll X)) • u ∈ Z := by
  have key : ∀ i j : IdxO N M, dO i - dO j = k →
      (Finsupp.linearCombination K (gen K odd) (dictG K i j)) • u ∈ Z := by
    intro i j hd
    rcases i with _ | ⟨_ | _, a⟩ <;> rcases j with _ | ⟨_ | _, b⟩
    · show (Finsupp.linearCombination K (gen K odd) 0) • u ∈ Z
      rw [map_zero, zero_smul]
      exact Submodule.zero_mem _
    · show (Finsupp.linearCombination K (gen K odd) (Finsupp.single (.Rm b) (-1))) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      refine Submodule.smul_mem _ _ (h _ ?_)
      rw [← hd]
      show dO (some (true, b) : IdxO N M) - dO (none : IdxO N M)
        = dO (none : IdxO N M) - dO (some (false, b))
      rw [dO_t, dO_f, dO_n]
      split_ifs <;> norm_num
    · show (Finsupp.linearCombination K (gen K odd) (Finsupp.single (.Rp b) (rhoP K b))) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      refine Submodule.smul_mem _ _ (h _ ?_)
      rw [← hd]
      show dO (some (false, b) : IdxO N M) - dO (none : IdxO N M)
        = dO (none : IdxO N M) - dO (some (true, b))
      rw [dO_t, dO_f, dO_n]
      split_ifs <;> norm_num
    · show (Finsupp.linearCombination K (gen K odd) (Finsupp.single (.Rp a) 1)) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      exact Submodule.smul_mem _ _ (h _ hd)
    · show (Finsupp.linearCombination K (gen K odd) (Finsupp.single (.T a b) 1)) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      exact Submodule.smul_mem _ _ (h _ hd)
    · show (Finsupp.linearCombination K (gen K odd) (Finsupp.single (.P a b) 1)) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      exact Submodule.smul_mem _ _ (h _ hd)
    · show (Finsupp.linearCombination K (gen K odd) (Finsupp.single (.Rm a) 1)) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      exact Submodule.smul_mem _ _ (h _ hd)
    · show (Finsupp.linearCombination K (gen K odd) (Finsupp.single (.Q a b) 1)) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      exact Submodule.smul_mem _ _ (h _ hd)
    · show (Finsupp.linearCombination K (gen K odd)
        (Finsupp.single (.T b a) (sigT K b a))) • u ∈ Z
      rw [Finsupp.linearCombination_single, smul_assoc]
      refine Submodule.smul_mem _ _ (h _ ?_)
      rw [← hd]
      show dO (some (false, b) : IdxO N M) - dO (some (false, a) : IdxO N M)
        = dO (some (true, a) : IdxO N M) - dO (some (true, b))
      rw [dO_t, dO_f, dO_t, dO_f]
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

/-! ### Words in the lowering generators -/

/-- The lowering generators. -/
def IsLow : Gen N M → Prop
  | .T a b => b < a
  | .Q _ _ => True
  | .Rm _ => True
  | _ => False

theorem not_low_cases (g : Gen N M) (h : ¬ IsLow g) : IsPos g ∨ ∃ a, g = .T a a := by
  cases g with
  | T a b =>
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨a, by rw [h1]⟩
    · exact absurd h1 h
  | P a b => exact Or.inl trivial
  | Q a b => exact absurd trivial h
  | Rp a => exact Or.inl trivial
  | Rm a => exact absurd trivial h

theorem IsLow.lowM {g : Gen N M} (h : IsLow g) (odd : Bool) : LowM (mat K odd g) := by
  cases g with
  | T a b => exact lowM_T odd h
  | Q a b => exact lowM_Q odd a b
  | Rm a => exact lowM_Rm odd a
  | P a b => exact h.elim
  | Rp a => exact h.elim

theorem gdeg_T (a b : Idx N M) :
    gdeg (.T a b : Gen N M) = (if (a : ℕ) < N then 1 else 0) - (if (b : ℕ) < N then 1 else 0) :=
  rfl

theorem gdeg_Q (a b : Idx N M) :
    gdeg (.Q a b : Gen N M) = (if (a : ℕ) < N then -1 else 0) - (if (b : ℕ) < N then 1 else 0) :=
  rfl

theorem gdeg_Rm (a : Idx N M) :
    gdeg (.Rm a : Gen N M) = (if (a : ℕ) < N then -1 else 0) - 0 := rfl

theorem gdeg_Tdiag (a : Idx N M) : gdeg (.T a a : Gen N M) = 0 := by
  rw [gdeg_T, sub_self]

theorem IsLow.gdeg_le {g : Gen N M} (h : IsLow g) : gdeg g ≤ 0 := by
  cases g with
  | T a b =>
    have h1 : (b : ℕ) < a := Fin.lt_def.mp h
    rw [gdeg_T]
    split_ifs <;> omega
  | Q a b =>
    rw [gdeg_Q]
    split_ifs <;> omega
  | Rm a =>
    rw [gdeg_Rm]
    split_ifs <;> omega
  | P a b => exact h.elim
  | Rp a => exact h.elim

/-- The degree of a word. -/
def wdeg (L : List (Gen N M)) : ℤ := (L.map gdeg).sum

theorem wdeg_nil : wdeg ([] : List (Gen N M)) = 0 := rfl

theorem wdeg_cons (g : Gen N M) (L : List (Gen N M)) : wdeg (g :: L) = gdeg g + wdeg L := by
  unfold wdeg
  rw [List.map_cons, List.sum_cons]

theorem wdeg_le : ∀ L : List (Gen N M), (∀ g ∈ L, IsLow g) → wdeg L ≤ 0
  | [], _ => le_rfl
  | g :: L, h => by
    rw [wdeg_cons]
    have h1 := (h g List.mem_cons_self).gdeg_le
    have h2 := wdeg_le L fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    omega

/-- The span of the words of degree `d` in the lowering generators, applied to the highest weight
vector. -/
def Zs (odd : Bool) (lam : Idx N M → K) (d : ℤ) : Submodule K (VermaO odd lam) :=
  Submodule.span K {x | ∃ L : List (Gen N M), (∀ g ∈ L, IsLow g) ∧ wdeg L = d ∧
    x = gprod K odd L • hwvO odd lam}

theorem word_mem_Zs (odd : Bool) (lam : Idx N M → K) (L : List (Gen N M))
    (hL : ∀ g ∈ L, IsLow g) : gprod K odd L • hwvO odd lam ∈ Zs odd lam (wdeg L) :=
  Submodule.subset_span ⟨L, hL, rfl, rfl⟩

theorem hwvO_mem_Zs (odd : Bool) (lam : Idx N M → K) : hwvO odd lam ∈ Zs odd lam 0 := by
  have := word_mem_Zs (K := K) odd lam [] (fun g hg => absurd hg (List.not_mem_nil))
  rwa [gprod_nil, one_smul, wdeg_nil] at this

theorem gen_low_Zs (odd : Bool) (lam : Idx N M → K) {g : Gen N M} (hg : IsLow g) {d : ℤ}
    {x : VermaO odd lam} (hx : x ∈ Zs odd lam d) :
    gen K odd g • x ∈ Zs odd lam (gdeg g + d) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, hd, rfl⟩ := hx
    refine Submodule.subset_span ⟨g :: L, ?_, ?_, ?_⟩
    · intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | h'
      · exact hg
      · exact hL g' h'
    · rw [wdeg_cons, hd]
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
theorem gen_word_Zs [CharZero K] (odd : Bool) (lam : Idx N M → K) :
    ∀ (n : ℕ) (L : List (Gen N M)), L.length = n → (∀ g ∈ L, IsLow g) → ∀ g : Gen N M,
      gen K odd g • gprod K odd L • hwvO odd lam ∈ Zs odd lam (gdeg g + wdeg L) := by
  intro n
  induction n with
  | zero =>
    intro L hlen hL g
    have hnil : L = [] := List.length_eq_zero_iff.mp hlen
    subst hnil
    by_cases hg : IsLow g
    · exact gen_low_Zs odd lam hg (word_mem_Zs odd lam [] hL)
    · rw [gprod_nil, one_smul, wdeg_nil, add_zero]
      rcases not_low_cases g hg with hpos | ⟨a, rfl⟩
      · rw [isPrimitiveO_hwvO odd lam g hpos]
        exact Submodule.zero_mem _
      · rw [hasWeightO_hwvO odd lam a, algebraMap_smul, gdeg_Tdiag]
        exact Submodule.smul_mem _ _ (hwvO_mem_Zs odd lam)
  | succ n ih =>
    intro L hlen hL g
    by_cases hg : IsLow g
    · exact gen_low_Zs odd lam hg (word_mem_Zs odd lam L hL)
    · obtain ⟨g₁, L', rfl⟩ : ∃ g₁ L', L = g₁ :: L' := by
        cases L with
        | nil => exact absurd hlen (by simp)
        | cons g₁ L' => exact ⟨g₁, L', rfl⟩
      have hlen' : L'.length = n := by
        rw [List.length_cons] at hlen
        omega
      have hL' : ∀ g' ∈ L', IsLow g' := fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
      have hg₁ : IsLow g₁ := hL g₁ List.mem_cons_self
      rw [gprod_cons, mul_smul, smul_of_bracket (gen_bracket_all (K := K) odd g g₁),
        wdeg_cons]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
      · refine cAll_smul_mem _ (gdeg g + gdeg g₁) ?_ _ _ fun h hh => ?_
        · have h1 := (degM_mat (K := K) odd g).mul (degM_mat (K := K) odd g₁)
          have h2 := (degM_mat (K := K) odd g₁).mul (degM_mat (K := K) odd g)
          rw [add_comm] at h2
          exact h1.sub (h2.smul _)
        · have := ih L' hlen' hL' h
          rwa [hh, add_assoc] at this
      · have := gen_low_Zs odd lam hg₁ (ih L' hlen' hL' g)
        rwa [add_left_comm] at this

/-- The Verma module is spanned by the words in the lowering generators applied to the highest
weight vector. -/
theorem verma_mem_iSup_Zs [CharZero K] (odd : Bool) (lam : Idx N M → K) (w : VermaO odd lam) :
    w ∈ ⨆ d : ℤ, Zs odd lam d := by
  have key : ∀ x : UO K odd N M, ∀ u ∈ ⨆ d : ℤ, Zs odd lam d,
      x • u ∈ ⨆ d : ℤ, Zs odd lam d := by
    intro x
    induction x using UO_induction with
    | h0 c =>
      intro u hu
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ _ hu
    | h1 g =>
      intro u hu
      refine Submodule.iSup_induction (p := fun d : ℤ => Zs odd lam d)
        (motive := fun u => gen K odd g • u ∈ ⨆ d : ℤ, Zs odd lam d) hu ?_ ?_ ?_
      · intro d u hu
        induction hu using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨L, hL, _, rfl⟩ := hu
          exact Submodule.mem_iSup_of_mem _ (gen_word_Zs odd lam _ L rfl hL g)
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
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (vermaIdealO odd lam) w
  have e : (Submodule.Quotient.mk x : VermaO odd lam) = x • hwvO odd lam := by
    unfold hwvO
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [e]
  exact key x _ (Submodule.mem_iSup_of_mem 0 (hwvO_mem_Zs odd lam))

/-! ### The eigenvalue of `C_δ` -/

/-- The sum of the `λ_a` over the `δ`'s. -/
def lamD (lam : Idx N M → K) : K := ∑ c : Idx N M, if (c : ℕ) < N then lam c else 0

theorem Cd_smul_hwvO (odd : Bool) (lam : Idx N M → K) :
    Cd K N M odd • hwvO odd lam = lamD lam • hwvO odd lam := by
  unfold Cd lamD
  rw [Finset.sum_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [hasWeightO_hwvO odd lam c, algebraMap_smul]
  · rw [zero_smul, zero_smul]

theorem Cd_smul_word (odd : Bool) (lam : Idx N M → K) : ∀ L : List (Gen N M),
    Cd K N M odd • gprod K odd L • hwvO odd lam
      = (lamD lam + ((wdeg L : ℤ) : K)) • gprod K odd L • hwvO odd lam
  | [] => by
    rw [gprod_nil, one_smul, Cd_smul_hwvO, wdeg_nil, Int.cast_zero, add_zero]
  | g :: L => by
    have ih := Cd_smul_word odd lam L
    have e1 : Cd K N M odd • gen K odd g • gprod K odd L • hwvO odd lam
        = gen K odd g • Cd K N M odd • gprod K odd L • hwvO odd lam
          + ((gdeg g : ℤ) : K) • gen K odd g • gprod K odd L • hwvO odd lam := by
      rw [← mul_smul, Cd_comm, add_smul, mul_smul, smul_assoc]
    rw [gprod_cons, mul_smul, e1, ih,
      smul_alg_comm (lamD lam + ((wdeg L : ℤ) : K)) (gen K odd g) (gprod K odd L • hwvO odd lam),
      ← add_smul, wdeg_cons, Int.cast_add]
    congr 1
    ring

theorem Cd_smul_Zs (odd : Bool) (lam : Idx N M → K) {d : ℤ} {u : VermaO odd lam}
    (hu : u ∈ Zs odd lam d) : Cd K N M odd • u = (lamD lam + (d : K)) • u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨L, _, hd, rfl⟩ := hu
    rw [Cd_smul_word, hd]
  | zero => rw [smul_zero, smul_zero]
  | add x y _ _ hx hy => rw [smul_add, hx, hy, smul_add]
  | smul c x _ hx => rw [smul_alg_comm c (Cd K N M odd) x, hx, smul_comm]

/-- In characteristic zero, an eigenvector of `C_δ` of eigenvalue `∑_{a a δ} λ_a + d` lies in the
span of the words of degree `d`. -/
theorem mem_Zs_of_Cd [CharZero K] (odd : Bool) (lam : Idx N M → K) (d₀ : ℤ)
    {w : VermaO odd lam} (hC : Cd K N M odd • w = (lamD lam + (d₀ : K)) • w) :
    w ∈ Zs odd lam d₀ := by
  classical
  have hw' := verma_mem_iSup_Zs odd lam w
  rw [iSup_split_single (fun d : ℤ => Zs odd lam d) d₀] at hw'
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hw'
  let f : Module.End K (VermaO odd lam) := actO (VermaO odd lam) (Cd K N M odd)
  have haE : a ∈ f.eigenspace (lamD lam + (d₀ : K)) :=
    Module.End.mem_eigenspace_iff.mpr (Cd_smul_Zs odd lam ha)
  have hbE' : b ∈ ⨆ (μ) (_ : μ ≠ lamD lam + (d₀ : K)), f.eigenspace μ := by
    refine (iSup₂_le fun d hd => ?_ : (⨆ (d : ℤ) (_ : d ≠ d₀), Zs odd lam d)
      ≤ ⨆ (μ) (_ : μ ≠ lamD lam + (d₀ : K)), f.eigenspace μ) hb
    have hne : lamD lam + (d : K) ≠ lamD lam + (d₀ : K) :=
      fun e => hd (Int.cast_injective (add_left_cancel e))
    exact le_trans (fun u hu => Module.End.mem_eigenspace_iff.mpr (Cd_smul_Zs odd lam hu))
      (le_iSup₂_of_le (lamD lam + (d : K)) hne le_rfl)
  have hbE : b ∈ f.eigenspace (lamD lam + (d₀ : K)) := by
    have e : b = w - a := by rw [← hab]; abel
    rw [e]
    exact Submodule.sub_mem _ (Module.End.mem_eigenspace_iff.mpr hC) haE
  have hb0 : b = 0 :=
    Submodule.disjoint_def.mp ((Module.End.eigenspaces_iSupIndep f) (lamD lam + (d₀ : K)))
      b hbE hbE'
  rw [← hab, hb0, add_zero]
  exact ha

/-! ### The vectors of positive degree -/

theorem Zs_pos (odd : Bool) (lam : Idx N M → K) {d : ℤ} (hd : 0 < d) {w : VermaO odd lam}
    (hw : w ∈ Zs odd lam d) : w = 0 := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨L, hL, hd', rfl⟩ := hu
    have := wdeg_le L hL
    omega
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul c x _ hx => rw [hx, smul_zero]

/-- A vector of positive `δ`-degree is zero. -/
theorem verma_deg_pos [CharZero K] (odd : Bool) (lam : Idx N M → K) (d : ℤ) (hd : 0 < d)
    {w : VermaO odd lam} (hC : Cd K N M odd • w = (lamD lam + (d : K)) • w) : w = 0 :=
  Zs_pos odd lam hd (mem_Zs_of_Cd odd lam d hC)

/-! ### The lowering generators of degree `0` and `-1` -/

theorem lincomb_cL_mem_LE {A : Type*} [AddCommGroup A] [Module K A] (f : Gen N M → A)
    (odd : Bool) (X : Matrix (IdxO N M) (IdxO N M) K) (hd : DegM 0 X) :
    Finsupp.linearCombination K f (cL odd X) ∈ Submodule.span K (f '' {h | IsLE odd h}) := by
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

theorem lincomb_cL_mem_LO {A : Type*} [AddCommGroup A] [Module K A] (f : Gen N M → A)
    (odd : Bool) (X : Matrix (IdxO N M) (IdxO N M) K) (hd : DegM (-1) X) :
    Finsupp.linearCombination K f (cL odd X) ∈ Submodule.span K (f '' {h | IsLO odd h}) := by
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

/-- A generator whose matrix is lower triangular is the combination `cL` of the normalised
lowering generators. -/
theorem gen_eq_cL [CharZero K] (odd : Bool) (g : Gen N M) (hl : LowM (mat K odd g)) :
    gen K odd g = Finsupp.linearCombination K (gen K odd) (cL odd (mat K odd g)) := by
  have h := gen_lin (K := K) odd (Finsupp.single g 1 - cL odd (mat K odd g)) (by
    rw [map_sub, Finsupp.linearCombination_single, one_smul,
      decL odd _ (starM_mat odd g) hl (by rintro rfl i; exact mat_none g i), sub_self])
  rw [map_sub, Finsupp.linearCombination_single, one_smul] at h
  exact sub_eq_zero.mp h

theorem low_deg_zero_mem [CharZero K] (odd : Bool) {g : Gen N M} (hg : IsLow g)
    (h0 : gdeg g = 0) :
    gen K odd g ∈ Submodule.span K (gen K odd '' {h | IsLE odd h}) := by
  rw [gen_eq_cL odd g (hg.lowM odd)]
  refine lincomb_cL_mem_LE _ odd _ ?_
  have := degM_mat (K := K) odd g
  rwa [h0] at this

theorem low_deg_neg_one_mem [CharZero K] (odd : Bool) {g : Gen N M} (hg : IsLow g)
    (h1 : gdeg g = -1) :
    gen K odd g ∈ Submodule.span K (gen K odd '' {h | IsLO odd h}) := by
  rw [gen_eq_cL odd g (hg.lowM odd)]
  refine lincomb_cL_mem_LO _ odd _ ?_
  have := degM_mat (K := K) odd g
  rwa [h1] at this

/-! ### The vectors of degree `0` -/

theorem word_deg_zero [CharZero K] (odd : Bool) : ∀ L : List (Gen N M),
    (∀ g ∈ L, IsLow g) → wdeg L = 0 → gprod K odd L ∈ Wd K odd {h | IsLE odd h} L.length
  | [], _, _ =>
    Submodule.subset_span ⟨[], fun g hg => absurd hg List.not_mem_nil, le_rfl, rfl⟩
  | g :: L, hL, hd => by
    have hg := hL g List.mem_cons_self
    have hL' : ∀ g' ∈ L, IsLow g' := fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
    rw [wdeg_cons] at hd
    have h1 := hg.gdeg_le
    have h2 := wdeg_le L hL'
    have hg0 : gdeg g = 0 := by omega
    have hL0 : wdeg L = 0 := by omega
    rw [gprod_cons, List.length_cons]
    exact span_mul_Wd odd _ (low_deg_zero_mem odd hg hg0) (word_deg_zero odd L hL' hL0)

theorem Wd_form [CharZero K] (odd : Bool) {k : ℕ} {x : UO K odd N M}
    (hx : x ∈ Wd K odd {h | IsLE odd h} k) :
    ∃ p : MvPolynomial (LE odd N M) K, x = Qu K odd p := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, _, rfl⟩ := hx
    have hm := word_mem_Qu (K := K) odd L.length L rfl hL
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

theorem Zs_zero_form [CharZero K] (odd : Bool) (lam : Idx N M → K) {w : VermaO odd lam}
    (hw : w ∈ Zs odd lam 0) :
    ∃ p : MvPolynomial (LE odd N M) K, w = Qu K odd p • hwvO odd lam := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨L, hL, hd, rfl⟩ := hu
    obtain ⟨p, hp⟩ := Wd_form (K := K) odd (word_deg_zero odd L hL hd)
    exact ⟨p, by rw [hp]⟩
  | zero => exact ⟨0, by rw [map_zero, zero_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, by rw [map_add, add_smul]⟩
  | smul c x _ hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨c • p, by rw [map_smul, smul_assoc]⟩

/-- **The vectors of `δ`-degree `0`.** An eigenvector of `C_δ` of eigenvalue `∑_{a a δ} λ_a` is
`Qu p · v` for a polynomial `p` in the even lowering generators of `g_0`. -/
theorem verma_deg_zero [CharZero K] (odd : Bool) (lam : Idx N M → K) {w : VermaO odd lam}
    (hC : Cd K N M odd • w = lamD lam • w) :
    ∃ p : MvPolynomial (LE odd N M) K, w = Qu K odd p • hwvO odd lam := by
  refine Zs_zero_form odd lam (mem_Zs_of_Cd odd lam 0 ?_)
  rw [hC, Int.cast_zero, add_zero]

/-! ### The vectors of degree `-1` -/

variable (K) in
/-- The span of the products of an odd lowering generator and a word in the even lowering
generators of `g_0`. -/
def M1 (odd : Bool) : Submodule K (UO K odd N M) :=
  Submodule.span K {x | ∃ (c : Gen N M) (L : List (Gen N M)), IsLO odd c ∧
    (∀ g ∈ L, IsLE odd g) ∧ x = gen K odd c * gprod K odd L}

theorem LO_mul_word (odd : Bool) {z : UO K odd N M}
    (hz : z ∈ Submodule.span K (gen K odd '' {h | IsLO odd h})) (L : List (Gen N M))
    (hL : ∀ g ∈ L, IsLE odd g) : z * gprod K odd L ∈ M1 K odd := by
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

theorem LO_mul_Wd (odd : Bool) {z : UO K odd N M}
    (hz : z ∈ Submodule.span K (gen K odd '' {h | IsLO odd h})) {k : ℕ} {x : UO K odd N M}
    (hx : x ∈ Wd K odd {h | IsLE odd h} k) : z * x ∈ M1 K odd := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, _, rfl⟩ := hx
    exact LO_mul_word odd hz L hL
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hx

theorem LE_mul_M1 [CharZero K] (odd : Bool) {y : UO K odd N M}
    (hy : y ∈ Submodule.span K (gen K odd '' {h | IsLE odd h})) {x : UO K odd N M}
    (hx : x ∈ M1 K odd) : y * x ∈ M1 K odd := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, hg, rfl⟩ := hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, L, hc, hL, rfl⟩ := hx
      have e : gen K odd g * (gen K odd c * gprod K odd L)
          = gen K odd c * gprod K odd (g :: L)
            + (gen K odd g * gen K odd c - gen K odd c * gen K odd g) * gprod K odd L := by
        rw [gprod_cons, sub_mul, mul_assoc, mul_assoc]
        abel
      rw [e]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨c, g :: L, hc, ?_, rfl⟩)
        (LO_mul_word odd (comm_LE_LO odd hg hc) L hL)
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

theorem word_deg_neg_one [CharZero K] (odd : Bool) : ∀ L : List (Gen N M),
    (∀ g ∈ L, IsLow g) → wdeg L = -1 → gprod K odd L ∈ M1 K odd
  | [], _, hd => by
    rw [wdeg_nil] at hd
    omega
  | g :: L, hL, hd => by
    have hg := hL g List.mem_cons_self
    have hL' : ∀ g' ∈ L, IsLow g' := fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
    rw [wdeg_cons] at hd
    have h1 := hg.gdeg_le
    have h2 := wdeg_le L hL'
    rw [gprod_cons]
    by_cases hg0 : gdeg g = 0
    · exact LE_mul_M1 odd (low_deg_zero_mem odd hg hg0)
        (word_deg_neg_one odd L hL' (by omega))
    · have hg1 : gdeg g = -1 := by omega
      exact LO_mul_Wd odd (low_deg_neg_one_mem odd hg hg1)
        (word_deg_zero odd L hL' (by omega))

theorem M1_form [CharZero K] (odd : Bool) {x : UO K odd N M} (hx : x ∈ M1 K odd) :
    ∃ p : LO odd N M → MvPolynomial (LE odd N M) K,
      x = ∑ c, gen K odd c.1 * Qu K odd (p c) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, L, hc, hL, rfl⟩ := hx
    have hm := word_mem_Qu (K := K) odd L.length L rfl hL
    obtain ⟨q, _, hq⟩ := Submodule.mem_map.mp hm
    refine ⟨fun c' => if c' = ⟨c, hc⟩ then q else 0, ?_⟩
    rw [Finset.sum_eq_single (⟨c, hc⟩ : LO odd N M)]
    · show gen K odd c * gprod K odd L
        = gen K odd c * Qu K odd (if (⟨c, hc⟩ : LO odd N M) = ⟨c, hc⟩ then q else 0)
      rw [ite_pos' rfl, hq]
    · intro c' _ hne
      show gen K odd c'.1 * Qu K odd (if c' = ⟨c, hc⟩ then q else 0) = 0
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

theorem Zs_neg_one_form [CharZero K] (odd : Bool) (lam : Idx N M → K) {w : VermaO odd lam}
    (hw : w ∈ Zs odd lam (-1)) :
    ∃ p : LO odd N M → MvPolynomial (LE odd N M) K,
      w = ∑ c, (gen K odd c.1 * Qu K odd (p c)) • hwvO odd lam := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨L, hL, hd, rfl⟩ := hu
    obtain ⟨p, hp⟩ := M1_form (K := K) odd (word_deg_neg_one odd L hL hd)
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

/-- **The vectors of `δ`-degree `-1`.** An eigenvector of `C_δ` of eigenvalue
`∑_{a a δ} λ_a - 1` is `∑_c f_c · Qu (p c) · v`, the sum over the odd lowering generators `f_c`,
with polynomials `p c` in the even lowering generators of `g_0`. -/
theorem verma_deg_neg_one [CharZero K] (odd : Bool) (lam : Idx N M → K) {w : VermaO odd lam}
    (hC : Cd K N M odd • w = (lamD lam - 1) • w) :
    ∃ p : LO odd N M → MvPolynomial (LE odd N M) K,
      w = ∑ c, (gen K odd c.1 * Qu K odd (p c)) • hwvO odd lam := by
  refine Zs_neg_one_form odd lam (mem_Zs_of_Cd odd lam (-1) ?_)
  rw [hC, Int.cast_neg, Int.cast_one, sub_eq_add_neg]

end OddSingularVector
