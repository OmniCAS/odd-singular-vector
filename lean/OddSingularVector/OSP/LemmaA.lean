/-
The reduction to `g_0` (Lemma A): for a `β`-atypical weight, a vector of `δ`-degree `-1` and of
weight `λ - β` that is annihilated by the positive part of `g_0` is annihilated by all the positive
root vectors.

The Casimir operator `Cas (Sall odd)` acts on `U(osp) · vac` by the scalar `Hval (hatv λ)`
(`Cas_repO`), and on a vector `W` of weight `μ` annihilated by the positive part of `g_0` by
`Hval (hatv μ)` plus twice the sum of the `f_c e_c W` over the odd root vectors (`Cas_apply`).
When the two scalars agree, `∑_c f_c (e_c W) = 0`; the vectors `e_c W` have `δ`-degree `0`, so by
the linear independence of `OSP/PBW.lean` each `e_c W` vanishes.
-/
import OddSingularVector.OSP.CasScalar
import OddSingularVector.OSP.SingFam

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The family in the Verma module -/

theorem gen_Zs [CharZero K] (odd : Bool) (lam : Idx N M → K) (g : Gen N M) {d : ℤ}
    {x : VermaO odd lam} (hx : x ∈ Zs odd lam d) :
    gen K odd g • x ∈ Zs odd lam (gdeg g + d) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, hd, rfl⟩ := hx
    have := gen_word_Zs odd lam _ L rfl hL g
    rwa [hd] at this
  | zero =>
    rw [smul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [smul_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_alg_comm]
    exact Submodule.smul_mem _ _ hx

theorem IsLE.isLow {odd : Bool} {g : Gen N M} (h : IsLE odd g) : IsLow g := by
  cases g with
  | T a b => exact h.1
  | Q a b => exact trivial
  | Rm a => exact trivial
  | P a b => exact h.elim
  | Rp a => exact h.elim

theorem IsLO.isLow {odd : Bool} {g : Gen N M} (h : IsLO odd g) : IsLow g := by
  cases g with
  | T a b => exact Fin.lt_def.mpr (lt_of_lt_of_le h.1 h.2)
  | Q a b => exact trivial
  | Rm a => exact trivial
  | P a b => exact h.elim
  | Rp a => exact h.elim

theorem Qu_smul_mem_Zs (odd : Bool) (lam : Idx N M → K) (p : MvPolynomial (LE odd N M) K) :
    Qu K odd p • hwvO odd lam ∈ Zs odd lam 0 := by
  classical
  have e : Qu K odd p = ∑ e ∈ p.support, p.coeff e • Qu K odd (MvPolynomial.monomial e 1) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mono_smul, map_smul]
  rw [e, Finset.sum_smul]
  refine Submodule.sum_mem _ fun e _ => ?_
  rw [smul_assoc, Qu_monomial]
  refine Submodule.smul_mem _ _ ?_
  have hw : wdeg (cword odd e) = 0 := by
    have : ∀ L : List (Gen N M), (∀ g ∈ L, IsLE odd g) → wdeg L = 0 := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons g L ih =>
        intro hL
        rw [wdeg_cons, ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')),
          ((isLE_iff odd g).mp (hL g List.mem_cons_self)).2, add_zero]
    exact this _ (cword_mem odd e)
  have := word_mem_Zs (K := K) odd lam (cword odd e) (fun g hg => (cword_mem odd e g hg).isLow)
  rwa [hw] at this

/-- The vector of a family lies in the `δ`-degree `-1`. -/
theorem family_mem_Zs (odd : Bool) (lam : Idx N M → K)
    (P : LO odd N M → MvPolynomial (LE odd N M) K) :
    (∑ c, (gen K odd c.1 * Qu K odd (P c)) • hwvO odd lam) ∈ Zs odd lam (-1) := by
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [mul_smul]
  have := gen_low_Zs odd lam c.2.isLow (Qu_smul_mem_Zs odd lam (P c))
  rwa [((isLO_iff odd c.1).mp c.2).2, add_zero] at this

/-! ### The operators `ThF` as actions of elements of the enveloping algebra -/

variable (K) in
/-- An element of the enveloping algebra that acts as `ThF j i`. -/
noncomputable def UF (odd : Bool) (j i : IdxO N M) : UO K odd N M :=
  Finsupp.linearCombination K (gen K odd) (cAll (FM K (Matrix.single j i (1 : K))))

theorem FM_single_none {j i : IdxO N M} (hj : j ≠ none) (hi : i ≠ none) (k : IdxO N M) :
    FM K (Matrix.single j i (1 : K)) none k = 0 ∧ FM K (Matrix.single j i (1 : K)) k none = 0 := by
  have hbj : barO j ≠ none := fun e => hj (by rw [← barO_barO j, e]; rfl)
  have hbi : barO i ≠ none := fun e => hi (by rw [← barO_barO i, e]; rfl)
  rw [FM_single]
  constructor
  · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply,
      ite_neg' (fun h => hj h.1), ite_neg' (fun h => hbi h.1), smul_zero, add_zero]
  · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply,
      ite_neg' (fun h => hi h.2), ite_neg' (fun h => hbj h.2), smul_zero, add_zero]

theorem repO_UF [CharZero K] (odd : Bool) (lam : Idx N M → K) (j i : IdxO N M)
    (hz : odd = false → j ≠ none ∧ i ≠ none) :
    repO odd lam (UF K odd j i) = ThF lam j i := by
  unfold UF ThF
  have e1 : repO odd lam (Finsupp.linearCombination K (gen K odd)
        (cAll (FM K (Matrix.single j i (1 : K)))))
      = Finsupp.linearCombination K (fun g => Theta lam (mat K odd g))
        (cAll (FM K (Matrix.single j i (1 : K)))) := by
    have := Finsupp.apply_linearCombination K (repO odd lam).toLinearMap (gen K odd)
      (cAll (FM K (Matrix.single j i (1 : K))))
    rw [AlgHom.toLinearMap_apply] at this
    have hf : (⇑(repO odd lam).toLinearMap ∘ gen K odd)
        = fun g : Gen N M => Theta lam (mat K odd g) := funext fun g => repO_gen odd lam g
    rw [this, hf]
  have e2 : Finsupp.linearCombination K (fun g => Theta lam (mat K odd g))
        (cAll (FM K (Matrix.single j i (1 : K))))
      = Theta lam (Finsupp.linearCombination K (mat K odd)
        (cAll (FM K (Matrix.single j i (1 : K))))) :=
    (Finsupp.apply_linearCombination K (Theta lam) (mat K odd) _).symm
  rw [e1, e2, decAll odd _ (starM_FM _) (fun ho k => FM_single_none (hz ho).1 (hz ho).2 k)]

theorem Wof_eq_repO (odd : Bool) (lam : Idx N M → K)
    (P : LO odd N M → MvPolynomial (LE odd N M) K) :
    Wof odd lam P = repO odd lam (∑ c, gen K odd c.1 * Qu K odd (P c)) vac := by
  unfold Wof
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, repO_gen, Module.End.mul_apply]

/-- `ThF j i` on the vector of a family is the image of `UF j i • x`. -/
theorem ThF_Wof [CharZero K] (odd : Bool) (lam : Idx N M → K)
    (P : LO odd N M → MvPolynomial (LE odd N M) K) (j i : IdxO N M)
    (hz : odd = false → j ≠ none ∧ i ≠ none) :
    toModelO odd lam (ThF lam j i (Wof odd lam P))
      = vermaOToModel odd lam
          (UF K odd j i • ∑ c, (gen K odd c.1 * Qu K odd (P c)) • hwvO odd lam) := by
  rw [map_smul, vermaOToModel_family, smul_toModelO, repO_UF odd lam j i hz]

theorem UF_smul_mem_Zs [CharZero K] (odd : Bool) (lam : Idx N M → K) (j i : IdxO N M) {d : ℤ}
    {x : VermaO odd lam} (hx : x ∈ Zs odd lam d) :
    UF K odd j i • x ∈ Zs odd lam (dO j - dO i + d) := by
  unfold UF
  refine cAll_smul_mem _ (dO j - dO i) (degM_FM_single (K := K) j i) x _ fun g hg => ?_
  have := gen_Zs odd lam g hx
  rwa [hg] at this

/-- A position of `δ`-degree `2` annihilates the vector of a family. -/
theorem ThF_deg_two [CharZero K] (odd : Bool) (lam : Idx N M → K)
    (P : LO odd N M → MvPolynomial (LE odd N M) K) (j i : IdxO N M)
    (hz : odd = false → j ≠ none ∧ i ≠ none) (hd : dO j - dO i = 2) :
    ThF lam j i (Wof odd lam P) = 0 := by
  have h1 := UF_smul_mem_Zs odd lam j i (family_mem_Zs odd lam P)
  rw [hd] at h1
  have h2 := Zs_pos odd lam (by norm_num : (0 : ℤ) < 2 + -1) h1
  have h3 := ThF_Wof odd lam P j i hz
  rw [h2, map_zero] at h3
  exact (toModelO odd lam).injective (h3.trans (map_zero _).symm)

/-- A position of `δ`-degree `1` maps the vector of a family to a vector `Qu r · vac`. -/
theorem ThF_deg_one [CharZero K] (odd : Bool) (lam : Idx N M → K)
    (P : LO odd N M → MvPolynomial (LE odd N M) K) (j i : IdxO N M)
    (hz : odd = false → j ≠ none ∧ i ≠ none) (hd : dO j - dO i = 1) :
    ∃ r : MvPolynomial (LE odd N M) K,
      ThF lam j i (Wof odd lam P) = repO odd lam (Qu K odd r) vac := by
  have h1 := UF_smul_mem_Zs odd lam j i (family_mem_Zs odd lam P)
  rw [hd] at h1
  obtain ⟨r, hr⟩ := Zs_zero_form odd lam (by simpa using h1)
  refine ⟨r, ?_⟩
  have h3 := ThF_Wof odd lam P j i hz
  rw [hr, map_smul, vermaOToModel_hwvO, smul_toModelO] at h3
  exact (toModelO odd lam).injective h3

/-! ### The positive part of `g_0` -/

/-- An upper position of `δ`-degree `0` annihilates the vector of a family that is annihilated by
the transposes of the even lowering generators of `g_0`. -/
theorem ThF_deg_zero [CharZero K] (odd : Bool) (lam : Idx N M → K) {W : Fock K (DV N M) 0}
    (hs : ∀ h : LE odd N M, Theta lam (mat K odd h.1)ᵀ W = 0) {j i : IdxO N M}
    (hlt : (posV j : Idx (DV N M) 0) < posV i) (hd : dO j = dO i)
    (hz : odd = false → j ≠ none ∧ i ≠ none) : ThF lam j i W = 0 := by
  set X := FM K (Matrix.single j i (1 : K)) with hX
  have hpar : pvV j i = false := by
    rw [pvV_eq]
    have : pO j = pO i := by
      rcases j with _ | ⟨_ | _, a⟩ <;> rcases i with _ | ⟨_ | _, b⟩ <;>
        simp only [dO_n, dO_f, dO_t] at hd <;>
        first
          | rfl
          | (show decide ((a : ℕ) < N) = false
             by_contra h
             simp only [Bool.not_eq_false, decide_eq_true_eq] at h
             rw [ite_pos' h] at hd
             norm_num at hd)
          | (show false = decide ((b : ℕ) < N)
             by_contra h
             have h' : (b : ℕ) < N := by
               by_contra hb
               exact h (decide_eq_false hb).symm
             rw [ite_pos' h'] at hd
             norm_num at hd)
          | (show decide ((a : ℕ) < N) = decide ((b : ℕ) < N)
             by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;>
               simp [ha, hb] at hd ⊢)
    rw [this]
    simp
  have heven : ∀ a b, X a b ≠ 0 → pvV a b = false := by
    intro a b h
    rw [← hpar]
    exact FM_single_parity j i a b h
  have hZs : starM K Xᵀ = -Xᵀ := by
    rw [starM_transpose_even heven, hX, starM_FM, Matrix.transpose_neg]
  have hZl : LowM Xᵀ := by
    intro a b h
    rw [Matrix.transpose_apply] at h
    exact FM_single_up hlt b a h
  have hZd : DegM 0 Xᵀ := by
    intro a b h
    rw [Matrix.transpose_apply] at h
    have := degM_FM_single (K := K) j i b a h
    omega
  have hZz : odd = false → ∀ k : IdxO N M, Xᵀ none k = 0 ∧ Xᵀ k none = 0 := by
    intro ho k
    have := FM_single_none (K := K) (hz ho).1 (hz ho).2 k
    exact ⟨this.2, this.1⟩
  have e := expand_LE odd Xᵀ hZs hZl hZd hZz
  have e0 : X = (∑ h : LE odd N M, Xᵀ (leadI h.1).1 (leadI h.1).2 • mat K odd h.1)ᵀ := by
    rw [← e, Matrix.transpose_transpose]
  have e' : X = ∑ h : LE odd N M, Xᵀ (leadI h.1).1 (leadI h.1).2 • (mat K odd h.1)ᵀ := by
    conv_lhs => rw [e0]
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun h _ => Matrix.transpose_smul _ _
  have hgoal : Theta lam X W = 0 := by
    conv_lhs => rw [e']
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [map_smul, LinearMap.smul_apply, hs h, smul_zero]
  exact hgoal

/-! ### Positions -/

theorem dO_anti {j i : IdxO N M} (h : (posV j : Idx (DV N M) 0) < posV i) :
    dO i ≤ dO j ∧ dO j - dO i ≤ 2 := by
  rw [Fin.lt_def] at h
  rcases j with _ | ⟨_ | _, a⟩ <;> rcases i with _ | ⟨_ | _, b⟩
  all_goals
    try have ha := a.isLt
    try have hb := b.isLt
    try simp only [posV_none, posV_false, posV_true] at h
    simp only [dO_n, dO_f, dO_t]
    first
      | (split_ifs <;> omega)
      | omega

theorem dO_range (i : IdxO N M) : dO i = -1 ∨ dO i = 0 ∨ dO i = 1 := by
  rcases i with _ | ⟨_ | _, a⟩
  · exact Or.inr (Or.inl rfl)
  · rw [dO_f]
    split_ifs
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · rw [dO_t]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

theorem pO_iff_dO (i : IdxO N M) : pO i = true ↔ dO i ≠ 0 := by
  rcases i with _ | ⟨_ | _, a⟩
  · constructor
    · intro h
      exact Bool.noConfusion h
    · intro h
      exact absurd rfl h
  · show decide ((a : ℕ) < N) = true ↔ _
    rw [dO_f]
    by_cases h : (a : ℕ) < N <;> simp [h]
  · show decide ((a : ℕ) < N) = true ↔ _
    rw [dO_t]
    by_cases h : (a : ℕ) < N <;> simp [h]

theorem pO_ne_of_dO {i j : IdxO N M} (h : dO i - dO j = -1 ∨ dO i - dO j = 1) :
    pO i ≠ pO j := by
  intro e
  have hi := pO_iff_dO i
  have hj := pO_iff_dO j
  rw [e] at hi
  have hri := dO_range i
  have hrj := dO_range j
  by_cases h0 : dO j = 0
  · have : dO i = 0 := by
      by_contra hne
      exact (hj.mp (hi.mpr hne)) h0
    omega
  · have : dO i ≠ 0 := hi.mp (hj.mpr h0)
    omega

theorem posV_lt_of_dO {i j : IdxO N M} (h : dO i - dO j = -1) :
    (posV j : Idx (DV N M) 0) < posV i := by
  have hl : LowM (Matrix.single i j (1 : ℚ)) := lowM_of_degM_neg_one (degM_single h 1)
  refine hl i j ?_
  rw [Matrix.single_apply, ite_pos' ⟨rfl, rfl⟩]
  exact one_ne_zero

theorem ssO_of_ne {i j : IdxO N M} (h : pO i ≠ pO j) : ssO K i j = -1 := by
  unfold ssO
  cases hi : pO i <;> cases hj : pO j <;> simp_all

theorem sgp_of_ne {i j : IdxO N M} (h : pO i ≠ pO j) : sgp K i = -sgp K j := by
  unfold sgp
  cases hi : pO i <;> cases hj : pO j <;> simp_all

theorem FM_single_barbar (j i : IdxO N M) :
    FM K (Matrix.single (barO i) (barO j) (1 : K))
      = (-thO K j i) • FM K (Matrix.single j i 1) := by
  rw [FM_single, FM_single, barO_barO, barO_barO, thO_bar_eq, smul_add, smul_smul]
  have : -thO K j i * -thO K j i = 1 := by rw [neg_mul_neg, thO_mul_self]
  rw [this, one_smul, add_comm]

theorem ThF_barbar (lam : Idx N M → K) (j i : IdxO N M) :
    ThF lam (barO i) (barO j) = (-thO K j i) • ThF lam j i := by
  unfold ThF
  rw [FM_single_barbar, map_smul]

theorem FM_single_apply (i j a b : IdxO N M) :
    FM K (Matrix.single i j (1 : K)) a b
      = (if i = a ∧ j = b then 1 else 0)
        + (-thO K (barO j) (barO i)) * (if barO j = a ∧ barO i = b then 1 else 0) := by
  rw [FM_single, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply,
    smul_eq_mul]

theorem mem_Sall_iff (odd : Bool) (k : IdxO N M) : k ∈ Sall odd ↔ (odd = false → k ≠ none) := by
  unfold Sall
  cases odd <;> simp

theorem barO_mem_Sall {odd : Bool} {k : IdxO N M} (h : k ∈ Sall odd) : barO k ∈ Sall odd := by
  rw [mem_Sall_iff] at h ⊢
  intro ho e
  apply h ho
  rw [← barO_barO k, e]
  rfl

/-! ### Lemma A -/

set_option maxHeartbeats 1000000 in
/-- **Lemma A, for the positions.** If the Casimir scalars of `λ` and `μ` agree, the odd raising
positions annihilate the vector of a family of weight `μ` that is annihilated by the positive part
of `g_0`. -/
theorem lemmaA_pos [CharZero K] (odd : Bool) (lam mu : Idx N M → K)
    (P : LO odd N M → MvPolynomial (LE odd N M) K) (hs : IsSingFam odd lam mu P)
    (hH : Hval (Sall odd) (hatv lam) = Hval (Sall odd) (hatv mu))
    (j i : IdxO N M) (hj : j ∈ Sall odd) (hi : i ∈ Sall odd) (hd : dO j - dO i = 1) :
    ThF lam j i (Wof odd lam P) = 0 := by
  classical
  set W := Wof odd lam P with hW
  have hnz : ∀ a b : IdxO N M, a ∈ Sall odd → b ∈ Sall odd → odd = false → a ≠ none ∧ b ≠ none :=
    fun a b ha hb ho => ⟨(mem_Sall_iff odd a).mp ha ho, (mem_Sall_iff odd b).mp hb ho⟩
  -- the two computations of the Casimir operator
  have h1 : Cas lam (Sall odd) W = Hval (Sall odd) (hatv lam) • W := by
    rw [hW, Wof_eq_repO]
    exact Cas_repO odd lam _
  have h2 := Cas_apply lam (Sall odd) W (hatv mu) (ThF_diag_of_weight odd lam mu W hs.wt)
  have h3 : ∑ a ∈ Sall odd, ∑ b ∈ Sall odd, (if (posV b : Idx (DV N M) 0) < posV a then
      sgp K b • ThF lam a b (ThF lam b a W) else 0) = 0 := by
    rw [h1, hH] at h2
    have h4 := add_left_cancel (h2.symm.trans (add_zero _).symm)
    exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
  -- the vectors `ThF b a W` for upper positions
  have hzero : ∀ a b : IdxO N M, a ∈ Sall odd → b ∈ Sall odd →
      (posV b : Idx (DV N M) 0) < posV a → dO b - dO a ≠ 1 → ThF lam b a W = 0 := by
    intro a b ha hb hlt hne
    have h5 := dO_anti hlt
    rcases (by omega : dO b = dO a ∨ dO b - dO a = 2) with h6 | h6
    · exact ThF_deg_zero odd lam hs.sing hlt h6 (hnz b a hb ha)
    · exact ThF_deg_two odd lam P b a (hnz b a hb ha) h6
  have hex : ∀ a b : IdxO N M, ∃ r : MvPolynomial (LE odd N M) K, a ∈ Sall odd → b ∈ Sall odd →
      (posV b : Idx (DV N M) 0) < posV a → ThF lam b a W = repO odd lam (Qu K odd r) vac := by
    intro a b
    by_cases hc : a ∈ Sall odd ∧ b ∈ Sall odd ∧ (posV b : Idx (DV N M) 0) < posV a
    · by_cases h1' : dO b - dO a = 1
      · obtain ⟨r, hr⟩ := ThF_deg_one odd lam P b a (hnz b a hc.2.1 hc.1) h1'
        exact ⟨r, fun _ _ _ => hr⟩
      · refine ⟨0, fun ha hb hlt => ?_⟩
        rw [hzero a b ha hb hlt h1', map_zero, map_zero, LinearMap.zero_apply]
    · exact ⟨0, fun ha hb hlt => absurd ⟨ha, hb, hlt⟩ hc⟩
  choose rr hrr using hex
  -- the coefficients of the odd lowering positions on the odd lowering generators
  set A : LO odd N M → IdxO N M → IdxO N M → K := fun c a b =>
    if dO a - dO b = -1 then FM K (Matrix.single a b (1 : K)) (leadI c.1).1 (leadI c.1).2 else 0
    with hA
  have hA' : ∀ c a b, A c a b = if dO a - dO b = -1 then
      FM K (Matrix.single a b (1 : K)) (leadI c.1).1 (leadI c.1).2 else 0 := fun _ _ _ => rfl
  have hexp : ∀ a b : IdxO N M, a ∈ Sall odd → b ∈ Sall odd →
      (posV b : Idx (DV N M) 0) < posV a →
      ThF lam a b (ThF lam b a W)
        = ∑ c : LO odd N M, A c a b • Theta lam (mat K odd c.1) (ThF lam b a W) := by
    intro a b ha hb hlt
    by_cases hdeg : dO a - dO b = -1
    · have hD : DegM (-1) (FM K (Matrix.single a b (1 : K))) := by
        have := degM_FM_single (K := K) a b
        rwa [hdeg] at this
      have e := expand_LO odd (FM K (Matrix.single a b (1 : K))) (starM_FM _)
        (lowM_of_degM_neg_one hD) hD
        (fun ho k => FM_single_none (hnz a b ha hb ho).1 (hnz a b ha hb ho).2 k)
      have e' : ThF lam a b = ∑ c : LO odd N M,
          FM K (Matrix.single a b (1 : K)) (leadI c.1).1 (leadI c.1).2
            • Theta lam (mat K odd c.1) := by
        unfold ThF
        conv_lhs => rw [e]
        rw [map_sum]
        exact Finset.sum_congr rfl fun c _ => map_smul _ _ _
      rw [e', LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [LinearMap.smul_apply, hA' c a b, ite_pos' hdeg]
    · have hne : dO b - dO a ≠ 1 := fun h => hdeg (by omega)
      rw [hzero a b ha hb hlt hne, map_zero]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [map_zero, smul_zero]
  -- the family of polynomials of the sum
  set R : LO odd N M → MvPolynomial (LE odd N M) K := fun c =>
    ∑ a ∈ Sall odd, ∑ b ∈ Sall odd, (if (posV b : Idx (DV N M) 0) < posV a then
      (sgp K b * A c a b) • rr a b else 0) with hR
  have hRv : ∀ c : LO odd N M, repO odd lam (Qu K odd (R c)) vac
      = ∑ a ∈ Sall odd, ∑ b ∈ Sall odd, (if (posV b : Idx (DV N M) 0) < posV a then
          (sgp K b * A c a b) • ThF lam b a W else 0) := by
    intro c
    show repO odd lam (Qu K odd (∑ a ∈ Sall odd, ∑ b ∈ Sall odd,
      (if (posV b : Idx (DV N M) 0) < posV a then (sgp K b * A c a b) • rr a b else 0))) vac = _
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b hb => ?_
    split_ifs with hlt
    · rw [map_smul, map_smul, LinearMap.smul_apply, hrr a b ha hb hlt]
    · rw [map_zero, map_zero, LinearMap.zero_apply]
  have key : ∑ c : LO odd N M, Theta lam (mat K odd c.1) (repO odd lam (Qu K odd (R c)) vac)
      = 0 := by
    rw [← h3]
    have e1 : ∀ c : LO odd N M, Theta lam (mat K odd c.1) (repO odd lam (Qu K odd (R c)) vac)
        = ∑ a ∈ Sall odd, ∑ b ∈ Sall odd, (if (posV b : Idx (DV N M) 0) < posV a then
            (sgp K b * A c a b) • Theta lam (mat K odd c.1) (ThF lam b a W) else 0) := by
      intro c
      rw [hRv c, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · rw [map_smul]
      · rw [map_zero]
    rw [Finset.sum_congr rfl fun c _ => e1 c, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    split_ifs with hlt
    · rw [hexp a b ha hb hlt, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_smul]
    · exact Finset.sum_const_zero
  have hR0 := QuO_vac_injective odd lam (dgF odd R) R (le_dgF odd R) key
  -- the two terms of the sum for a generator
  have star : ∀ (c : LO odd N M) (i₀ j₀ : IdxO N M), leadI c.1 = (i₀, j₀) → i₀ ∈ Sall odd →
      j₀ ∈ Sall odd → dO i₀ - dO j₀ = -1 → ThF lam j₀ i₀ W = 0 := by
    intro c i₀ j₀ hlead hi₀ hj₀ hdeg
    have hpar : pO i₀ ≠ pO j₀ := pO_ne_of_dO (Or.inl hdeg)
    have hn1 : barO j₀ ≠ i₀ := fun e => hpar (by rw [← e, pO_barO])
    have hn2 : barO i₀ ≠ j₀ := fun e => hpar (by rw [← e, pO_barO])
    have hsum := hRv c
    rw [hR0 c, map_zero, map_zero, LinearMap.zero_apply] at hsum
    have hval : ∀ a b : IdxO N M, a ∈ Sall odd → b ∈ Sall odd →
        (a, b) ≠ (i₀, j₀) → (a, b) ≠ (barO j₀, barO i₀) → A c a b = 0 := by
      intro a b _ _ h1' h2'
      rw [hA' c a b]
      split_ifs
      · rw [hlead, FM_single_apply]
        have e1 : ¬ (a = i₀ ∧ b = j₀) := fun e => h1' (by rw [e.1, e.2])
        have e2 : ¬ (barO b = i₀ ∧ barO a = j₀) := fun e => h2' (by
          rw [← e.1, ← e.2, barO_barO, barO_barO])
        rw [ite_neg' e1, ite_neg' e2, mul_zero, add_zero]
      · rfl
    have e1 : A c i₀ j₀ = 1 := by
      rw [hA' c i₀ j₀, ite_pos' hdeg, hlead, FM_single_apply, ite_pos' ⟨rfl, rfl⟩,
        ite_neg' (fun e => hn1 e.1), mul_zero, add_zero]
    have hdeg' : dO (barO j₀) - dO (barO i₀) = -1 := by
      rw [dO_bar, dO_bar]
      omega
    have e2 : A c (barO j₀) (barO i₀) = -thO K i₀ j₀ := by
      rw [hA' c (barO j₀) (barO i₀), ite_pos' hdeg', hlead, FM_single_apply,
        ite_neg' (fun e => hn1 e.1), barO_barO, barO_barO, ite_pos' ⟨rfl, rfl⟩, mul_one, zero_add]
    have hlt1 : (posV j₀ : Idx (DV N M) 0) < posV i₀ := posV_lt_of_dO hdeg
    have hlt2 : (posV (barO i₀) : Idx (DV N M) 0) < posV (barO j₀) :=
      posV_lt_of_dO hdeg'
    -- collapse the double sum
    have hcol : ∑ a ∈ Sall odd, ∑ b ∈ Sall odd,
        (if (posV b : Idx (DV N M) 0) < posV a then (sgp K b * A c a b) • ThF lam b a W else 0)
        = (sgp K j₀ * A c i₀ j₀) • ThF lam j₀ i₀ W
          + (sgp K (barO i₀) * A c (barO j₀) (barO i₀)) • ThF lam (barO i₀) (barO j₀) W := by
      rw [← Finset.sum_product']
      have hne : ((i₀, j₀) : IdxO N M × IdxO N M) ≠ (barO j₀, barO i₀) :=
        fun e => hn1 (congrArg Prod.fst e).symm
      rw [Finset.sum_eq_add (i₀, j₀) (barO j₀, barO i₀) hne]
      · rw [ite_pos' hlt1, ite_pos' hlt2]
      · rintro ⟨a, b⟩ hab ⟨h1', h2'⟩
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        show (if (posV b : Idx (DV N M) 0) < posV a then
          (sgp K b * A c a b) • ThF lam b a W else 0) = 0
        rw [hval a b ha hb h1' h2', mul_zero, zero_smul]
        split_ifs <;> rfl
      · intro h
        exact absurd (Finset.mem_product.mpr ⟨hi₀, hj₀⟩) h
      · intro h
        exact absurd (Finset.mem_product.mpr ⟨barO_mem_Sall hj₀, barO_mem_Sall hi₀⟩) h
    rw [hcol, e1, e2, ThF_barbar, sgp_barO, mul_one, LinearMap.smul_apply, smul_smul,
      ← add_smul] at hsum
    have hcoef : sgp K j₀ + sgp K i₀ * -thO K i₀ j₀ * -thO K j₀ i₀ = 2 * sgp K j₀ := by
      have h1' : thO K i₀ j₀ * thO K j₀ i₀ = -1 := by
        rw [thO_mul_swap, ssO_of_ne hpar]
      have h2' : sgp K i₀ = -sgp K j₀ := sgp_of_ne hpar
      rw [h2']
      linear_combination (-sgp K j₀) * h1'
    rw [hcoef] at hsum
    have hsg : (2 : K) * sgp K j₀ ≠ 0 := by
      refine mul_ne_zero two_ne_zero ?_
      intro h0
      have := sgp_mul_self (K := K) j₀
      rw [h0, mul_zero] at this
      exact zero_ne_one this
    exact (smul_eq_zero.mp hsum.symm).resolve_left hsg
  -- every odd lowering position is the leading position of an odd lowering generator or its mirror
  have hdeg : dO i - dO j = -1 := by omega
  have hD : DegM (-1) (FM K (Matrix.single i j (1 : K))) := by
    have := degM_FM_single (K := K) i j
    rwa [hdeg] at this
  have e := expand_LO odd (FM K (Matrix.single i j (1 : K))) (starM_FM _)
    (lowM_of_degM_neg_one hD) hD
    (fun ho k => FM_single_none (hnz i j hi hj ho).1 (hnz i j hi hj ho).2 k)
  have hpar : pO i ≠ pO j := pO_ne_of_dO (Or.inl hdeg)
  have hn1 : barO j ≠ i := fun e => hpar (by rw [← e, pO_barO])
  have hne : FM K (Matrix.single i j (1 : K)) ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 i) j
    rw [FM_single_apply, ite_pos' ⟨rfl, rfl⟩, ite_neg' (fun e => hn1 e.1), mul_zero, add_zero,
      Matrix.zero_apply] at this
    exact one_ne_zero this
  obtain ⟨c, hc⟩ : ∃ c : LO odd N M,
      FM K (Matrix.single i j (1 : K)) (leadI c.1).1 (leadI c.1).2 ≠ 0 := by
    by_contra hall
    apply hne
    rw [e]
    refine Finset.sum_eq_zero fun c _ => ?_
    have : FM K (Matrix.single i j (1 : K)) (leadI c.1).1 (leadI c.1).2 = 0 := by
      by_contra h
      exact hall ⟨c, h⟩
    rw [this, zero_smul]
  rw [FM_single_apply] at hc
  by_cases hc1 : i = (leadI c.1).1 ∧ j = (leadI c.1).2
  · exact star c i j (by rw [hc1.1, hc1.2]) hi hj hdeg
  · by_cases hc2 : barO j = (leadI c.1).1 ∧ barO i = (leadI c.1).2
    · have hdeg' : dO (barO j) - dO (barO i) = -1 := by
        rw [dO_bar, dO_bar]
        omega
      have h5 := star c (barO j) (barO i) (by rw [hc2.1, hc2.2]) (barO_mem_Sall hj)
        (barO_mem_Sall hi) hdeg'
      rw [ThF_barbar, LinearMap.smul_apply] at h5
      exact (smul_eq_zero.mp h5).resolve_left (neg_ne_zero.mpr (thO_ne_zero _ _))
    · rw [ite_neg' hc1, ite_neg' hc2, mul_zero, add_zero] at hc
      exact absurd rfl hc

end OddSingularVector
