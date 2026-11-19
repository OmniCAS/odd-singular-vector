/-
The reduction to `g_0` (Lemma A) for the Borel subalgebra (II) of `osp(2M|2N)`.

This is `OSP/LemmaA.lean` (`lemmaA_pos`) and `lemmaA_gen` of `OSP/ChainFormula.lean` with the order
`posV` replaced by `posE` and the `δ`-degree `dO` by the `ε`-degree `dE`. The vector `none` is the
last vector of the order `posE` and never occurs in a matrix of `osp(2M|2N)`, so every statement on
positions is made for indices different from `none` (the indices of `Sall false`).

* `expand_LOE`: a lower triangular matrix of `osp(2M|2N)` of `ε`-degree `-1` is the combination of
  the matrices of the odd lowering generators `T a b`, `Q a b` (`a < N ≤ b`) of (II), with the
  entries at their leading positions as coefficients (the leading coefficients `lcE` are `1`).
* `repE_UF`, `ThFE_WofE`: the operator `ThFE j i` is the action of the element `UF j i` of the
  enveloping algebra; `UF_smul_mem_ZsE`: it shifts the `ε`-degree by `dE j - dE i`.
* `ThFE_deg_twoE`, `ThFE_deg_oneE`: on the vector of a family (of `ε`-degree `-1`), a position of
  `ε`-degree `2` gives `0` and a position of `ε`-degree `1` gives a vector `QuE r · vac`.
* `lemmaA_posE`: if the Casimir scalars of `λ` and `μ` agree, the positions of `ε`-degree `1`
  annihilate the vector of a family of weight `μ` annihilated by the upper positions of degree `0`.
* `lemmaAE`: then all the positive generators of (II) annihilate it.

The Casimir operator `CasE (Sall false)` acts on `WofE P = repE(…) vac` by `HvalE (hatv λ)`
(`CasE_repE`), and on a vector of weight `μ` by `HvalE (hatv μ)` plus twice
`∑_{posE b < posE a} sgp b · F_{a,b} F_{b,a} W` (`CasE_apply`). The terms with `dE b = dE a`
vanish by hypothesis, those with `dE b - dE a = 2` because `F_{b,a} W` has `ε`-degree `1`, and
those with `dE b - dE a = 1` are `f_c · QuE (r) · vac` for odd lowering generators `f_c`; the
independence `QuOE_vac_injective_deg` then kills each `F_{b,a} W`.
-/
import OddSingularVector.OSPE.Inj
import OddSingularVector.OSPE.CasScalar

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Positions and the `ε`-degree -/

/-- Away from `none`, an index pair of `ε`-degree `-1` is a lower position for `posE`. -/
theorem posE_lt_of_dE {i j : IdxO N M} (hi : i ≠ none) (hj : j ≠ none)
    (h : dE i - dE j = -1) : posE j < posE i := by
  rcases i with _ | ⟨_ | _, a⟩
  · exact absurd rfl hi
  all_goals rcases j with _ | ⟨_ | _, b⟩
  all_goals first
    | exact absurd rfl hj
    | (have ha := a.isLt; have hb := b.isLt
       simp only [posE_false, posE_true, dE_f, dE_t, ordE] at h ⊢
       split_ifs at h ⊢ <;> omega)

/-- Away from `none`, the `ε`-degree decreases along `posE`, by at most `2`. -/
theorem dE_anti {j i : IdxO N M} (hj : j ≠ none) (hi : i ≠ none) (h : posE j < posE i) :
    dE i ≤ dE j ∧ dE j - dE i ≤ 2 := by
  rcases i with _ | ⟨_ | _, a⟩
  · exact absurd rfl hi
  all_goals rcases j with _ | ⟨_ | _, b⟩
  all_goals first
    | exact absurd rfl hj
    | (have ha := a.isLt; have hb := b.isLt
       simp only [posE_false, posE_true, dE_f, dE_t, ordE] at h ⊢
       split_ifs at h ⊢ <;> omega)

/-- Away from `none`, two indices whose `ε`-degrees differ by `1` have different parities (one is
in the inner block of the `δ`'s, the other one is an `ε`). -/
theorem pO_ne_of_dE {i j : IdxO N M} (hi : i ≠ none) (hj : j ≠ none)
    (h : dE i - dE j = -1 ∨ dE i - dE j = 1) : pO i ≠ pO j := by
  rcases i with _ | ⟨_ | _, a⟩
  · exact absurd rfl hi
  all_goals rcases j with _ | ⟨_ | _, b⟩
  all_goals first
    | exact absurd rfl hj
    | (show decide ((a : ℕ) < N) ≠ decide ((b : ℕ) < N)
       simp only [dE_f, dE_t] at h
       intro e
       have e' := decide_eq_decide.mp e
       by_cases ha : (a : ℕ) < N
       · have hb := e'.mp ha
         rw [ite_neg' (not_le.mpr ha), ite_neg' (not_le.mpr hb)] at h
         omega
       · have hb : ¬ (b : ℕ) < N := fun hb => ha (e'.mpr hb)
         rw [ite_pos' (not_lt.mp ha), ite_pos' (not_lt.mp hb)] at h
         omega)

/-- A matrix of `ε`-degree `-1` without entries in the row and the column of `none` is lower
triangular for `posE`. -/
theorem lowME_of_degME_neg_one {X : Matrix (IdxO N M) (IdxO N M) K} (hd : DegME (-1) X)
    (hz : ∀ i : IdxO N M, X none i = 0 ∧ X i none = 0) : LowME X := by
  intro i j h
  have hi : i ≠ none := fun e => h (by rw [e]; exact (hz j).1)
  have hj : j ≠ none := fun e => h (by rw [e]; exact (hz i).2)
  exact posE_lt_of_dE hi hj (hd i j h)

/-! ### The expansion in the odd lowering generators -/

/-- The odd lowering generators of (II) are the normalised lowering generators of `ε`-degree
`-1`. -/
theorem isLOE_iff (g : Gen N M) : IsLOE g ↔ IsNLE g ∧ gdegE g = -1 := by
  cases g with
  | T a b =>
    rw [gdegE_T]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨ordE_lt_of_block h1 h2, ?_⟩
      rw [ite_neg' (not_le.mpr h1), ite_pos' h2]
      norm_num
    · rintro ⟨_, h2⟩
      show (a : ℕ) < N ∧ N ≤ (b : ℕ)
      split_ifs at h2 <;> omega
  | Q a b =>
    rw [gdegE_Q]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Or.inl (Fin.lt_def.mpr (by omega)), ?_⟩
      rw [ite_neg' (not_le.mpr h1), ite_pos' h2]
      norm_num
    · rintro ⟨h1, h2⟩
      show (a : ℕ) < N ∧ N ≤ (b : ℕ)
      have h1' : (a : ℕ) < b ∨ ((a : ℕ) = b ∧ (a : ℕ) < N) := by
        rcases h1 with h | h
        · exact Or.inl (Fin.lt_def.mp h)
        · exact Or.inr ⟨congrArg Fin.val h.1, h.2⟩
      split_ifs at h2 <;> omega
  | P a b => exact ⟨fun h => h.elim, fun h => h.1.elim⟩
  | Rp a => exact ⟨fun h => h.elim, fun h => h.1.elim⟩
  | Rm a => exact ⟨fun h => h.elim, fun h => h.1.elim⟩

/-- **A lower triangular matrix of `osp(2M|2N)` of `ε`-degree `-1` is the combination of the
matrices of the odd lowering generators of (II)**, with the entries at the leading positions as
coefficients. -/
theorem expand_LOE [CharZero K] (X : Matrix (IdxO N M) (IdxO N M) K)
    (hs : starM K X = -X) (hl : LowME X) (hd : DegME (-1) X)
    (hz : ∀ i : IdxO N M, X none i = 0 ∧ X i none = 0) :
    X = ∑ c : LOE N M, X (leadI c.1).1 (leadI c.1).2 • mat K false c.1 := by
  classical
  set Y : Matrix (IdxO N M) (IdxO N M) K :=
    ∑ c : LOE N M, X (leadI c.1).1 (leadI c.1).2 • mat K false c.1 with hY
  have hsY : starM K Y = -Y := by
    rw [hY, starM_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [starM_smul, starM_mat, smul_neg]
  have hlY : LowME Y := LowME.sum _ fun c _ => (c.2.low (K := K)).smul _
  have hzY : ∀ i : IdxO N M, Y none i = 0 ∧ Y i none = 0 := by
    intro i
    rw [hY, Matrix.sum_apply, Matrix.sum_apply]
    constructor
    · refine Finset.sum_eq_zero fun c _ => ?_
      rw [Matrix.smul_apply, (mat_none (K := K) c.1 i).1, smul_zero]
    · refine Finset.sum_eq_zero fun c _ => ?_
      rw [Matrix.smul_apply, (mat_none (K := K) c.1 i).2, smul_zero]
  -- the value of `Y` at the leading entry of a normalised lowering generator
  have lead : ∀ g₀ : Gen N M, IsNLE g₀ →
      Y (leadI g₀).1 (leadI g₀).2 = X (leadI g₀).1 (leadI g₀).2 := by
    intro g₀ hg₀
    have e : Y (leadI g₀).1 (leadI g₀).2
        = ∑ c : LOE N M, if c.1 = g₀ then X (leadI c.1).1 (leadI c.1).2 else 0 := by
      rw [hY, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.smul_apply, mat_leadE hg₀ c.2.nl, smul_eq_mul]
      split_ifs with h
      · rw [← h, lcE_LO c.2, mul_one]
      · rw [mul_zero]
    rw [e]
    by_cases hp : IsLOE g₀
    · rw [Finset.sum_eq_single (⟨g₀, hp⟩ : LOE N M)]
      · rw [ite_pos' rfl]
      · intro c _ hne
        rw [ite_neg' (fun h => hne (Subtype.ext h))]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hX : X (leadI g₀).1 (leadI g₀).2 = 0 := by
        by_contra hne
        exact hp ((isLOE_iff g₀).mpr ⟨hg₀, hd _ _ hne⟩)
      rw [hX]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [ite_neg' (fun h : c.1 = g₀ => hp (h ▸ c.2))]
  have hZ : X - Y = 0 := by
    refine eq_zero_of_leadE (X - Y) ?_ (hl.sub hlY) ?_ ?_ ?_ ?_
    · rw [starM_sub, hs, hsY]
      abel
    · intro i
      rw [Matrix.sub_apply, Matrix.sub_apply, (hz i).1, (hz i).2, (hzY i).1, (hzY i).2, sub_zero]
      exact ⟨rfl, rfl⟩
    · intro a b hba
      have := lead (.T a b) hba
      rw [Matrix.sub_apply]
      exact sub_eq_zero.mpr this.symm
    · intro a b hab
      have := lead (.Q a b) (Or.inl hab)
      rw [Matrix.sub_apply]
      exact sub_eq_zero.mpr this.symm
    · intro a ha
      have := lead (.Q a a) (Or.inr ⟨rfl, ha⟩)
      rw [Matrix.sub_apply]
      exact sub_eq_zero.mpr this.symm
  exact sub_eq_zero.mp hZ

/-! ### The operators `ThFE` as actions of elements of the enveloping algebra -/

/-- `UF j i` acts on the model of (II) as `ThFE j i`. -/
theorem repE_UF [CharZero K] (lam : Idx N M → K) {j i : IdxO N M} (hj : j ≠ none)
    (hi : i ≠ none) : repE lam (UF K false j i) = ThFE lam j i := by
  unfold UF ThFE
  have e1 : repE lam (Finsupp.linearCombination K (gen K false)
        (cAll (FM K (Matrix.single j i (1 : K)))))
      = Finsupp.linearCombination K (fun g => ThetaE lam (mat K false g))
        (cAll (FM K (Matrix.single j i (1 : K)))) := by
    have := Finsupp.apply_linearCombination K (repE lam).toLinearMap (gen K false)
      (cAll (FM K (Matrix.single j i (1 : K))))
    rw [AlgHom.toLinearMap_apply] at this
    have hf : (⇑(repE lam).toLinearMap ∘ gen K false)
        = fun g : Gen N M => ThetaE lam (mat K false g) := funext fun g => repE_gen lam g
    rw [this, hf]
  have e2 : Finsupp.linearCombination K (fun g => ThetaE lam (mat K false g))
        (cAll (FM K (Matrix.single j i (1 : K))))
      = ThetaE lam (Finsupp.linearCombination K (mat K false)
        (cAll (FM K (Matrix.single j i (1 : K))))) :=
    (Finsupp.apply_linearCombination K (ThetaE lam) (mat K false) _).symm
  rw [e1, e2, decAll false _ (starM_FM _) (fun _ k => FM_single_none hj hi k)]

theorem WofE_eq_repE (lam : Idx N M → K) (P : LOE N M → MvPolynomial (LEE N M) K) :
    WofE lam P = repE lam (∑ c, gen K false c.1 * QuE K (P c)) vac := by
  unfold WofE
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, repE_gen, Module.End.mul_apply]

/-- `ThFE j i` on the vector of a family is the image of `UF j i • x`. -/
theorem ThFE_WofE [CharZero K] (lam : Idx N M → K) (P : LOE N M → MvPolynomial (LEE N M) K)
    {j i : IdxO N M} (hj : j ≠ none) (hi : i ≠ none) :
    toModelE lam (ThFE lam j i (WofE lam P))
      = vermaEToModel lam
          (UF K false j i • ∑ c, (gen K false c.1 * QuE K (P c)) • hwvE lam) := by
  rw [map_smul, vermaEToModel_familyE, smul_toModelE, repE_UF lam hj hi]

/-- `UF j i` shifts the `ε`-degree by `dE j - dE i`. -/
theorem UF_smul_mem_ZsE [CharZero K] (lam : Idx N M → K) (j i : IdxO N M) {d : ℤ}
    {x : VermaE lam} (hx : x ∈ ZsE lam d) :
    UF K false j i • x ∈ ZsE lam (dE j - dE i + d) := by
  unfold UF
  refine cAll_smul_memE _ (dE j - dE i) (degME_FM_single (K := K) j i) x _ fun g hg => ?_
  have := gen_ZsE lam g hx
  rwa [hg] at this

/-- A position of `ε`-degree `2` annihilates the vector of a family. -/
theorem ThFE_deg_twoE [CharZero K] (lam : Idx N M → K) (P : LOE N M → MvPolynomial (LEE N M) K)
    {j i : IdxO N M} (hj : j ≠ none) (hi : i ≠ none) (hd : dE j - dE i = 2) :
    ThFE lam j i (WofE lam P) = 0 := by
  have h1 := UF_smul_mem_ZsE lam j i (family_mem_ZsE lam P)
  rw [hd] at h1
  have h2 := ZsE_pos lam (by norm_num : (0 : ℤ) < 2 + -1) h1
  have h3 := ThFE_WofE lam P hj hi
  rw [h2, map_zero] at h3
  exact (toModelE lam).injective (h3.trans (map_zero _).symm)

/-- A position of `ε`-degree `1` maps the vector of a family to a vector `QuE r · vac`. -/
theorem ThFE_deg_oneE [CharZero K] (lam : Idx N M → K) (P : LOE N M → MvPolynomial (LEE N M) K)
    {j i : IdxO N M} (hj : j ≠ none) (hi : i ≠ none) (hd : dE j - dE i = 1) :
    ∃ r : MvPolynomial (LEE N M) K, ThFE lam j i (WofE lam P) = repE lam (QuE K r) vac := by
  have h1 := UF_smul_mem_ZsE lam j i (family_mem_ZsE lam P)
  rw [hd] at h1
  obtain ⟨r, hr⟩ := ZsE_zero_form lam (by simpa using h1)
  refine ⟨r, ?_⟩
  have h3 := ThFE_WofE lam P hj hi
  rw [hr, vermaEToModel_smul_hwvE] at h3
  exact (toModelE lam).injective h3

/-! ### Lemma A -/

/-- **Lemma A for (II), for the positions.** If the Casimir scalars of `λ` and `μ` agree, the
positions of `ε`-degree `1` annihilate the vector of a family of weight `μ` that is annihilated by
the upper positions of `ε`-degree `0`. -/
theorem lemmaA_posE [CharZero K] (lam mu : Idx N M → K)
    (P : LOE N M → MvPolynomial (LEE N M) K)
    (hwt : ∀ a, ThetaE lam (mat K false (.T a a)) (WofE lam P) = mu a • WofE lam P)
    (hg0 : ∀ j i : IdxO N M, j ∈ Sall false → i ∈ Sall false → posE j < posE i → dE j = dE i →
      ThFE lam j i (WofE lam P) = 0)
    (hH : HvalE (Sall false) (hatv lam) = HvalE (Sall false) (hatv mu))
    (j i : IdxO N M) (hj : j ∈ Sall false) (hi : i ∈ Sall false) (hd : dE j - dE i = 1) :
    ThFE lam j i (WofE lam P) = 0 := by
  classical
  set W := WofE lam P with hW
  have hnz : ∀ a : IdxO N M, a ∈ Sall false → a ≠ none :=
    fun a ha => (mem_Sall_iff false a).mp ha rfl
  have hbb : ∀ j i : IdxO N M, ThFE lam (barO i) (barO j) = (-thO K j i) • ThFE lam j i := by
    intro j i
    unfold ThFE
    rw [FM_single_barbar, map_smul]
  -- the two computations of the Casimir operator
  have h1 : CasE lam (Sall false) W = HvalE (Sall false) (hatv lam) • W := by
    rw [hW, WofE_eq_repE]
    exact CasE_repE lam _
  have h2 := CasE_apply lam (Sall false) W (hatv mu) (ThFE_diag_of_weight lam mu W hwt)
  have h3 : ∑ a ∈ Sall false, ∑ b ∈ Sall false, (if posE b < posE a then
      sgp K b • ThFE lam a b (ThFE lam b a W) else 0) = 0 := by
    rw [h1, hH] at h2
    have h4 := add_left_cancel (h2.symm.trans (add_zero _).symm)
    exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
  -- the vectors `ThFE b a W` for upper positions
  have hzero : ∀ a b : IdxO N M, a ∈ Sall false → b ∈ Sall false →
      posE b < posE a → dE b - dE a ≠ 1 → ThFE lam b a W = 0 := by
    intro a b ha hb hlt hne
    have h5 := dE_anti (hnz b hb) (hnz a ha) hlt
    rcases (by omega : dE b = dE a ∨ dE b - dE a = 2) with h6 | h6
    · exact hg0 b a hb ha hlt h6
    · exact ThFE_deg_twoE lam P (hnz b hb) (hnz a ha) h6
  have hex : ∀ a b : IdxO N M, ∃ r : MvPolynomial (LEE N M) K, a ∈ Sall false →
      b ∈ Sall false → posE b < posE a → ThFE lam b a W = repE lam (QuE K r) vac := by
    intro a b
    by_cases hc : a ∈ Sall false ∧ b ∈ Sall false ∧ posE b < posE a
    · by_cases h1' : dE b - dE a = 1
      · obtain ⟨r, hr⟩ := ThFE_deg_oneE lam P (hnz b hc.2.1) (hnz a hc.1) h1'
        exact ⟨r, fun _ _ _ => hr⟩
      · refine ⟨0, fun ha hb hlt => ?_⟩
        rw [hzero a b ha hb hlt h1', map_zero, map_zero, LinearMap.zero_apply]
    · exact ⟨0, fun ha hb hlt => absurd ⟨ha, hb, hlt⟩ hc⟩
  choose rr hrr using hex
  -- the coefficients of the odd lowering positions on the odd lowering generators
  set A : LOE N M → IdxO N M → IdxO N M → K := fun c a b =>
    if dE a - dE b = -1 then FM K (Matrix.single a b (1 : K)) (leadI c.1).1 (leadI c.1).2 else 0
    with hA
  have hA' : ∀ c a b, A c a b = if dE a - dE b = -1 then
      FM K (Matrix.single a b (1 : K)) (leadI c.1).1 (leadI c.1).2 else 0 := fun _ _ _ => rfl
  have hexp : ∀ a b : IdxO N M, a ∈ Sall false → b ∈ Sall false → posE b < posE a →
      ThFE lam a b (ThFE lam b a W)
        = ∑ c : LOE N M, A c a b • ThetaE lam (mat K false c.1) (ThFE lam b a W) := by
    intro a b ha hb hlt
    by_cases hdeg : dE a - dE b = -1
    · have hD : DegME (-1) (FM K (Matrix.single a b (1 : K))) := by
        have := degME_FM_single (K := K) a b
        rwa [hdeg] at this
      have hzF := fun k => FM_single_none (K := K) (hnz a ha) (hnz b hb) k
      have e := expand_LOE (FM K (Matrix.single a b (1 : K))) (starM_FM _)
        (lowME_of_degME_neg_one hD hzF) hD hzF
      have e' : ThFE lam a b = ∑ c : LOE N M,
          FM K (Matrix.single a b (1 : K)) (leadI c.1).1 (leadI c.1).2
            • ThetaE lam (mat K false c.1) := by
        unfold ThFE
        conv_lhs => rw [e]
        rw [map_sum]
        exact Finset.sum_congr rfl fun c _ => map_smul _ _ _
      rw [e', LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [LinearMap.smul_apply, hA' c a b, ite_pos' hdeg]
    · have hne : dE b - dE a ≠ 1 := fun h => hdeg (by omega)
      rw [hzero a b ha hb hlt hne, map_zero]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [map_zero, smul_zero]
  -- the family of polynomials of the sum
  set R : LOE N M → MvPolynomial (LEE N M) K := fun c =>
    ∑ a ∈ Sall false, ∑ b ∈ Sall false, (if posE b < posE a then
      (sgp K b * A c a b) • rr a b else 0) with hR
  have hRv : ∀ c : LOE N M, repE lam (QuE K (R c)) vac
      = ∑ a ∈ Sall false, ∑ b ∈ Sall false, (if posE b < posE a then
          (sgp K b * A c a b) • ThFE lam b a W else 0) := by
    intro c
    show repE lam (QuE K (∑ a ∈ Sall false, ∑ b ∈ Sall false,
      (if posE b < posE a then (sgp K b * A c a b) • rr a b else 0))) vac = _
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b hb => ?_
    split_ifs with hlt
    · rw [map_smul, map_smul, LinearMap.smul_apply, hrr a b ha hb hlt]
    · rw [map_zero, map_zero, LinearMap.zero_apply]
  have key : ∑ c : LOE N M, ThetaE lam (mat K false c.1) (repE lam (QuE K (R c)) vac) = 0 := by
    rw [← h3]
    have e1 : ∀ c : LOE N M, ThetaE lam (mat K false c.1) (repE lam (QuE K (R c)) vac)
        = ∑ a ∈ Sall false, ∑ b ∈ Sall false, (if posE b < posE a then
            (sgp K b * A c a b) • ThetaE lam (mat K false c.1) (ThFE lam b a W) else 0) := by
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
  have hR0 := QuOE_vac_injective_deg lam (dgFE R) R (le_dgFE R) key
  -- the two terms of the sum for a generator
  have star : ∀ (c : LOE N M) (i₀ j₀ : IdxO N M), leadI c.1 = (i₀, j₀) → i₀ ∈ Sall false →
      j₀ ∈ Sall false → dE i₀ - dE j₀ = -1 → ThFE lam j₀ i₀ W = 0 := by
    intro c i₀ j₀ hlead hi₀ hj₀ hdeg
    have hpar : pO i₀ ≠ pO j₀ := pO_ne_of_dE (hnz i₀ hi₀) (hnz j₀ hj₀) (Or.inl hdeg)
    have hn1 : barO j₀ ≠ i₀ := fun e => hpar (by rw [← e, pO_barO])
    have hsum := hRv c
    rw [hR0 c, map_zero, map_zero, LinearMap.zero_apply] at hsum
    have hval : ∀ a b : IdxO N M, a ∈ Sall false → b ∈ Sall false →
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
    have hdeg' : dE (barO j₀) - dE (barO i₀) = -1 := by
      rw [dE_bar, dE_bar]
      omega
    have e2 : A c (barO j₀) (barO i₀) = -thO K i₀ j₀ := by
      rw [hA' c (barO j₀) (barO i₀), ite_pos' hdeg', hlead, FM_single_apply,
        ite_neg' (fun e => hn1 e.1), barO_barO, barO_barO, ite_pos' ⟨rfl, rfl⟩, mul_one, zero_add]
    have hlt1 : posE j₀ < posE i₀ := posE_lt_of_dE (hnz i₀ hi₀) (hnz j₀ hj₀) hdeg
    have hlt2 : posE (barO i₀) < posE (barO j₀) :=
      posE_lt_of_dE (hnz _ (barO_mem_Sall hj₀)) (hnz _ (barO_mem_Sall hi₀)) hdeg'
    -- collapse the double sum
    have hcol : ∑ a ∈ Sall false, ∑ b ∈ Sall false,
        (if posE b < posE a then (sgp K b * A c a b) • ThFE lam b a W else 0)
        = (sgp K j₀ * A c i₀ j₀) • ThFE lam j₀ i₀ W
          + (sgp K (barO i₀) * A c (barO j₀) (barO i₀)) • ThFE lam (barO i₀) (barO j₀) W := by
      rw [← Finset.sum_product']
      have hne : ((i₀, j₀) : IdxO N M × IdxO N M) ≠ (barO j₀, barO i₀) :=
        fun e => hn1 (congrArg Prod.fst e).symm
      rw [Finset.sum_eq_add (i₀, j₀) (barO j₀, barO i₀) hne]
      · rw [ite_pos' hlt1, ite_pos' hlt2]
      · rintro ⟨a, b⟩ hab ⟨h1', h2'⟩
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        show (if posE b < posE a then (sgp K b * A c a b) • ThFE lam b a W else 0) = 0
        rw [hval a b ha hb h1' h2', mul_zero, zero_smul]
        split_ifs <;> rfl
      · intro h
        exact absurd (Finset.mem_product.mpr ⟨hi₀, hj₀⟩) h
      · intro h
        exact absurd (Finset.mem_product.mpr ⟨barO_mem_Sall hj₀, barO_mem_Sall hi₀⟩) h
    rw [hcol, e1, e2, hbb, sgp_barO, mul_one, LinearMap.smul_apply, smul_smul,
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
  have hdeg : dE i - dE j = -1 := by omega
  have hD : DegME (-1) (FM K (Matrix.single i j (1 : K))) := by
    have := degME_FM_single (K := K) i j
    rwa [hdeg] at this
  have hzF := fun k => FM_single_none (K := K) (hnz i hi) (hnz j hj) k
  have e := expand_LOE (FM K (Matrix.single i j (1 : K))) (starM_FM _)
    (lowME_of_degME_neg_one hD hzF) hD hzF
  have hpar : pO i ≠ pO j := pO_ne_of_dE (hnz i hi) (hnz j hj) (Or.inl hdeg)
  have hn1 : barO j ≠ i := fun e => hpar (by rw [← e, pO_barO])
  have hne : FM K (Matrix.single i j (1 : K)) ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 i) j
    rw [FM_single_apply, ite_pos' ⟨rfl, rfl⟩, ite_neg' (fun e => hn1 e.1), mul_zero, add_zero,
      Matrix.zero_apply] at this
    exact one_ne_zero this
  obtain ⟨c, hc⟩ : ∃ c : LOE N M,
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
    · have hdeg' : dE (barO j) - dE (barO i) = -1 := by
        rw [dE_bar, dE_bar]
        omega
      have h5 := star c (barO j) (barO i) (by rw [hc2.1, hc2.2]) (barO_mem_Sall hj)
        (barO_mem_Sall hi) hdeg'
      rw [hbb, LinearMap.smul_apply] at h5
      exact (smul_eq_zero.mp h5).resolve_left (neg_ne_zero.mpr (thO_ne_zero _ _))
    · rw [ite_neg' hc1, ite_neg' hc2, mul_zero, add_zero] at hc
      exact absurd rfl hc

/-- **Lemma A for the Borel subalgebra (II).** If the Casimir scalars of `λ` and `μ` agree, a
vector of a family of weight `μ` that is annihilated by the upper positions of `ε`-degree `0` (the
positive part of `g_0 = gl(M) ⊕ sp(2N)`) is annihilated by all the positive generators of (II). -/
theorem lemmaAE [CharZero K] (lam mu : Idx N M → K)
    (P : LOE N M → MvPolynomial (LEE N M) K)
    (hwt : ∀ a, ThetaE lam (mat K false (.T a a)) (WofE lam P) = mu a • WofE lam P)
    (hg0 : ∀ j i : IdxO N M, j ∈ Sall false → i ∈ Sall false → posE j < posE i → dE j = dE i →
      ThFE lam j i (WofE lam P) = 0)
    (hH : HvalE (Sall false) (hatv lam) = HvalE (Sall false) (hatv mu))
    (e : Gen N M) (he : IsPosE e) : ThetaE lam (mat K false e) (WofE lam P) = 0 := by
  have key : ∀ j i : IdxO N M, j ≠ none → i ≠ none → posE j < posE i →
      ThFE lam j i (WofE lam P) = 0 := by
    intro j i hj hi hlt
    have h5 := dE_anti hj hi hlt
    have hj' : j ∈ Sall false := (mem_Sall_iff false j).mpr fun _ => hj
    have hi' : i ∈ Sall false := (mem_Sall_iff false i).mpr fun _ => hi
    rcases (by omega : dE j = dE i ∨ dE j - dE i = 1 ∨ dE j - dE i = 2) with h6 | h6 | h6
    · exact hg0 j i hj' hi' hlt h6
    · exact lemmaA_posE lam mu P hwt hg0 hH j i hj' hi' h6
    · exact ThFE_deg_twoE lam P hj hi h6
  cases e with
  | T a b =>
    rw [← FM_ff false a b]
    exact key _ _ (Option.some_ne_none _) (Option.some_ne_none _) (posE_lt_ff he)
  | P a b =>
    rw [← FM_ft false a b]
    exact key _ _ (Option.some_ne_none _) (Option.some_ne_none _) (posE_lt_ft a b)
  | Q a b => exact he.elim
  | Rp a => exact he.elim
  | Rm a => exact he.elim

end OddSingularVector
