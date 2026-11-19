/-
The Casimir candidate as a chain sum, in the model.

* `Cas_Se_vac'`, `Cas_Sd_vac'`: the two Casimir operators on `ThF i j vac` in triangular form:
  `Cas Se` gives the scalar `cso i` plus `4 ∑_{l < i} ThF i l (ThF l j vac)`, and `Cas Sd` gives the
  scalar `cgl j` plus `2 ∑_{k > j} ThF k j (ThF i k vac)`.
* `posO`, `atO` of `Defs/OSPChain.lean` against `posV`; `rowsO_eq`, `colsO_eq`: the sets of the
  definition of the chain sum are the positions of `Se` before `i₀` and of `Sd` after `p`.
* `repO_FO`: the element `FO x y` acts as `ThF x y`.
* `aeval_Pso_chain`, `aeval_Pgl_chain`: each product of Casimir factors applied to `ThF i j vac` is
  a sum over chains (`chainSum_eq_aeval` of `ChainAbs.lean`).
-/
import OddSingularVector.OSP.Family
import OddSingularVector.OSP.ChainAbs
import OddSingularVector.Defs.OSPChain

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Signs on the block of the `ε`'s -/

theorem pO_of_Se {odd : Bool} {i : IdxO N M} (hi : i ∈ Se odd) : pO i = false := by
  have hd := (mem_Se.mp hi).2
  rcases i with _ | ⟨_ | _, a⟩
  · rfl
  · rw [dO_f] at hd
    by_cases ha : (a : ℕ) < N
    · rw [ite_pos' ha] at hd
      omega
    · exact decide_eq_false ha
  · rw [dO_t] at hd
    by_cases ha : (a : ℕ) < N
    · rw [ite_pos' ha] at hd
      omega
    · exact decide_eq_false ha

theorem gO_of_Se {odd : Bool} {i : IdxO N M} (hi : i ∈ Se odd) : gO K i = 1 := by
  have hd := (mem_Se.mp hi).2
  rcases i with _ | ⟨_ | _, a⟩
  · rfl
  · rfl
  · rw [dO_t] at hd
    by_cases ha : (a : ℕ) < N
    · rw [ite_pos' ha] at hd
      omega
    · show (if (a : ℕ) < N then (-1 : K) else 1) = 1
      rw [ite_neg' ha]

/-- The sign `θ` is `1` on the block of the `ε`'s. -/
theorem thO_Se {odd : Bool} {i j : IdxO N M} (hi : i ∈ Se odd) (hj : j ∈ Se odd) :
    thO K i j = 1 := by
  unfold thO
  rw [gO_of_Se hi, gO_of_Se hj, pO_of_Se hi, Bool.false_and, ite_neg' Bool.false_ne_true,
    mul_one, mul_one]

/-! ### The Casimir operators in triangular form -/

/-- `Cas Se` on `ThF i j vac`: the scalar `cso i`, plus four times the sum over the rows `l`
before `i`. -/
theorem Cas_Se_vac' (odd : Bool) (lam : Idx N M → K) {i j : IdxO N M}
    (hi : i ∈ Se odd) (hj : j ∈ (Sd : Finset (IdxO N M))) :
    Cas lam (Se odd) (ThF lam i j vac) = cso odd lam i • ThF lam i j vac
      + (4 : K) • ∑ l ∈ (Se odd).filter (fun l => (posV l : Idx (DV N M) 0) < posV i),
          ThF lam i l (ThF lam l j vac) := by
  classical
  rw [Cas_Se_vac odd lam (mem_Sd.mp hj), Hval_Se_vv odd lam (mem_Sd.mp hj)]
  congr 1
  have key : ∀ k ∈ Se odd, ∀ l ∈ Se odd,
      (if (posV l : Idx (DV N M) 0) < posV k then
          sgp K l • ThF lam k l ((if k = i then ThF lam l j vac else 0)
            + (if barO l = i then
                (-thO K (barO k) (barO l)) • ThF lam (barO k) j vac else 0)) else 0)
        = (if k = i then (if (posV l : Idx (DV N M) 0) < posV i then
              ThF lam i l (ThF lam l j vac) else 0) else 0)
          + (if l = barO i then (if (posV (barO k) : Idx (DV N M) 0) < posV i then
              ThF lam i (barO k) (ThF lam (barO k) j vac) else 0) else 0) := by
    intro k hk l hl
    rw [sgp_Se hl, one_smul]
    by_cases hlt : (posV l : Idx (DV N M) 0) < posV k
    · rw [ite_pos' hlt, map_add]
      congr 1
      · by_cases hki : k = i
        · rw [ite_pos' hki, ite_pos' hki, ← hki, ite_pos' hlt]
        · rw [ite_neg' hki, ite_neg' hki, map_zero]
      · by_cases hli : l = barO i
        · have hbl : barO l = i := by rw [hli, barO_barO]
          have hlt' : (posV (barO k) : Idx (DV N M) 0) < posV i := by
            rw [← hbl]
            exact (posV_bar_lt k l).mpr hlt
          have hb := ThF_barbar lam i (barO k)
          rw [barO_barO, thO_Se hi (barO_mem_Se hk)] at hb
          rw [ite_pos' hbl, ite_pos' hli, ite_pos' hlt', map_smul, hbl,
            thO_Se (barO_mem_Se hk) hi, hli, hb, LinearMap.smul_apply, smul_smul]
          norm_num
        · have hbl : ¬ barO l = i := fun e => hli (by rw [← e, barO_barO])
          rw [ite_neg' hbl, ite_neg' hli, map_zero]
    · rw [ite_neg' hlt]
      have z1 : (if k = i then (if (posV l : Idx (DV N M) 0) < posV i then
          ThF lam i l (ThF lam l j vac) else 0) else 0) = 0 := by
        by_cases hki : k = i
        · rw [ite_pos' hki, ← hki, ite_neg' hlt]
        · rw [ite_neg' hki]
      have z2 : (if l = barO i then (if (posV (barO k) : Idx (DV N M) 0) < posV i then
          ThF lam i (barO k) (ThF lam (barO k) j vac) else 0) else 0) = 0 := by
        by_cases hli : l = barO i
        · have hbl : barO l = i := by rw [hli, barO_barO]
          have hn : ¬ (posV (barO k) : Idx (DV N M) 0) < posV i := by
            rw [← hbl]
            exact fun h => hlt ((posV_bar_lt k l).mp h)
          rw [ite_pos' hli, ite_neg' hn]
        · rw [ite_neg' hli]
      rw [z1, z2, add_zero]
  have h1 : ∑ k ∈ Se odd, ∑ l ∈ Se odd,
      (if k = i then (if (posV l : Idx (DV N M) 0) < posV i then
        ThF lam i l (ThF lam l j vac) else 0) else 0)
      = ∑ l ∈ (Se odd).filter (fun l => (posV l : Idx (DV N M) 0) < posV i),
          ThF lam i l (ThF lam l j vac) := by
    rw [Finset.sum_eq_single i (fun k _ hki => Finset.sum_eq_zero fun l _ => ite_neg' hki _ _)
      (fun h => absurd hi h), Finset.sum_filter]
    exact Finset.sum_congr rfl fun l _ => ite_pos' rfl _ _
  have h2 : ∑ k ∈ Se odd, ∑ l ∈ Se odd,
      (if l = barO i then (if (posV (barO k) : Idx (DV N M) 0) < posV i then
        ThF lam i (barO k) (ThF lam (barO k) j vac) else 0) else 0)
      = ∑ l ∈ (Se odd).filter (fun l => (posV l : Idx (DV N M) 0) < posV i),
          ThF lam i l (ThF lam l j vac) := by
    have e : ∀ k ∈ Se odd, ∑ l ∈ Se odd,
        (if l = barO i then (if (posV (barO k) : Idx (DV N M) 0) < posV i then
          ThF lam i (barO k) (ThF lam (barO k) j vac) else 0) else 0)
        = (if (posV (barO k) : Idx (DV N M) 0) < posV i then
          ThF lam i (barO k) (ThF lam (barO k) j vac) else 0) := by
      intro k _
      rw [Finset.sum_eq_single (barO i) (fun l _ hl => ite_neg' hl _ _)
        (fun h => absurd (barO_mem_Se hi) h), ite_pos' rfl]
    rw [Finset.sum_congr rfl e, Finset.sum_filter]
    refine Finset.sum_equiv (Function.Involutive.toPerm barO barO_barO) (fun k => ?_)
      (fun k _ => rfl)
    constructor
    · exact fun h => barO_mem_Se h
    · intro h
      have h' : barO k ∈ Se odd := h
      have := barO_mem_Se h'
      rwa [barO_barO] at this
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => key k hk l hl]
  simp only [Finset.sum_add_distrib]
  rw [h1, h2, ← two_smul K, smul_smul]
  norm_num

/-- `Cas Sd` on `ThF i j vac`: the scalar `cgl j`, plus twice the sum over the columns `k`
after `j`. -/
theorem Cas_Sd_vac' (odd : Bool) (lam : Idx N M → K) {i j : IdxO N M}
    (hi : i ∈ Se odd) (hj : j ∈ (Sd : Finset (IdxO N M))) :
    Cas lam Sd (ThF lam i j vac) = cgl lam j • ThF lam i j vac
      + (2 : K) • ∑ k ∈ (Sd : Finset (IdxO N M)).filter
          (fun k => (posV j : Idx (DV N M) 0) < posV k), ThF lam k j (ThF lam i k vac) := by
  classical
  rw [Cas_Sd_vac lam (mem_Se.mp hi).2 (mem_Sd.mp hj),
    Hval_Sd_vv lam (mem_Se.mp hi).2 (mem_Sd.mp hj), sgp_Sd hj, Finset.sum_filter]
  have e : ∀ k ∈ (Sd : Finset (IdxO N M)),
      (if (posV j : Idx (DV N M) 0) < posV k then
          (-1 : K) • ThF lam k j (ThF lam i k vac) else 0)
        = -(if (posV j : Idx (DV N M) 0) < posV k then
          ThF lam k j (ThF lam i k vac) else 0) := by
    intro k _
    split_ifs
    · rw [neg_one_smul]
    · rw [neg_zero]
  rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib, smul_neg, sub_neg_eq_add]

/-! ### Positions -/

theorem posO_eq (x : IdxO N M) : posO x = ((posV x : Idx (DV N M) 0) : ℕ) := by
  rcases x with _ | ⟨_ | _, a⟩ <;> rfl

theorem atO_posO (x : IdxO N M) : atO (posO x) = x := by
  rcases x with _ | ⟨_ | _, a⟩
  · show atO (N + M) = none
    unfold atO
    rw [dite_neg' (lt_irrefl _), dite_neg' (by omega)]
  · show atO (a : ℕ) = _
    unfold atO
    rw [dite_pos' a.isLt]
  · have ha := a.isLt
    show atO (2 * (N + M) - (a : ℕ)) = _
    unfold atO
    rw [dite_neg' (by omega), dite_pos' (by omega)]
    refine congrArg (fun z : Idx N M => (some (true, z) : IdxO N M)) (Fin.ext ?_)
    show 2 * (N + M) - (2 * (N + M) - (a : ℕ)) = a
    omega

theorem posO_injective : Function.Injective (posO (N := N) (M := M)) :=
  Function.LeftInverse.injective atO_posO

/-- The positions of the vectors of the block of the `ε`'s. -/
def SeN (odd : Bool) (N M : ℕ) : Finset ℕ := (Se odd : Finset (IdxO N M)).image posO

theorem posO_mem_SeN {odd : Bool} {x : IdxO N M} (hx : x ∈ Se odd) : posO x ∈ SeN odd N M :=
  Finset.mem_image_of_mem _ hx

theorem atO_mem_Se {odd : Bool} {n : ℕ} (hn : n ∈ SeN odd N M) :
    (atO n : IdxO N M) ∈ Se odd := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
  rwa [atO_posO]

theorem posO_atO {odd : Bool} {n : ℕ} (hn : n ∈ SeN odd N M) :
    posO (atO n : IdxO N M) = n := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
  rw [atO_posO]

theorem sum_SeN_lt {A : Type*} [AddCommMonoid A] (odd : Bool) (n : ℕ) (f : ℕ → A) :
    ∑ l ∈ (SeN odd N M).filter (· < n), f l
      = ∑ x ∈ (Se odd : Finset (IdxO N M)).filter (fun x => posO x < n), f (posO x) := by
  unfold SeN
  rw [Finset.filter_image, Finset.sum_image fun a _ b _ h => posO_injective h]

theorem prod_SeN_lt {A : Type*} [CommMonoid A] (odd : Bool) (n : ℕ) (f : ℕ → A) :
    ∏ l ∈ (SeN odd N M).filter (· < n), f l
      = ∏ x ∈ (Se odd : Finset (IdxO N M)).filter (fun x => posO x < n), f (posO x) := by
  unfold SeN
  rw [Finset.filter_image, Finset.prod_image fun a _ b _ h => posO_injective h]

theorem Se_pos_bounds {odd : Bool} {x : IdxO N M} (hx : x ∈ Se odd) :
    N ≤ posO x ∧ posO x ≤ 2 * (N + M) - N := by
  have hd := (mem_Se.mp hx).2
  rcases x with _ | ⟨_ | _, a⟩
  · show N ≤ N + M ∧ N + M ≤ 2 * (N + M) - N
    omega
  · have ha := a.isLt
    rw [dO_f] at hd
    have hN : N ≤ (a : ℕ) := by
      by_contra h
      rw [ite_pos' (not_le.mp h)] at hd
      omega
    show N ≤ (a : ℕ) ∧ (a : ℕ) ≤ 2 * (N + M) - N
    omega
  · have ha := a.isLt
    rw [dO_t] at hd
    have hN : N ≤ (a : ℕ) := by
      by_contra h
      rw [ite_pos' (not_le.mp h)] at hd
      omega
    show N ≤ 2 * (N + M) - (a : ℕ) ∧ 2 * (N + M) - (a : ℕ) ≤ 2 * (N + M) - N
    omega

/-- The set `rowsO` of the definition of the chain sum: the positions of `Se` before `i₀`. -/
theorem rowsO_eq {odd : Bool} {i₀ : IdxO N M} (hi : i₀ ∈ Se odd) :
    rowsO odd N M (posO i₀) = (SeN odd N M).filter (· < posO i₀) := by
  have hb := (Se_pos_bounds hi).2
  ext k
  unfold rowsO
  rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h2⟩
    by_cases hk : k < N + M
    · have hm : (some (false, ⟨k, hk⟩) : IdxO N M) ∈ Se odd :=
        q_mem_Se odd false (q := ⟨k, hk⟩) h1
      exact Finset.mem_image.mpr ⟨_, hm, rfl⟩
    · by_cases hk2 : k = N + M
      · have ho := h3 hk2
        have hm : (none : IdxO N M) ∈ Se odd :=
          mem_Se.mpr ⟨(mem_Sall_iff odd _).mpr (fun h => by
            rw [ho] at h
            exact absurd h (by decide)), rfl⟩
        exact Finset.mem_image.mpr ⟨none, hm, hk2.symm⟩
      · have hk3 : 2 * (N + M) - k < N + M := by omega
        have hm : (some (true, ⟨2 * (N + M) - k, hk3⟩) : IdxO N M) ∈ Se odd :=
          q_mem_Se odd true (q := ⟨2 * (N + M) - k, hk3⟩) (by
            show N ≤ 2 * (N + M) - k
            omega)
        refine Finset.mem_image.mpr ⟨_, hm, ?_⟩
        show 2 * (N + M) - (2 * (N + M) - k) = k
        omega
  · rintro ⟨hk, h2⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    refine ⟨⟨(Se_pos_bounds hx).1, h2⟩, fun h => ?_⟩
    by_contra ho
    have ho' : odd = false := by
      cases odd
      · rfl
      · exact absurd rfl ho
    have hne := Se_ne_none hx ho'
    rcases x with _ | ⟨_ | _, a⟩
    · exact hne rfl
    · have ha := a.isLt
      have e : (a : ℕ) = N + M := h
      omega
    · have ha := a.isLt
      have e : 2 * (N + M) - (a : ℕ) = N + M := h
      omega

/-- The positions of the `δ`'s. -/
def SdN (N M : ℕ) : Finset (Idx N M) := Finset.univ.filter (fun k => (k : ℕ) < N)

theorem Sd_eq_image :
    (Sd : Finset (IdxO N M)) = (SdN N M).image (fun k => some (false, k)) := by
  ext x
  rw [mem_Sd, Finset.mem_image]
  constructor
  · intro h
    rcases x with _ | ⟨_ | _, a⟩
    · rw [dO_n] at h
      omega
    · rw [dO_f] at h
      by_cases ha : (a : ℕ) < N
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
      · rw [ite_neg' ha] at h
        omega
    · rw [dO_t] at h
      by_cases ha : (a : ℕ) < N
      · rw [ite_pos' ha] at h
        omega
      · rw [ite_neg' ha] at h
        omega
  · rintro ⟨k, hk, rfl⟩
    rw [dO_f, ite_pos' (Finset.mem_filter.mp hk).2]

/-- The set `colsO` of the definition of the chain sum: the positions of `Sd` after `p`. -/
theorem colsO_eq (p : Idx N M) : colsO p = (SdN N M).filter (p < ·) := by
  ext k
  unfold colsO SdN
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨⟨Finset.mem_univ _, h2⟩, h1⟩
  · rintro ⟨⟨_, h2⟩, h1⟩
    exact ⟨Finset.mem_univ _, h1, h2⟩

theorem sum_Sd_gt {A : Type*} [AddCommMonoid A] (p : Idx N M) (f : IdxO N M → A) :
    ∑ k ∈ (Sd : Finset (IdxO N M)).filter
        (fun k => (posV (some (false, p) : IdxO N M) : Idx (DV N M) 0) < posV k), f k
      = ∑ k ∈ colsO p, f (some (false, k)) := by
  rw [Sd_eq_image, Finset.filter_image,
    Finset.sum_image fun a _ b _ h => (Prod.mk.inj (Option.some.inj h)).2, colsO_eq]
  exact Finset.sum_congr (Finset.filter_congr fun k _ => posV_lt_ff k p) fun _ _ => rfl

theorem prod_Sd_gt {A : Type*} [CommMonoid A] (p : Idx N M) (f : IdxO N M → A) :
    ∏ k ∈ (Sd : Finset (IdxO N M)).filter
        (fun k => ((posV (some (false, p) : IdxO N M) : Idx (DV N M) 0) : ℕ)
          < ((posV k : Idx (DV N M) 0) : ℕ)), f k
      = ∏ k ∈ colsO p, f (some (false, k)) := by
  rw [Sd_eq_image, Finset.filter_image,
    Finset.prod_image fun a _ b _ h => (Prod.mk.inj (Option.some.inj h)).2, colsO_eq]
  exact Finset.prod_congr (Finset.filter_congr fun k _ => Fin.lt_def.symm) fun _ _ => rfl

/-! ### The elements `FO` act as the operators `ThF` -/

theorem repO_FO (odd : Bool) (lam : Idx N M → K) (x y : IdxO N M)
    (hz : odd = false → x ≠ none ∧ y ≠ none) :
    repO odd lam (FO K odd x y) = ThF lam x y := by
  unfold ThF
  rcases x with _ | ⟨_ | _, a⟩ <;> rcases y with _ | ⟨_ | _, b⟩
  · show repO odd lam 0 = _
    rw [map_zero, FM_nn, map_zero]
  · cases odd with
    | false => exact absurd rfl (hz rfl).1
    | true =>
      show repO true lam (-gen K true (.Rm b)) = _
      rw [map_neg, repO_gen, FM_nf, map_neg]
  · cases odd with
    | false => exact absurd rfl (hz rfl).1
    | true =>
      show repO true lam (rhoP K b • gen K true (.Rp b)) = _
      rw [map_smul, repO_gen, FM_nt, map_smul]
  · cases odd with
    | false => exact absurd rfl (hz rfl).2
    | true =>
      show repO true lam (gen K true (.Rp a)) = _
      rw [repO_gen, FM_fn]
  · show repO odd lam (gen K odd (.T a b)) = _
    rw [repO_gen, FM_ff odd]
  · show repO odd lam (gen K odd (.P a b)) = _
    rw [repO_gen, FM_ft odd]
  · cases odd with
    | false => exact absurd rfl (hz rfl).2
    | true =>
      show repO true lam (gen K true (.Rm a)) = _
      rw [repO_gen, FM_tn]
  · show repO odd lam (gen K odd (.Q a b)) = _
    rw [repO_gen, FM_tf odd]
  · show repO odd lam (sigT K b a • gen K odd (.T b a)) = _
    rw [map_smul, repO_gen, FM_tt odd, map_smul]

/-! ### The two products of Casimir factors as chain sums -/

theorem Pso_eq (odd : Bool) (lam : Idx N M → K) {i₀ : IdxO N M} (hi : i₀ ∈ Se odd) :
    Pso odd lam ((posV i₀ : Idx (DV N M) 0) : ℕ)
      = ∏ x ∈ rowsO odd N M (posO i₀),
          (Polynomial.X - Polynomial.C (cso odd lam (atO x))) := by
  unfold Pso
  rw [rowsO_eq hi, prod_SeN_lt]
  refine Finset.prod_congr (Finset.filter_congr fun x _ => ?_) fun x _ => ?_
  · rw [posO_eq, posO_eq]
  · rw [atO_posO]

theorem Pgl_eq (lam : Idx N M → K) (p : Idx N M) :
    Pgl lam ((posV (some (false, p) : IdxO N M) : Idx (DV N M) 0) : ℕ)
      = ∏ k ∈ colsO p, (Polynomial.X - Polynomial.C (cgl lam (some (false, k)))) := by
  unfold Pgl
  rw [prod_Sd_gt]

/-- The product of the factors of `Cas Se` applied to `ThF i₀ j vac` is the sum over the chains
of the block of the `ε`'s. -/
theorem aeval_Pso_chain (odd : Bool) (lam : Idx N M → K) {i₀ j : IdxO N M}
    (hi : i₀ ∈ Se odd) (hj : j ∈ (Sd : Finset (IdxO N M))) :
    Polynomial.aeval (Cas lam (Se odd)) (Pso odd lam ((posV i₀ : Idx (DV N M) 0) : ℕ))
        (ThF lam i₀ j vac)
      = ∑ I ∈ (rowsO odd N M (posO i₀)).powerset,
          ((4 : K) ^ I.card * ∏ x ∈ rowsO odd N M (posO i₀) \ I,
              (cso odd lam i₀ - cso odd lam (atO x)))
            • chainVec (fun n l => ThF lam (atO n) (atO l)) (fun n => ThF lam (atO n) j vac)
                (posO i₀) (I.sort (· ≥ ·)) := by
  classical
  have hcomm : ∀ n ∈ SeN odd N M, ∀ l ∈ SeN odd N M,
      Commute (ThF lam (atO n) (atO l)) (Cas lam (Se odd)) := by
    intro n hn l hl
    have hn' := atO_mem_Se hn
    have hl' := atO_mem_Se hl
    exact Cas_comm_ThF odd lam (Or.inr rfl)
      ((mem_Se.mp hn').2.trans (mem_Se.mp hl').2.symm)
      (fun ho => ⟨Se_ne_none hn' ho, Se_ne_none hl' ho⟩)
  have hT : ∀ n ∈ SeN odd N M, Cas lam (Se odd) (ThF lam (atO n) j vac)
      = cso odd lam (atO n) • ThF lam (atO n) j vac
        + (4 : K) • ∑ l ∈ (SeN odd N M).filter (· < n),
            ThF lam (atO n) (atO l) (ThF lam (atO l) j vac) := by
    intro n hn
    rw [Cas_Se_vac' odd lam (atO_mem_Se hn) hj, sum_SeN_lt]
    have hf : (Se odd : Finset (IdxO N M)).filter
          (fun l => (posV l : Idx (DV N M) 0) < posV (atO n : IdxO N M))
        = (Se odd).filter (fun x => posO x < n) := by
      refine Finset.filter_congr fun x _ => ?_
      rw [Fin.lt_def, ← posO_eq, ← posO_eq, posO_atO hn]
    rw [hf]
    congr 2
    exact Finset.sum_congr rfl fun x _ => by rw [atO_posO]
  have key := chainSum_eq_aeval (SeN odd N M) (fun n => cso odd lam (atO n)) 4
    (Cas lam (Se odd)) (fun n l => ThF lam (atO n) (atO l)) (fun n => ThF lam (atO n) j vac)
    hcomm hT (posO_mem_SeN hi)
  rw [← rowsO_eq hi] at key
  simp only [atO_posO] at key
  rw [Pso_eq odd lam hi]
  exact key

/-- The product of the factors of `Cas Sd` applied to `ThF i (0,p) vac` is the sum over the
chains of the block of the `δ`'s. -/
theorem aeval_Pgl_chain (odd : Bool) (lam : Idx N M → K) {i : IdxO N M} (hi : i ∈ Se odd)
    {p : Idx N M} (hp : (p : ℕ) < N) :
    Polynomial.aeval (Cas lam Sd)
        (Pgl lam ((posV (some (false, p) : IdxO N M) : Idx (DV N M) 0) : ℕ))
        (ThF lam i (some (false, p)) vac)
      = ∑ J ∈ (colsO p).powerset,
          ((2 : K) ^ J.card * ∏ k ∈ colsO p \ J,
              (cgl lam (some (false, p)) - cgl lam (some (false, k))))
            • chainVec (fun k k' => ThF lam (some (false, k')) (some (false, k)))
                (fun k => ThF lam i (some (false, k)) vac) p (J.sort (· ≤ ·)) := by
  classical
  have hmem : ∀ k ∈ SdN N M, (some (false, k) : IdxO N M) ∈ (Sd : Finset (IdxO N M)) :=
    fun k hk => fp_mem_Sd (Finset.mem_filter.mp hk).2
  have hcomm : ∀ k ∈ SdN N M, ∀ k' ∈ SdN N M,
      Commute (ThF lam (some (false, k')) (some (false, k))) (Cas lam Sd) := by
    intro k hk k' hk'
    exact Cas_comm_ThF odd lam (Or.inl rfl)
      ((mem_Sd.mp (hmem k' hk')).trans (mem_Sd.mp (hmem k hk)).symm)
      (fun _ => ⟨Option.some_ne_none _, Option.some_ne_none _⟩)
  have hT : ∀ k ∈ SdN N M, Cas lam Sd (ThF lam i (some (false, k)) vac)
      = cgl lam (some (false, k)) • ThF lam i (some (false, k)) vac
        + (2 : K) • ∑ k' ∈ (SdN N M).filter (k < ·),
            ThF lam (some (false, k')) (some (false, k)) (ThF lam i (some (false, k')) vac) := by
    intro k hk
    rw [Cas_Sd_vac' odd lam hi (hmem k hk), sum_Sd_gt, colsO_eq]
  have key := chainSum_eq_aeval_gt (SdN N M) (fun k => cgl lam (some (false, k))) 2
    (Cas lam Sd) (fun k k' => ThF lam (some (false, k')) (some (false, k)))
    (fun k => ThF lam i (some (false, k)) vac) hcomm hT
    (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)
  rw [← colsO_eq] at key
  rw [Pgl_eq]
  exact key

/-! ### Chains as actions of elements of the enveloping algebra -/

theorem getLastD_ind {α : Type*} (P : α → Prop) :
    ∀ (l : List α) (a : α), P a → (∀ x ∈ l, P x) → P (l.getLastD a)
  | [], _, ha, _ => ha
  | x :: xs, a, _, hl => by
    rw [List.getLastD_cons]
    exact getLastD_ind P xs x (hl x List.mem_cons_self)
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

/-- An operator that commutes with the operators of a chain passes to its last vector. -/
theorem apply_chainVec {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}
    (T : Module.End K V) (L : ι → ι → Module.End K V) (E : ι → V) (P : ι → Prop)
    (hc : ∀ a b, P a → P b → T * L a b = L a b * T) :
    ∀ (l : List ι) (i : ι), P i → (∀ x ∈ l, P x) →
      T (chainVec L E i l) = chainVec L (fun x => T (E x)) i l
  | [], _, _, _ => rfl
  | x :: xs, i, hi, hl => by
    have hx := hl x List.mem_cons_self
    show T (L i x (chainVec L E x xs)) = L i x (chainVec L (fun x => T (E x)) x xs)
    rw [← apply_chainVec T L E P hc xs x hx (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
    exact congrArg (fun A : Module.End K V => A (chainVec L E x xs)) (hc i x hi hx)

/-- A chain of the block of the `ε`'s is the action of the product `chainDownO`. -/
theorem chainVec_so (odd : Bool) (lam : Idx N M → K) (E : ℕ → Fock K (DV N M) 0) :
    ∀ (l : List ℕ) (n : ℕ), n ∈ SeN odd N M → (∀ x ∈ l, x ∈ SeN odd N M) →
      chainVec (fun n l => ThF lam (atO n) (atO l)) E n l
        = repO odd lam (chainDownO K odd (n :: l)) (E (l.getLastD n))
  | [], n, _, _ => by
    show E n = repO odd lam 1 (E n)
    rw [map_one, Module.End.one_apply]
  | x :: xs, n, hn, hl => by
    have hx := hl x List.mem_cons_self
    show ThF lam (atO n) (atO x) (chainVec (fun n l => ThF lam (atO n) (atO l)) E x xs)
      = repO odd lam (FO K odd (atO n) (atO x) * chainDownO K odd (x :: xs))
          (E ((x :: xs).getLastD n))
    rw [chainVec_so odd lam E xs x hx (fun y hy => hl y (List.mem_cons_of_mem _ hy)), map_mul,
      Module.End.mul_apply, repO_FO odd lam _ _ (fun ho =>
        ⟨Se_ne_none (atO_mem_Se hn) ho, Se_ne_none (atO_mem_Se hx) ho⟩), List.getLastD_cons]

/-- A chain of the block of the `δ`'s is the action of the product `chainUpO`. -/
theorem chainVec_gl (odd : Bool) (lam : Idx N M → K) (E : Idx N M → Fock K (DV N M) 0) :
    ∀ (l : List (Idx N M)) (p : Idx N M),
      chainVec (fun k k' => ThF lam (some (false, k')) (some (false, k))) E p l
        = repO odd lam (chainUpO K odd (p :: l)) (E (l.getLastD p))
  | [], p => by
    show E p = repO odd lam 1 (E p)
    rw [map_one, Module.End.one_apply]
  | k :: ks, p => by
    show ThF lam (some (false, k)) (some (false, p))
        (chainVec (fun k k' => ThF lam (some (false, k')) (some (false, k))) E k ks)
      = repO odd lam (gen K odd (.T k p) * chainUpO K odd (k :: ks)) (E ((k :: ks).getLastD p))
    rw [chainVec_gl odd lam E ks k, map_mul, Module.End.mul_apply, repO_gen, List.getLastD_cons]
    unfold ThF
    rw [FM_ff odd]

/-! ### The candidate as a double sum over chains -/

/-- The vector of a pair of chains: the action on the vacuum of the product of the two chains and
of the odd root vector. -/
noncomputable def chainPairVec (odd : Bool) (lam : Idx N M → K) (i₀ : IdxO N M) (p : Idx N M)
    (I : Finset ℕ) (J : Finset (Idx N M)) : Fock K (DV N M) 0 :=
  repO odd lam (chainDownO K odd (posO i₀ :: I.sort (· ≥ ·)) * chainUpO K odd (p :: J.sort (· ≤ ·))
    * FO K odd (atO ((I.sort (· ≥ ·)).getLastD (posO i₀)))
        (some (false, (J.sort (· ≤ ·)).getLastD p))) vac

/-- **The Casimir candidate is a sum over the pairs of chains**, with the coefficients given by the
Casimir scalars. -/
theorem wCas_eq_sum (odd : Bool) (lam : Idx N M → K) {i₀ : IdxO N M} (hi : i₀ ∈ Se odd)
    {p : Idx N M} (hp : (p : ℕ) < N) :
    wCas odd lam i₀ (some (false, p))
      = ∑ I ∈ (rowsO odd N M (posO i₀)).powerset, ∑ J ∈ (colsO p).powerset,
          (((4 : K) ^ I.card * ∏ x ∈ rowsO odd N M (posO i₀) \ I,
              (cso odd lam i₀ - cso odd lam (atO x)))
            * ((2 : K) ^ J.card * ∏ k ∈ colsO p \ J,
              (cgl lam (some (false, p)) - cgl lam (some (false, k)))))
          • chainPairVec odd lam i₀ p I J := by
  classical
  unfold wCas
  rw [aeval_Pso_chain odd lam hi (fp_mem_Sd hp), map_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hn₀ : posO i₀ ∈ SeN odd N M := posO_mem_SeN hi
  have hIS : ∀ x ∈ I.sort (· ≥ ·), x ∈ SeN odd N M := by
    intro x hx
    have h1 : x ∈ rowsO odd N M (posO i₀) :=
      Finset.mem_powerset.mp hI ((Finset.mem_sort _).mp hx)
    rw [rowsO_eq hi] at h1
    exact (Finset.mem_filter.mp h1).1
  have hTL : ∀ a b : ℕ, a ∈ SeN odd N M → b ∈ SeN odd N M →
      Polynomial.aeval (Cas lam Sd)
          (Pgl lam ((posV (some (false, p) : IdxO N M) : Idx (DV N M) 0) : ℕ))
        * ThF lam (atO a) (atO b)
      = ThF lam (atO a) (atO b) * Polynomial.aeval (Cas lam Sd)
          (Pgl lam ((posV (some (false, p) : IdxO N M) : Idx (DV N M) 0) : ℕ)) := by
    intro a b ha hb
    have ha' := atO_mem_Se ha
    have hb' := atO_mem_Se hb
    exact (commute_aeval (Cas_comm_ThF odd lam (Or.inl rfl)
      ((mem_Se.mp ha').2.trans (mem_Se.mp hb').2.symm)
      (fun ho => ⟨Se_ne_none ha' ho, Se_ne_none hb' ho⟩)) _).symm
  have h1 := apply_chainVec _ (fun n l => ThF lam (atO n) (atO l))
    (fun n => ThF lam (atO n) (some (false, p)) vac) (fun n => n ∈ SeN odd N M) hTL
    (I.sort (· ≥ ·)) (posO i₀) hn₀ hIS
  have hlast : (atO ((I.sort (· ≥ ·)).getLastD (posO i₀)) : IdxO N M) ∈ Se odd :=
    atO_mem_Se (getLastD_ind (fun n => n ∈ SeN odd N M) _ _ hn₀ hIS)
  rw [map_smul, h1, chainVec_so odd lam _ (I.sort (· ≥ ·)) (posO i₀) hn₀ hIS]
  rw [aeval_Pgl_chain odd lam hlast hp, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, smul_smul, chainVec_gl odd lam _ (J.sort (· ≤ ·)) p]
  unfold chainPairVec
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    repO_FO odd lam _ _ (fun ho => ⟨Se_ne_none hlast ho, Option.some_ne_none _⟩)]

end OddSingularVector
