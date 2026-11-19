/-
The two Casimir operators of `g_0 = gl(M) ⊕ sp(2N)` on the odd lowering root vectors, in the model
of the Borel subalgebra (II).

* `SdE`: the vectors `(0,e)`, `e` an `ε` (the outer positions); `SeE`: the vectors `(0,d)`, `(1,d)`,
  `d` a `δ` (the inner block, the standard representation of `sp(2N)`).
* `ThFE_bracket`, `ThFE_raise_vac`, `ThFE_diag_vac`: brackets of the operators `F_{x,y}`, and their
  action on the vectors `F_{i,j} · vac`.
* `CasE_SeE_vac'` (T1): `CasE SeE (F_{i,j} vac) = cspE i • F_{i,j} vac
  - 4 ∑_{l ∈ SeE, l before i} F_{i,l} F_{l,j} vac`;
  `CasE_SdE_vac'` (T2): `CasE SdE (F_{i,j} vac) = cglE j • F_{i,j} vac
  - 2 ∑_{k ∈ SdE, k after j} F_{k,j} F_{i,k} vac`.
-/
import OddSingularVector.OSPE.OffModel
import OddSingularVector.OSP.ChainAbs

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Brackets of the operators `ThFE` -/

theorem ThFE_bracket (lam : Idx N M → K) (l k i j : IdxO N M) :
    ThFE lam l k * ThFE lam i j - sg K (pvV l k) (pvV i j) • (ThFE lam i j * ThFE lam l k)
      = ((if k = i then ThFE lam l j else 0)
          + (if barO l = i then (-thO K (barO k) (barO l)) • ThFE lam (barO k) j else 0))
        - sg K (pvV l k) (pvV i j)
          • ((if l = j then ThFE lam i k else 0)
            + (if barO k = j then (-thO K (barO k) (barO l)) • ThFE lam i (barO l) else 0)) := by
  have h := ThetaE_ThFE lam (pvV l k) (FM K (Matrix.single l k (1 : K))) (FM_single_parity l k)
    (starM_FM _) i j
  rw [sum_FM_left l k i (fun k' => ThFE lam k' j),
    sum_FM_right l k j (fun k' => ThFE lam i k')] at h
  exact h

/-- A raising operator on an operator `ThFE` applied to the vacuum. -/
theorem ThFE_raise_vac (lam : Idx N M → K) {l k : IdxO N M} (hl : l ≠ none) (hk : k ≠ none)
    (hlt : posE l < posE k) (i j : IdxO N M) :
    ThFE lam l k (ThFE lam i j vac)
      = ((if k = i then ThFE lam l j vac else 0)
          + (if barO l = i then (-thO K (barO k) (barO l)) • ThFE lam (barO k) j vac else 0))
        - sg K (pvV l k) (pvV i j)
          • ((if l = j then ThFE lam i k vac else 0)
            + (if barO k = j then
                (-thO K (barO k) (barO l)) • ThFE lam i (barO l) vac else 0)) := by
  have h := congrArg (fun T : Op K (DVE N M) 0 => T vac) (ThFE_bracket lam l k i j)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    LinearMap.add_apply] at h
  rw [ThFE_vac_of_lt lam hl hk hlt, map_zero, smul_zero, sub_zero] at h
  rw [h]
  congr 1
  · congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  · congr 1
    congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp

theorem ThFE_diag_vac (lam : Idx N M → K) (i j a : IdxO N M) :
    ThFE lam a a (ThFE lam i j vac) = vv lam i j a • ThFE lam i j vac := by
  have h := congrArg (fun T : Op K (DVE N M) 0 => T vac) (ThFE_bracket lam a a i j)
  have hp : pvV a a = false := by
    rw [pvV_eq]
    simp
  have hs : sg K (pvV a a) (pvV i j) = 1 := by
    rw [hp]
    rfl
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    LinearMap.add_apply] at h
  rw [hs, one_smul, one_smul,
    ThFE_diag_of_weight lam lam vac (ThetaE_Tdiag_vac lam) a, map_smul, thO_bar_eq,
    thO_self] at h
  have t1 : (if a = i then ThFE lam a j else 0) vac
      = (if a = i then (1 : K) else 0) • ThFE lam i j vac := by
    by_cases h1 : a = i
    · rw [ite_pos' h1, ite_pos' h1, one_smul, h1]
    · rw [ite_neg' h1, ite_neg' h1, zero_smul, LinearMap.zero_apply]
  have t2 : (if barO a = i then (-1 : K) • ThFE lam (barO a) j else 0) vac
      = (-(if barO a = i then (1 : K) else 0)) • ThFE lam i j vac := by
    by_cases h1 : barO a = i
    · rw [ite_pos' h1, ite_pos' h1, LinearMap.smul_apply, h1]
    · rw [ite_neg' h1, ite_neg' h1, neg_zero, zero_smul, LinearMap.zero_apply]
  have t3 : (if a = j then ThFE lam i a else 0) vac
      = (if a = j then (1 : K) else 0) • ThFE lam i j vac := by
    by_cases h1 : a = j
    · rw [ite_pos' h1, ite_pos' h1, one_smul, h1]
    · rw [ite_neg' h1, ite_neg' h1, zero_smul, LinearMap.zero_apply]
  have t4 : (if barO a = j then (-1 : K) • ThFE lam i (barO a) else 0) vac
      = (-(if barO a = j then (1 : K) else 0)) • ThFE lam i j vac := by
    by_cases h1 : barO a = j
    · rw [ite_pos' h1, ite_pos' h1, LinearMap.smul_apply, h1]
    · rw [ite_neg' h1, ite_neg' h1, neg_zero, zero_smul, LinearMap.zero_apply]
  rw [t1, t2, t3, t4] at h
  have e : ThFE lam a a (ThFE lam i j vac)
      = hatv lam a • ThFE lam i j vac
        + ((if a = i then (1 : K) else 0) • ThFE lam i j vac
            + (-(if barO a = i then (1 : K) else 0)) • ThFE lam i j vac
          - ((if a = j then (1 : K) else 0) • ThFE lam i j vac
            + (-(if barO a = j then (1 : K) else 0)) • ThFE lam i j vac)) := by
    rw [← h]
    abel
  rw [e]
  unfold vv
  module

/-! ### The two blocks of indices -/

/-- The outer positions: `(0,e)` with `e` an `ε`. -/
def isSd : IdxO N M → Bool
  | some (false, a) => decide (N ≤ (a : ℕ))
  | _ => false

/-- The inner block: `(0,d)` and `(1,d)` with `d` a `δ`. -/
def isSe : IdxO N M → Bool
  | some (_, a) => decide ((a : ℕ) < N)
  | none => false

/-- The outer positions. -/
def SdE : Finset (IdxO N M) := Finset.univ.filter (fun i => isSd i = true)

/-- The inner block. -/
def SeE : Finset (IdxO N M) := Finset.univ.filter (fun i => isSe i = true)

theorem mem_SdE {i : IdxO N M} : i ∈ (SdE : Finset (IdxO N M)) ↔ ∃ a : Idx N M,
    i = some (false, a) ∧ N ≤ (a : ℕ) := by
  unfold SdE
  rw [Finset.mem_filter]
  rcases i with _ | ⟨_ | _, a⟩
  · simp [isSd]
  · simp [isSd]
  · simp [isSd]

theorem mem_SeE {i : IdxO N M} : i ∈ (SeE : Finset (IdxO N M)) ↔ ∃ (b : Bool) (a : Idx N M),
    i = some (b, a) ∧ (a : ℕ) < N := by
  unfold SeE
  rw [Finset.mem_filter]
  rcases i with _ | ⟨b, a⟩
  · simp [isSe]
  · simp [isSe]

theorem SeE_ne_none {i : IdxO N M} (h : i ∈ (SeE : Finset (IdxO N M))) : i ≠ none := by
  obtain ⟨b, a, rfl, _⟩ := mem_SeE.mp h
  exact Option.some_ne_none _

theorem SdE_ne_none {i : IdxO N M} (h : i ∈ (SdE : Finset (IdxO N M))) : i ≠ none := by
  obtain ⟨a, rfl, _⟩ := mem_SdE.mp h
  exact Option.some_ne_none _

theorem barO_mem_SeE {i : IdxO N M} (h : i ∈ (SeE : Finset (IdxO N M))) : barO i ∈ SeE := by
  obtain ⟨b, a, rfl, ha⟩ := mem_SeE.mp h
  exact mem_SeE.mpr ⟨!b, a, rfl, ha⟩

theorem barO_not_mem_SdE {i : IdxO N M} (h : i ∈ (SdE : Finset (IdxO N M))) : barO i ∉ SdE := by
  obtain ⟨a, rfl, _⟩ := mem_SdE.mp h
  intro h'
  obtain ⟨b, hb, _⟩ := mem_SdE.mp h'
  simp [barO] at hb

theorem SeE_ne_SdE {i j : IdxO N M} (hi : i ∈ (SeE : Finset (IdxO N M))) (hj : j ∈ SdE) :
    i ≠ j := by
  obtain ⟨b, a, rfl, ha⟩ := mem_SeE.mp hi
  obtain ⟨c, rfl, hc⟩ := mem_SdE.mp hj
  intro e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  rw [e.2] at ha
  omega

theorem barO_SeE_ne_SdE {i j : IdxO N M} (hi : i ∈ (SeE : Finset (IdxO N M))) (hj : j ∈ SdE) :
    barO i ≠ j := SeE_ne_SdE (barO_mem_SeE hi) hj

theorem SdE_ne_barO_SdE {i j : IdxO N M} (hi : i ∈ (SdE : Finset (IdxO N M))) (hj : j ∈ SdE) :
    barO i ≠ j := fun e => barO_not_mem_SdE hi (e ▸ hj)

theorem pO_SeE {i : IdxO N M} (h : i ∈ (SeE : Finset (IdxO N M))) : pO i = true := by
  obtain ⟨b, a, rfl, ha⟩ := mem_SeE.mp h
  exact decide_eq_true ha

theorem pO_SdE {i : IdxO N M} (h : i ∈ (SdE : Finset (IdxO N M))) : pO i = false := by
  obtain ⟨a, rfl, ha⟩ := mem_SdE.mp h
  exact decide_eq_false (not_lt.mpr ha)

theorem sgp_SeE {i : IdxO N M} (h : i ∈ (SeE : Finset (IdxO N M))) : sgp K i = -1 := by
  unfold sgp
  rw [pO_SeE h]
  rfl

theorem sgp_SdE {i : IdxO N M} (h : i ∈ (SdE : Finset (IdxO N M))) : sgp K i = 1 := by
  unfold sgp
  rw [pO_SdE h]
  rfl

theorem pvV_SeE {i j : IdxO N M} (hi : i ∈ (SeE : Finset (IdxO N M))) (hj : j ∈ SeE) :
    pvV i j = false := by
  rw [pvV_eq, pO_SeE hi, pO_SeE hj]
  rfl

theorem pvV_SdE {i j : IdxO N M} (hi : i ∈ (SdE : Finset (IdxO N M))) (hj : j ∈ SdE) :
    pvV i j = false := by
  rw [pvV_eq, pO_SdE hi, pO_SdE hj]
  rfl

theorem ssO_SeE {i j : IdxO N M} (hi : i ∈ (SeE : Finset (IdxO N M))) (hj : j ∈ SeE) :
    ssO K i j = 1 := by
  unfold ssO
  rw [pO_SeE hi, pO_SeE hj]
  rfl

theorem ThFE_barbar (lam : Idx N M → K) (j i : IdxO N M) :
    ThFE lam (barO i) (barO j) = (-thO K j i) • ThFE lam j i := by
  unfold ThFE
  rw [FM_single_barbar, map_smul]

/-! ### The Casimir operators in triangular form -/

/-- The diagonal values on the inner block for a row `i`. -/
def vvi (lam : Idx N M → K) (i a : IdxO N M) : K :=
  hatv lam a + (if a = i then 1 else 0) - (if barO a = i then 1 else 0)

/-- The diagonal values on the outer positions for a column `j`. -/
def vvj (lam : Idx N M → K) (j a : IdxO N M) : K :=
  hatv lam a - (if a = j then 1 else 0) + (if barO a = j then 1 else 0)

/-- The scalar of the Casimir operator of `sp(2N)` on a row `i`. -/
def cspE (lam : Idx N M → K) (i : IdxO N M) : K := HvalE SeE (vvi lam i)

/-- The scalar of the Casimir operator of `gl(M)` on a column `j`. -/
def cglE (lam : Idx N M → K) (j : IdxO N M) : K := HvalE SdE (vvj lam j)

theorem HvalE_congr_on (S : Finset (IdxO N M)) (v v' : IdxO N M → K)
    (h : ∀ a ∈ S, v a = v' a) : HvalE S v = HvalE S v' := by
  unfold HvalE
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [h i hi]
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [h i hi, h j hj]

theorem HvalE_SeE_vv (lam : Idx N M → K) {i j : IdxO N M} (hj : j ∈ (SdE : Finset (IdxO N M))) :
    HvalE SeE (vv lam i j) = cspE lam i := by
  refine HvalE_congr_on _ _ _ fun a ha => ?_
  unfold vv vvi
  rw [ite_neg' (SeE_ne_SdE ha hj), ite_neg' (barO_SeE_ne_SdE ha hj), sub_zero, add_zero]

theorem HvalE_SdE_vv (lam : Idx N M → K) {i j : IdxO N M} (hi : i ∈ (SeE : Finset (IdxO N M))) :
    HvalE SdE (vv lam i j) = cglE lam j := by
  refine HvalE_congr_on _ _ _ fun a ha => ?_
  unfold vv vvj
  have h1 : ¬ a = i := fun e => SeE_ne_SdE hi ha e.symm
  have h2 : ¬ barO a = i := fun e => by
    have := barO_mem_SeE hi
    rw [← e, barO_barO] at this
    exact SeE_ne_SdE this ha rfl
  rw [ite_neg' h1, ite_neg' h2, add_zero, sub_zero]

/-- **(T1)**: `CasE SeE` on `ThFE i j vac`. -/
theorem CasE_SeE_vac' (lam : Idx N M → K) {i j : IdxO N M}
    (hi : i ∈ (SeE : Finset (IdxO N M))) (hj : j ∈ (SdE : Finset (IdxO N M))) :
    CasE lam SeE (ThFE lam i j vac) = cspE lam i • ThFE lam i j vac
      + (-4 : K) • ∑ l ∈ (SeE : Finset (IdxO N M)).filter (fun l => posE l < posE i),
          ThFE lam i l (ThFE lam l j vac) := by
  classical
  rw [CasE_apply lam SeE (ThFE lam i j vac) (vv lam i j) (fun a => ThFE_diag_vac lam i j a),
    HvalE_SeE_vv lam hj]
  congr 1
  have key : ∀ k ∈ (SeE : Finset (IdxO N M)), ∀ l ∈ (SeE : Finset (IdxO N M)),
      (if posE l < posE k then sgp K l • ThFE lam k l (ThFE lam l k (ThFE lam i j vac)) else 0)
        = (-1 : K) • ((if k = i then (if posE l < posE i then
              ThFE lam i l (ThFE lam l j vac) else 0) else 0)
          + (if l = barO i then (if posE (barO k) < posE i then
              ThFE lam i (barO k) (ThFE lam (barO k) j vac) else 0) else 0)) := by
    intro k hk l hl
    rw [sgp_SeE hl]
    by_cases hlt : posE l < posE k
    · rw [ite_pos' hlt, ThFE_raise_vac lam (SeE_ne_none hl) (SeE_ne_none hk) hlt i j,
        ite_neg' (fun e : l = j => SeE_ne_SdE hl hj e),
        ite_neg' (fun e : barO k = j => barO_SeE_ne_SdE hk hj e), add_zero, smul_zero,
        sub_zero, map_add]
      congr 1
      congr 1
      · by_cases hki : k = i
        · rw [ite_pos' hki, ite_pos' hki, ← hki, ite_pos' hlt]
        · rw [ite_neg' hki, ite_neg' hki, map_zero]
      · by_cases hli : l = barO i
        · have hbl : barO l = i := by rw [hli, barO_barO]
          have hlt' : posE (barO k) < posE i := by
            rw [← hbl]
            exact (posE_barO_lt (SeE_ne_none hk) (SeE_ne_none hl)).mpr hlt
          have hb := ThFE_barbar lam i (barO k)
          rw [barO_barO] at hb
          rw [ite_pos' hbl, ite_pos' hli, ite_pos' hlt', map_smul, hbl, hli, hb,
            LinearMap.smul_apply, smul_smul]
          have e := thO_mul_swap (K := K) (barO k) i
          rw [ssO_SeE (barO_mem_SeE hk) hi] at e
          rw [show (-thO K (barO k) i) * (-thO K i (barO k)) = (1 : K) by
            rw [neg_mul_neg, e], one_smul]
        · have hbl : ¬ barO l = i := fun e => hli (by rw [← e, barO_barO])
          rw [ite_neg' hbl, ite_neg' hli, map_zero]
    · rw [ite_neg' hlt]
      have z1 : (if k = i then (if posE l < posE i then
          ThFE lam i l (ThFE lam l j vac) else 0) else 0) = 0 := by
        by_cases hki : k = i
        · rw [ite_pos' hki, ← hki, ite_neg' hlt]
        · rw [ite_neg' hki]
      have z2 : (if l = barO i then (if posE (barO k) < posE i then
          ThFE lam i (barO k) (ThFE lam (barO k) j vac) else 0) else 0) = 0 := by
        by_cases hli : l = barO i
        · have hbl : barO l = i := by rw [hli, barO_barO]
          have hn : ¬ posE (barO k) < posE i := by
            rw [← hbl]
            exact fun h => hlt ((posE_barO_lt (SeE_ne_none hk) (SeE_ne_none hl)).mp h)
          rw [ite_pos' hli, ite_neg' hn]
        · rw [ite_neg' hli]
      rw [z1, z2, add_zero, smul_zero]
  have h1 : ∑ k ∈ (SeE : Finset (IdxO N M)), ∑ l ∈ (SeE : Finset (IdxO N M)),
      (if k = i then (if posE l < posE i then ThFE lam i l (ThFE lam l j vac) else 0) else 0)
      = ∑ l ∈ (SeE : Finset (IdxO N M)).filter (fun l => posE l < posE i),
          ThFE lam i l (ThFE lam l j vac) := by
    rw [Finset.sum_eq_single i (fun k _ hki => Finset.sum_eq_zero fun l _ => ite_neg' hki _ _)
      (fun h => absurd hi h), Finset.sum_filter]
    exact Finset.sum_congr rfl fun l _ => ite_pos' rfl _ _
  have h2 : ∑ k ∈ (SeE : Finset (IdxO N M)), ∑ l ∈ (SeE : Finset (IdxO N M)),
      (if l = barO i then (if posE (barO k) < posE i then
        ThFE lam i (barO k) (ThFE lam (barO k) j vac) else 0) else 0)
      = ∑ l ∈ (SeE : Finset (IdxO N M)).filter (fun l => posE l < posE i),
          ThFE lam i l (ThFE lam l j vac) := by
    have e : ∀ k ∈ (SeE : Finset (IdxO N M)), ∑ l ∈ (SeE : Finset (IdxO N M)),
        (if l = barO i then (if posE (barO k) < posE i then
          ThFE lam i (barO k) (ThFE lam (barO k) j vac) else 0) else 0)
        = (if posE (barO k) < posE i then
          ThFE lam i (barO k) (ThFE lam (barO k) j vac) else 0) := by
      intro k _
      rw [Finset.sum_eq_single (barO i) (fun l _ hl => ite_neg' hl _ _)
        (fun h => absurd (barO_mem_SeE hi) h), ite_pos' rfl]
    rw [Finset.sum_congr rfl e, Finset.sum_filter]
    refine Finset.sum_equiv (Function.Involutive.toPerm barO barO_barO) (fun k => ?_)
      (fun k _ => rfl)
    constructor
    · exact fun h => barO_mem_SeE h
    · intro h
      have h' : barO k ∈ (SeE : Finset (IdxO N M)) := h
      have := barO_mem_SeE h'
      rwa [barO_barO] at this
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => key k hk l hl]
  simp only [← Finset.smul_sum, Finset.sum_add_distrib]
  rw [h1, h2, ← two_smul K, smul_smul, smul_smul]
  norm_num

/-- **(T2)**: `CasE SdE` on `ThFE i j vac`. -/
theorem CasE_SdE_vac' (lam : Idx N M → K) {i j : IdxO N M}
    (hi : i ∈ (SeE : Finset (IdxO N M))) (hj : j ∈ (SdE : Finset (IdxO N M))) :
    CasE lam SdE (ThFE lam i j vac) = cglE lam j • ThFE lam i j vac
      + (-2 : K) • ∑ k ∈ (SdE : Finset (IdxO N M)).filter (fun k => posE j < posE k),
          ThFE lam k j (ThFE lam i k vac) := by
  classical
  rw [CasE_apply lam SdE (ThFE lam i j vac) (vv lam i j) (fun a => ThFE_diag_vac lam i j a),
    HvalE_SdE_vv lam hi]
  congr 1
  have inner : ∀ k ∈ (SdE : Finset (IdxO N M)),
      ∑ l ∈ (SdE : Finset (IdxO N M)), (if posE l < posE k then
          sgp K l • ThFE lam k l (ThFE lam l k (ThFE lam i j vac)) else 0)
      = -(if posE j < posE k then ThFE lam k j (ThFE lam i k vac) else 0) := by
    intro k hk
    have c1 : ¬ k = i := fun e => SeE_ne_SdE hi hk e.symm
    have c3 : ¬ barO k = j := SdE_ne_barO_SdE hk hj
    rw [Finset.sum_eq_single j]
    · split_ifs with hlt
      · have c2 : ¬ barO j = i := fun e => by
          have := barO_mem_SeE hi
          rw [← e, barO_barO] at this
          exact SeE_ne_SdE this hj rfl
        have hs : sg K (pvV j k) (pvV i j) = 1 := by
          rw [pvV_SdE hj hk]
          rfl
        rw [ThFE_raise_vac lam (SdE_ne_none hj) (SdE_ne_none hk) hlt i j, ite_neg' c1,
          ite_neg' c2, ite_pos' rfl, ite_neg' c3, hs, one_smul, add_zero, add_zero, zero_sub,
          map_neg, smul_neg, sgp_SdE hj, one_smul]
      · rw [neg_zero]
    · intro l hl hne
      have c2 : ¬ barO l = i := fun e => by
        have := barO_mem_SeE hi
        rw [← e, barO_barO] at this
        exact SeE_ne_SdE this hl rfl
      split_ifs with hlt
      · rw [ThFE_raise_vac lam (SdE_ne_none hl) (SdE_ne_none hk) hlt i j, ite_neg' c1,
          ite_neg' c2, ite_neg' hne, ite_neg' c3, add_zero, smul_zero, sub_zero, map_zero,
          smul_zero]
      · rfl
    · intro h
      exact absurd hj h
  rw [Finset.sum_congr rfl inner, Finset.sum_neg_distrib, Finset.sum_filter, smul_neg,
    ← neg_smul]

end OddSingularVector
