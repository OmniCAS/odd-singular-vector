/-
The Casimir operators of `gl(N)` and of `so` on the odd lowering root vectors.

`Sd` and `Se` are the sets of indices of `δ`-degree `1` and `0`. For `i ∈ Se` and `j ∈ Sd` the
vector `ThF i j vac` is an odd lowering root vector applied to the vacuum.

* `ThF_raise_vac`: a raising operator `ThF l k` (`l` before `k`) on `ThF i j vac`.
* `ThF_diag_vac`: the diagonal operators act on `ThF i j vac` by the scalars `vv lam i j`.
* `Cas_Sd_vac`, `Cas_Se_vac`: `Cas Sd` (resp. `Cas Se`) maps `ThF i j vac` to a multiple of itself
  plus lowering operators of `gl(N)` (resp. `so`) applied to the vectors `ThF i k vac` with `k`
  after `j` (resp. `ThF l j vac` with `l` before `i`).
-/
import OddSingularVector.OSP.Reduce
import OddSingularVector.OSP.OddLast

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Sums against the matrix `FM (E_{l,k})` -/

theorem sum_FM_left {A : Type*} [AddCommGroup A] [Module K A] (l k i : IdxO N M)
    (F : IdxO N M → A) :
    ∑ k', FM K (Matrix.single l k (1 : K)) k' i • F k'
      = (if k = i then F l else 0)
        + (if barO l = i then (-thO K (barO k) (barO l)) • F (barO k) else 0) := by
  classical
  have e : ∀ k' : IdxO N M, FM K (Matrix.single l k (1 : K)) k' i • F k'
      = (if k' = l then (if k = i then F k' else 0) else 0)
        + (if k' = barO k then
            (if barO l = i then (-thO K (barO k) (barO l)) • F k' else 0) else 0) := by
    intro k'
    rw [FM_single_apply, add_smul]
    congr 1
    · by_cases h1 : l = k' ∧ k = i
      · rw [ite_pos' h1, ite_pos' h1.1.symm, ite_pos' h1.2, one_smul]
      · rw [ite_neg' h1, zero_smul]
        by_cases h2 : k' = l
        · rw [ite_pos' h2, ite_neg' (fun h3 => h1 ⟨h2.symm, h3⟩)]
        · rw [ite_neg' h2]
    · by_cases h1 : barO k = k' ∧ barO l = i
      · rw [ite_pos' h1, ite_pos' h1.1.symm, ite_pos' h1.2, mul_one]
      · rw [ite_neg' h1, mul_zero, zero_smul]
        by_cases h2 : k' = barO k
        · rw [ite_pos' h2, ite_neg' (fun h3 => h1 ⟨h2.symm, h3⟩)]
        · rw [ite_neg' h2]
  rw [Finset.sum_congr rfl fun k' _ => e k', Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ l, Finset.sum_ite_eq' Finset.univ (barO k),
    ite_pos' (Finset.mem_univ _), ite_pos' (Finset.mem_univ _)]

theorem sum_FM_right {A : Type*} [AddCommGroup A] [Module K A] (l k j : IdxO N M)
    (F : IdxO N M → A) :
    ∑ k', FM K (Matrix.single l k (1 : K)) j k' • F k'
      = (if l = j then F k else 0)
        + (if barO k = j then (-thO K (barO k) (barO l)) • F (barO l) else 0) := by
  classical
  have e : ∀ k' : IdxO N M, FM K (Matrix.single l k (1 : K)) j k' • F k'
      = (if k' = k then (if l = j then F k' else 0) else 0)
        + (if k' = barO l then
            (if barO k = j then (-thO K (barO k) (barO l)) • F k' else 0) else 0) := by
    intro k'
    rw [FM_single_apply, add_smul]
    congr 1
    · by_cases h1 : l = j ∧ k = k'
      · rw [ite_pos' h1, ite_pos' h1.2.symm, ite_pos' h1.1, one_smul]
      · rw [ite_neg' h1, zero_smul]
        by_cases h2 : k' = k
        · rw [ite_pos' h2, ite_neg' (fun h3 => h1 ⟨h3, h2.symm⟩)]
        · rw [ite_neg' h2]
    · by_cases h1 : barO k = j ∧ barO l = k'
      · rw [ite_pos' h1, ite_pos' h1.2.symm, ite_pos' h1.1, mul_one]
      · rw [ite_neg' h1, mul_zero, zero_smul]
        by_cases h2 : k' = barO l
        · rw [ite_pos' h2, ite_neg' (fun h3 => h1 ⟨h3, h2.symm⟩)]
        · rw [ite_neg' h2]
  rw [Finset.sum_congr rfl fun k' _ => e k', Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ k, Finset.sum_ite_eq' Finset.univ (barO l),
    ite_pos' (Finset.mem_univ _), ite_pos' (Finset.mem_univ _)]

/-! ### Brackets of the operators `ThF` -/

/-- The super bracket of two operators `ThF`. -/
theorem ThF_bracket (lam : Idx N M → K) (l k i j : IdxO N M) :
    ThF lam l k * ThF lam i j - sg K (pvV l k) (pvV i j) • (ThF lam i j * ThF lam l k)
      = ((if k = i then ThF lam l j else 0)
          + (if barO l = i then (-thO K (barO k) (barO l)) • ThF lam (barO k) j else 0))
        - sg K (pvV l k) (pvV i j)
          • ((if l = j then ThF lam i k else 0)
            + (if barO k = j then (-thO K (barO k) (barO l)) • ThF lam i (barO l) else 0)) := by
  have h := Theta_ThF lam (pvV l k) (FM K (Matrix.single l k (1 : K))) (FM_single_parity l k)
    (starM_FM _) i j
  rw [sum_FM_left l k i (fun k' => ThF lam k' j),
    sum_FM_right l k j (fun k' => ThF lam i k')] at h
  exact h

/-- A raising operator on an operator `ThF` applied to the vacuum. -/
theorem ThF_raise_vac (lam : Idx N M → K) {l k : IdxO N M}
    (hlt : (posV l : Idx (DV N M) 0) < posV k) (i j : IdxO N M) :
    ThF lam l k (ThF lam i j vac)
      = ((if k = i then ThF lam l j vac else 0)
          + (if barO l = i then (-thO K (barO k) (barO l)) • ThF lam (barO k) j vac else 0))
        - sg K (pvV l k) (pvV i j)
          • ((if l = j then ThF lam i k vac else 0)
            + (if barO k = j then
                (-thO K (barO k) (barO l)) • ThF lam i (barO l) vac else 0)) := by
  have h := congrArg (fun T : Op K (DV N M) 0 => T vac) (ThF_bracket lam l k i j)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    LinearMap.add_apply] at h
  rw [ThF_vac_of_lt lam hlt, map_zero, smul_zero, sub_zero] at h
  rw [h]
  congr 1
  · congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  · congr 1
    congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp

/-- The eigenvalues of the diagonal operators on `ThF i j vac`. -/
def vv (lam : Idx N M → K) (i j a : IdxO N M) : K :=
  hatv lam a + (if a = i then 1 else 0) - (if barO a = i then 1 else 0)
    - (if a = j then 1 else 0) + (if barO a = j then 1 else 0)

theorem ThF_diag_vac (lam : Idx N M → K) (i j a : IdxO N M) :
    ThF lam a a (ThF lam i j vac) = vv lam i j a • ThF lam i j vac := by
  have h := congrArg (fun T : Op K (DV N M) 0 => T vac) (ThF_bracket lam a a i j)
  have hp : pvV a a = false := by
    rw [pvV_eq]
    simp
  have hs : sg K (pvV a a) (pvV i j) = 1 := by
    rw [hp]
    rfl
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    LinearMap.add_apply] at h
  rw [hs, one_smul, one_smul,
    ThF_diag_of_weight true lam lam vac (Theta_Tdiag_vac true lam) a, map_smul, thO_bar_eq,
    thO_self] at h
  have t1 : (if a = i then ThF lam a j else 0) vac
      = (if a = i then (1 : K) else 0) • ThF lam i j vac := by
    by_cases h1 : a = i
    · rw [ite_pos' h1, ite_pos' h1, one_smul, h1]
    · rw [ite_neg' h1, ite_neg' h1, zero_smul, LinearMap.zero_apply]
  have t2 : (if barO a = i then (-1 : K) • ThF lam (barO a) j else 0) vac
      = (-(if barO a = i then (1 : K) else 0)) • ThF lam i j vac := by
    by_cases h1 : barO a = i
    · rw [ite_pos' h1, ite_pos' h1, LinearMap.smul_apply, h1]
    · rw [ite_neg' h1, ite_neg' h1, neg_zero, zero_smul, LinearMap.zero_apply]
  have t3 : (if a = j then ThF lam i a else 0) vac
      = (if a = j then (1 : K) else 0) • ThF lam i j vac := by
    by_cases h1 : a = j
    · rw [ite_pos' h1, ite_pos' h1, one_smul, h1]
    · rw [ite_neg' h1, ite_neg' h1, zero_smul, LinearMap.zero_apply]
  have t4 : (if barO a = j then (-1 : K) • ThF lam i (barO a) else 0) vac
      = (-(if barO a = j then (1 : K) else 0)) • ThF lam i j vac := by
    by_cases h1 : barO a = j
    · rw [ite_pos' h1, ite_pos' h1, LinearMap.smul_apply, h1]
    · rw [ite_neg' h1, ite_neg' h1, neg_zero, zero_smul, LinearMap.zero_apply]
  rw [t1, t2, t3, t4] at h
  have e : ThF lam a a (ThF lam i j vac)
      = hatv lam a • ThF lam i j vac
        + ((if a = i then (1 : K) else 0) • ThF lam i j vac
            + (-(if barO a = i then (1 : K) else 0)) • ThF lam i j vac
          - ((if a = j then (1 : K) else 0) • ThF lam i j vac
            + (-(if barO a = j then (1 : K) else 0)) • ThF lam i j vac)) := by
    rw [← h]
    abel
  rw [e]
  unfold vv
  module

/-! ### The two blocks of indices -/

/-- The indices of `δ`-degree `1`. -/
def Sd : Finset (IdxO N M) := Finset.univ.filter (fun i => dO i = 1)

/-- The indices of `δ`-degree `0`. -/
def Se (odd : Bool) : Finset (IdxO N M) := (Sall odd).filter (fun i => dO i = 0)

theorem mem_Sd {i : IdxO N M} : i ∈ (Sd : Finset (IdxO N M)) ↔ dO i = 1 := by
  unfold Sd
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem mem_Se {odd : Bool} {i : IdxO N M} : i ∈ Se odd ↔ i ∈ Sall odd ∧ dO i = 0 := by
  unfold Se
  rw [Finset.mem_filter]

theorem pO_eq_of_dO_eq {l k : IdxO N M} (h : dO l = dO k) : pO l = pO k := by
  have hl := pO_iff_dO l
  have hk := pO_iff_dO k
  rw [h] at hl
  cases hpl : pO l <;> cases hpk : pO k <;> simp_all

theorem pvV_of_dO_eq {l k : IdxO N M} (h : dO l = dO k) : pvV l k = false := by
  rw [pvV_eq, pO_eq_of_dO_eq h]
  simp

/-! ### The Casimir operators on the odd lowering root vectors -/

/-- `Cas Sd` on `ThF i j vac`. -/
theorem Cas_Sd_vac (lam : Idx N M → K) {i j : IdxO N M} (hi : dO i = 0) (hj : dO j = 1) :
    Cas lam Sd (ThF lam i j vac) = Hval Sd (vv lam i j) • ThF lam i j vac
      - (2 : K) • ∑ k ∈ (Sd : Finset (IdxO N M)),
          (if (posV j : Idx (DV N M) 0) < posV k then
            sgp K j • ThF lam k j (ThF lam i k vac) else 0) := by
  classical
  rw [Cas_apply lam Sd (ThF lam i j vac) (vv lam i j) (fun a => ThF_diag_vac lam i j a)]
  have inner : ∀ k ∈ (Sd : Finset (IdxO N M)),
      ∑ l ∈ (Sd : Finset (IdxO N M)), (if (posV l : Idx (DV N M) 0) < posV k then
          sgp K l • ThF lam k l (ThF lam l k (ThF lam i j vac)) else 0)
      = -(if (posV j : Idx (DV N M) 0) < posV k then
          sgp K j • ThF lam k j (ThF lam i k vac) else 0) := by
    intro k hk
    have hkd := mem_Sd.mp hk
    have c1 : ¬ k = i := fun e => by
      rw [e] at hkd
      omega
    have c3 : ¬ barO k = j := fun e => by
      have := dO_bar k
      rw [e] at this
      omega
    rw [Finset.sum_eq_single j]
    · split_ifs with hlt
      · have c2 : ¬ barO j = i := fun e => by
          have := dO_bar j
          rw [e] at this
          omega
        have hs : sg K (pvV j k) (pvV i j) = 1 := by
          rw [pvV_of_dO_eq (hj.trans hkd.symm)]
          rfl
        rw [ThF_raise_vac lam hlt i j, ite_neg' c1, ite_neg' c2, ite_pos' rfl, ite_neg' c3, hs,
          one_smul, add_zero, add_zero, zero_sub, map_neg, smul_neg]
      · rw [neg_zero]
    · intro l hl hne
      have hld := mem_Sd.mp hl
      have c2 : ¬ barO l = i := fun e => by
        have := dO_bar l
        rw [e] at this
        omega
      split_ifs with hlt
      · rw [ThF_raise_vac lam hlt i j, ite_neg' c1, ite_neg' c2, ite_neg' hne, ite_neg' c3,
          add_zero, smul_zero, sub_zero, map_zero, smul_zero]
      · rfl
    · intro h
      exact absurd (mem_Sd.mpr hj) h
  rw [Finset.sum_congr rfl inner, Finset.sum_neg_distrib, smul_neg, sub_eq_add_neg]

/-- `Cas Se` on `ThF i j vac`. -/
theorem Cas_Se_vac (odd : Bool) (lam : Idx N M → K) {i j : IdxO N M} (hj : dO j = 1) :
    Cas lam (Se odd) (ThF lam i j vac) = Hval (Se odd) (vv lam i j) • ThF lam i j vac
      + (2 : K) • ∑ k ∈ Se odd, ∑ l ∈ Se odd, (if (posV l : Idx (DV N M) 0) < posV k then
          sgp K l • ThF lam k l ((if k = i then ThF lam l j vac else 0)
            + (if barO l = i then
                (-thO K (barO k) (barO l)) • ThF lam (barO k) j vac else 0)) else 0) := by
  classical
  rw [Cas_apply lam (Se odd) (ThF lam i j vac) (vv lam i j) (fun a => ThF_diag_vac lam i j a)]
  congr 2
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
  have hkd := (mem_Se.mp hk).2
  have hld := (mem_Se.mp hl).2
  have c3 : ¬ l = j := fun e => by
    rw [e] at hld
    omega
  have c4 : ¬ barO k = j := fun e => by
    have := dO_bar k
    rw [e] at this
    omega
  by_cases hlt : (posV l : Idx (DV N M) 0) < posV k
  · rw [ite_pos' hlt, ite_pos' hlt, ThF_raise_vac lam hlt i j, ite_neg' c3, ite_neg' c4,
      add_zero, smul_zero, sub_zero]
  · rw [ite_neg' hlt, ite_neg' hlt]

/-! ### The spans of the vectors `u · ThF i j vac` -/

/-- The span of the vectors `u · ThF i j vac`, with `u` in the image of `Qu` and `(i, j)` a
position of the block `Se × Sd` satisfying `T`. -/
noncomputable def OLT (odd : Bool) (lam : Idx N M → K) (T : IdxO N M → IdxO N M → Prop) :
    Submodule K (Fock K (DV N M) 0) :=
  Submodule.span K {u | ∃ (i j : IdxO N M) (p : MvPolynomial (LE odd N M) K),
    i ∈ Se odd ∧ j ∈ (Sd : Finset (IdxO N M)) ∧ T i j ∧
      u = repO odd lam (Qu K odd p) (ThF lam i j vac)}

theorem OLT_mono (odd : Bool) (lam : Idx N M → K) {T T' : IdxO N M → IdxO N M → Prop}
    (h : ∀ i j, T i j → T' i j) : OLT odd lam T ≤ OLT odd lam T' := by
  refine Submodule.span_mono ?_
  rintro u ⟨i, j, p, hi, hj, hT, rfl⟩
  exact ⟨i, j, p, hi, hj, h i j hT, rfl⟩

theorem Qu_one (odd : Bool) : Qu K odd (1 : MvPolynomial (LE odd N M) K) = 1 := by
  have h : (1 : MvPolynomial (LE odd N M) K) = MvPolynomial.monomial 0 1 := rfl
  rw [h, Qu_monomial]
  have hc : cword odd (0 : LE odd N M →₀ ℕ) = [] := by
    unfold cword
    rw [map_zero, Multiset.toList_zero, List.map_nil]
  rw [hc, gprod_nil]

theorem ThF_vac_mem_OLT (odd : Bool) (lam : Idx N M → K) {T : IdxO N M → IdxO N M → Prop}
    {i j : IdxO N M} (hi : i ∈ Se odd) (hj : j ∈ (Sd : Finset (IdxO N M))) (hT : T i j) :
    ThF lam i j vac ∈ OLT odd lam T := by
  refine Submodule.subset_span ⟨i, j, 1, hi, hj, hT, ?_⟩
  rw [Qu_one, map_one, Module.End.one_apply]

theorem Qu_mem_Wd (odd : Bool) (p : MvPolynomial (LE odd N M) K) :
    Qu K odd p ∈ Wd K odd {h | IsLE odd h} p.totalDegree := by
  classical
  have e : Qu K odd p = ∑ e ∈ p.support, p.coeff e • Qu K odd (MvPolynomial.monomial e 1) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mono_smul, map_smul]
  rw [e]
  refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
  rw [Qu_monomial]
  refine Submodule.subset_span ⟨cword odd e, cword_mem odd e, ?_, rfl⟩
  rw [cword_length]
  exact MvPolynomial.le_totalDegree he

theorem gen_mul_Qu [CharZero K] (odd : Bool) {h : Gen N M} (hh : IsLE odd h)
    (p : MvPolynomial (LE odd N M) K) :
    ∃ p' : MvPolynomial (LE odd N M) K, gen K odd h * Qu K odd p = Qu K odd p' := by
  have h1 := gen_mul_Wd (K := K) odd {h | IsLE odd h} hh _ (Qu_mem_Wd odd p)
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at h1
  exact Wd_form odd h1

/-- The spans are stable under the even lowering generators of `g_0`. -/
theorem OLT_LE [CharZero K] (odd : Bool) (lam : Idx N M → K)
    {T : IdxO N M → IdxO N M → Prop} {h : Gen N M} (hh : IsLE odd h)
    {u : Fock K (DV N M) 0} (hu : u ∈ OLT odd lam T) :
    Theta lam (mat K odd h) u ∈ OLT odd lam T := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, j, p, hi, hj, hT, rfl⟩ := hu
    obtain ⟨p', hp'⟩ := gen_mul_Qu odd hh p
    refine Submodule.subset_span ⟨i, j, p', hi, hj, hT, ?_⟩
    rw [← hp', map_mul, repO_gen, Module.End.mul_apply]
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

theorem FM_single_low {k l : IdxO N M} (h : (posV l : Idx (DV N M) 0) < posV k) :
    LowM (FM K (Matrix.single k l (1 : K))) := by
  intro a b hne
  rw [FM_single_apply] at hne
  by_cases h1 : k = a ∧ l = b
  · obtain ⟨rfl, rfl⟩ := h1
    exact h
  · by_cases h2 : barO l = a ∧ barO k = b
    · obtain ⟨rfl, rfl⟩ := h2
      exact (posV_bar_lt k l).mpr h
    · rw [ite_neg' h1, ite_neg' h2, mul_zero, add_zero] at hne
      exact absurd rfl hne

/-- A lowering operator of `g_0` is a combination of the even lowering generators. -/
theorem ThF_low_expand [CharZero K] (odd : Bool) (lam : Idx N M → K) {k l : IdxO N M}
    (hlt : (posV l : Idx (DV N M) 0) < posV k) (hd : dO k = dO l)
    (hz : odd = false → k ≠ none ∧ l ≠ none) :
    ThF lam k l = ∑ h : LE odd N M,
      FM K (Matrix.single k l (1 : K)) (leadI h.1).1 (leadI h.1).2
        • Theta lam (mat K odd h.1) := by
  have hD : DegM 0 (FM K (Matrix.single k l (1 : K))) := by
    have := degM_FM_single (K := K) k l
    rwa [hd, sub_self] at this
  have e := expand_LE odd (FM K (Matrix.single k l (1 : K))) (starM_FM _) (FM_single_low hlt) hD
    (fun ho a => FM_single_none (hz ho).1 (hz ho).2 a)
  unfold ThF
  conv_lhs => rw [e]
  rw [map_sum]
  exact Finset.sum_congr rfl fun h _ => map_smul _ _ _

/-- The spans are stable under the lowering operators of `g_0`. -/
theorem OLT_low [CharZero K] (odd : Bool) (lam : Idx N M → K)
    {T : IdxO N M → IdxO N M → Prop} {k l : IdxO N M}
    (hlt : (posV l : Idx (DV N M) 0) < posV k) (hd : dO k = dO l)
    (hz : odd = false → k ≠ none ∧ l ≠ none) {u : Fock K (DV N M) 0}
    (hu : u ∈ OLT odd lam T) : ThF lam k l u ∈ OLT odd lam T := by
  rw [ThF_low_expand odd lam hlt hd hz, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun h _ => ?_
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (OLT_LE odd lam h.2 hu)

theorem Se_ne_none {odd : Bool} {k : IdxO N M} (hk : k ∈ Se odd) : odd = false → k ≠ none :=
  (mem_Sall_iff odd k).mp (mem_Se.mp hk).1

theorem Sd_ne_none {k : IdxO N M} (hk : k ∈ (Sd : Finset (IdxO N M))) : k ≠ none := by
  intro e
  have := mem_Sd.mp hk
  rw [e, dO_n] at this
  omega

theorem barO_mem_Se {odd : Bool} {k : IdxO N M} (hk : k ∈ Se odd) : barO k ∈ Se odd := by
  rw [mem_Se] at hk ⊢
  refine ⟨barO_mem_Sall hk.1, ?_⟩
  rw [dO_bar, hk.2, neg_zero]

/-! ### The chains -/

/-- `Cas Sd - c` maps `ThF i j vac` into the span of the columns after `j`. -/
theorem chain_gl [CharZero K] (odd : Bool) (lam : Idx N M → K) {i j : IdxO N M}
    (hi : i ∈ Se odd) (hj : j ∈ (Sd : Finset (IdxO N M))) :
    Cas lam Sd (ThF lam i j vac) - Hval Sd (vv lam i j) • ThF lam i j vac
      ∈ OLT odd lam (fun i' j' => i' = i ∧ (posV j : Idx (DV N M) 0) < posV j') := by
  rw [Cas_Sd_vac lam (mem_Se.mp hi).2 (mem_Sd.mp hj), sub_sub_cancel_left]
  refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk => ?_))
  split_ifs with hlt
  · refine Submodule.smul_mem _ _ ?_
    refine OLT_low odd lam hlt ((mem_Sd.mp hk).trans (mem_Sd.mp hj).symm)
      (fun _ => ⟨Sd_ne_none hk, Sd_ne_none hj⟩) ?_
    exact ThF_vac_mem_OLT odd lam hi hk ⟨rfl, hlt⟩
  · exact Submodule.zero_mem _

/-- `Cas Se - c` maps `ThF i j vac` into the span of the rows before `i`. -/
theorem chain_so [CharZero K] (odd : Bool) (lam : Idx N M → K) {i j : IdxO N M}
    (hj : j ∈ (Sd : Finset (IdxO N M))) :
    Cas lam (Se odd) (ThF lam i j vac) - Hval (Se odd) (vv lam i j) • ThF lam i j vac
      ∈ OLT odd lam (fun i' j' => (posV i' : Idx (DV N M) 0) < posV i ∧ j' = j) := by
  rw [Cas_Se_vac odd lam (mem_Sd.mp hj), add_sub_cancel_left]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk =>
    Submodule.sum_mem _ fun l hl => ?_)
  by_cases hlt : (posV l : Idx (DV N M) 0) < posV k
  · rw [ite_pos' hlt]
    refine Submodule.smul_mem _ _ ?_
    refine OLT_low odd lam hlt ((mem_Se.mp hk).2.trans (mem_Se.mp hl).2.symm)
      (fun ho => ⟨Se_ne_none hk ho, Se_ne_none hl ho⟩) ?_
    refine Submodule.add_mem _ ?_ ?_
    · by_cases hki : k = i
      · rw [ite_pos' hki]
        exact ThF_vac_mem_OLT odd lam hl hj ⟨by rw [← hki]; exact hlt, rfl⟩
      · rw [ite_neg' hki]
        exact Submodule.zero_mem _
    · by_cases hli : barO l = i
      · rw [ite_pos' hli]
        refine Submodule.smul_mem _ _ (ThF_vac_mem_OLT odd lam (barO_mem_Se hk) hj ⟨?_, rfl⟩)
        rw [← hli]
        exact (posV_bar_lt k l).mpr hlt
      · rw [ite_neg' hli]
        exact Submodule.zero_mem _
  · rw [ite_neg' hlt]
    exact Submodule.zero_mem _

end OddSingularVector
