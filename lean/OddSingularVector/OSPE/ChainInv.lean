/-
The Casimir candidate `WE` of the Borel subalgebra (II) is annihilated by the positive part of
`g_0 = gl(M) ⊕ sp(2N)`, for every weight `λ`.

A raising operator `F_{j,i}` of `g_0` commutes with the two Casimir operators of `g_0`. For `j, i` in
the inner block it maps `F_{i₀,(0,e)} vac` into the span of the `F_{k,(0,e)} vac` with `k` before
`i₀`, which the product of the factors of `CasE SeE` kills (Cayley–Hamilton for the triangular
system (T1), `aeval_prod_mul_apply_eq_zero`); for `j, i` outer it maps it into the span of the
`F_{i₀,(0,k)} vac` with `k` after `e`, which the product of the factors of `CasE SdE` kills.
-/
import OddSingularVector.OSPE.ChainExp

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### A strictly upper triangular matrix on `F_{i,j} vac` -/

/-- A strictly upper triangular matrix kills the vacuum. -/
theorem ThetaE_vac_of_up (lam : Idx N M → K) {X : Matrix (IdxO N M) (IdxO N M) K}
    (hup : ∀ a b, X a b ≠ 0 → posE a < posE b) : ThetaE lam X vac = 0 := by
  rw [ThetaE_up_vac lam (fun a b h => le_of_lt (hup a b h))]
  have : chiEE lam X = 0 := by
    unfold chiEE
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : X k k = 0 := by
      by_contra hne
      exact lt_irrefl _ (hup k k hne)
    rw [hk, zero_mul]
  rw [this, zero_smul]

/-- The operator of an upper triangular matrix of `osp` on `F_{i,j} vac`. -/
theorem ThetaE_ThFE_vac (lam : Idx N M → K) {q : Bool} {X : Matrix (IdxO N M) (IdxO N M) K}
    (hq : ∀ a b, X a b ≠ 0 → pvV a b = q) (hs : starM K X = -X)
    (hup : ∀ a b, X a b ≠ 0 → posE a < posE b) (i j : IdxO N M) :
    ThetaE lam X (ThFE lam i j vac)
      = ∑ k, X k i • ThFE lam k j vac - sg K q (pvV i j) • ∑ k, X j k • ThFE lam i k vac := by
  have h := congrArg (fun T : Op K (DVE N M) 0 => T vac) (ThetaE_ThFE lam q X hq hs i j)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    LinearMap.sum_apply] at h
  rw [ThetaE_vac_of_up lam hup, map_zero, smul_zero, sub_zero] at h
  rw [h]

/-! ### Cayley–Hamilton for the two blocks -/

theorem aeval_PspE_kill (lam : Idx N M → K) {i₀ k j : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) (hk : k ∈ (SeE : Finset (IdxO N M)))
    (hj : j ∈ (SdE : Finset (IdxO N M))) (hlt : posE k < posE i₀) :
    Polynomial.aeval (CasE lam SeE) (PspE lam i₀) (ThFE lam k j vac) = 0 := by
  classical
  have hcomm : ∀ n ∈ SeNE N M, ∀ l ∈ SeNE N M,
      Commute (ThFE lam (atE n) (atE l)) (CasE lam SeE) := fun n hn l hl =>
    commute_inner_CasE_SeE lam (atE_mem_SeE hn) (atE_mem_SeE hl)
  have hT : ∀ n ∈ SeNE N M, CasE lam SeE (ThFE lam (atE n) j vac)
      = cspE lam (atE n) • ThFE lam (atE n) j vac
        + (-4 : K) • ∑ l ∈ (SeNE N M).filter (· < n),
            ThFE lam (atE n) (atE l) (ThFE lam (atE l) j vac) := by
    intro n hn
    rw [CasE_SeE_vac' lam (atE_mem_SeE hn) hj,
      sum_SeE_filter (fun l => ThFE lam (atE n) l (ThFE lam l j vac)), posE_atE_SeN hn]
  have hkill := aeval_prod_mul_apply_eq_zero (SeNE N M) (fun n => cspE lam (atE n)) (-4)
    (CasE lam SeE) (fun n l => ThFE lam (atE n) (atE l)) (fun n => ThFE lam (atE n) j vac)
    hcomm hT (posE k) (posE_mem_SeN hk)
  have hmem : posE k ∈ (SeNE N M).filter (· < posE i₀) :=
    Finset.mem_filter.mpr ⟨posE_mem_SeN hk, hlt⟩
  unfold PspE
  rw [rowsE_eq hi, prod_filter_lt_split (SeNE N M)
    (fun x => Polynomial.X - Polynomial.C (cspE lam (atE x))) hmem, map_mul,
    Module.End.mul_apply]
  rw [atE_posE] at hkill ⊢
  rw [hkill, map_zero]

theorem aeval_PglE_kill (lam : Idx N M → K) {i : IdxO N M} {e k : Idx N M}
    (hi : i ∈ (SeE : Finset (IdxO N M))) (he : N ≤ (e : ℕ)) (hk : N ≤ (k : ℕ)) (hlt : e < k) :
    Polynomial.aeval (CasE lam SdE) (PglE lam e) (ThFE lam i (some (false, k)) vac) = 0 := by
  classical
  have hmem : ∀ k ∈ SdIE N M, (some (false, k) : IdxO N M) ∈ (SdE : Finset (IdxO N M)) :=
    fun k hk => fe_mem_SdE (Finset.mem_filter.mp hk).2
  have hcomm : ∀ k ∈ SdIE N M, ∀ k' ∈ SdIE N M,
      Commute (ThFE lam (some (false, k')) (some (false, k))) (CasE lam SdE) :=
    fun k hk k' hk' => commute_outer_CasE_SdE lam (hmem k' hk') (hmem k hk)
  have hT : ∀ k ∈ SdIE N M, CasE lam SdE (ThFE lam i (some (false, k)) vac)
      = cglE lam (some (false, k)) • ThFE lam i (some (false, k)) vac
        + (-2 : K) • ∑ k' ∈ (SdIE N M).filter (k < ·),
            ThFE lam (some (false, k')) (some (false, k)) (ThFE lam i (some (false, k')) vac) := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    rw [CasE_SdE_vac' lam hi (hmem k hk),
      sum_SdE_filter (fun k' => ThFE lam k' (some (false, k)) (ThFE lam i k' vac)) hk',
      colsE_eq hk']
  have hkill := aeval_prod_mul_apply_eq_zero (ι := (Idx N M)ᵒᵈ) (SdIE N M)
    (fun k => cglE lam (some (false, k))) (-2) (CasE lam SdE)
    (fun k k' => ThFE lam (some (false, k')) (some (false, k)))
    (fun k => ThFE lam i (some (false, k)) vac) hcomm hT k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  have hmem' : (OrderDual.toDual k) ∈ (SdIE N M).filter (· < OrderDual.toDual e) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, hlt⟩
  have split := prod_filter_lt_split (ι := (Idx N M)ᵒᵈ) (SdIE N M)
    (fun x => Polynomial.X - Polynomial.C (cglE lam (some (false, x)))) hmem'
  unfold PglE
  rw [colsE_eq he]
  have e1 : (∏ x ∈ (SdIE N M).filter (e < ·),
      (Polynomial.X - Polynomial.C (cglE lam (some (false, x)))))
      = ∏ x ∈ (SdIE N M).filter (· < OrderDual.toDual e),
          (Polynomial.X - Polynomial.C (cglE lam (some (false, x)))) := rfl
  rw [e1, split, map_mul, Module.End.mul_apply]
  have e2 : Polynomial.aeval (CasE lam SdE)
      ((∏ x ∈ (SdIE N M).filter (· < OrderDual.toDual k),
          (Polynomial.X - Polynomial.C (cglE lam (some (false, x)))))
        * (Polynomial.X - Polynomial.C (cglE lam (some (false, OrderDual.toDual k)))))
        (ThFE lam i (some (false, k)) vac) = 0 := hkill
  rw [e2, map_zero]

/-! ### The invariance -/

theorem ThetaE_comm_CasE_of_block (lam : Idx N M → K) (S : Finset (IdxO N M)) {q : Bool}
    {X : Matrix (IdxO N M) (IdxO N M) K} (hq : ∀ a b, X a b ≠ 0 → pvV a b = q)
    (hs : starM K X = -X) (hS : ∀ a b, X a b ≠ 0 → (a ∈ S ↔ b ∈ S)) (P : Polynomial K) :
    Commute (ThetaE lam X) (Polynomial.aeval (CasE lam S) P) :=
  commute_aeval_right (CasE_comm lam S q X hq hs hS) P

/-- **An upper triangular matrix of `sp(2N)` kills the candidate.** -/
theorem ThetaE_WE_inner (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {e : Idx N M} (he : N ≤ (e : ℕ)) {q : Bool}
    {X : Matrix (IdxO N M) (IdxO N M) K} (hq : ∀ a b, X a b ≠ 0 → pvV a b = q)
    (hs : starM K X = -X) (hup : ∀ a b, X a b ≠ 0 → posE a < posE b)
    (hin : ∀ a b, X a b ≠ 0 → a ∈ (SeE : Finset (IdxO N M)) ∧ b ∈ (SeE : Finset (IdxO N M))) :
    ThetaE lam X (WE lam i₀ e) = 0 := by
  have hS1 : ∀ a b, X a b ≠ 0 → (a ∈ (SeE : Finset (IdxO N M)) ↔ b ∈ SeE) := fun a b h =>
    iff_of_true (hin a b h).1 (hin a b h).2
  have hS2 : ∀ a b, X a b ≠ 0 → (a ∈ (SdE : Finset (IdxO N M)) ↔ b ∈ SdE) := fun a b h =>
    iff_of_false (not_mem_SdE_of_SeE (hin a b h).1) (not_mem_SdE_of_SeE (hin a b h).2)
  unfold WE
  rw [← Module.End.mul_apply, (ThetaE_comm_CasE_of_block lam SdE hq hs hS2 _).eq,
    Module.End.mul_apply, ← Module.End.mul_apply (ThetaE lam X),
    (ThetaE_comm_CasE_of_block lam SeE hq hs hS1 _).eq, Module.End.mul_apply,
    ThetaE_ThFE_vac lam hq hs hup]
  have hz : ∑ k, X (some (false, e)) k • ThFE lam i₀ k vac = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hx : X (some (false, e)) k = 0
    · rw [hx, zero_smul]
    · exact absurd (hin _ _ hx).1 (not_mem_SeE_of_SdE (fe_mem_SdE he))
  rw [hz, smul_zero, sub_zero, map_sum]
  have hz' : ∀ k, Polynomial.aeval (CasE lam SeE) (PspE lam i₀)
      (X k i₀ • ThFE lam k (some (false, e)) vac) = 0 := by
    intro k
    by_cases hx : X k i₀ = 0
    · rw [hx, zero_smul, map_zero]
    · rw [map_smul, aeval_PspE_kill lam hi (hin _ _ hx).1 (fe_mem_SdE he) (hup _ _ hx),
        smul_zero]
  simp only [hz', Finset.sum_const_zero, map_zero]

/-- **An upper triangular matrix of `gl(M)` kills the candidate.** -/
theorem ThetaE_WE_outer (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {e : Idx N M} (he : N ≤ (e : ℕ)) {q : Bool}
    {X : Matrix (IdxO N M) (IdxO N M) K} (hq : ∀ a b, X a b ≠ 0 → pvV a b = q)
    (hs : starM K X = -X) (hup : ∀ a b, X a b ≠ 0 → posE a < posE b)
    (hout : ∀ a b, X a b ≠ 0 → a ∉ (SeE : Finset (IdxO N M)) ∧ b ∉ (SeE : Finset (IdxO N M)))
    (hblk : ∀ a b, X a b ≠ 0 → (a ∈ (SdE : Finset (IdxO N M)) ↔ b ∈ SdE)) :
    ThetaE lam X (WE lam i₀ e) = 0 := by
  have hS1 : ∀ a b, X a b ≠ 0 → (a ∈ (SeE : Finset (IdxO N M)) ↔ b ∈ SeE) := fun a b h =>
    iff_of_false (hout a b h).1 (hout a b h).2
  unfold WE
  rw [← Module.End.mul_apply, (ThetaE_comm_CasE_of_block lam SdE hq hs hblk _).eq,
    Module.End.mul_apply, ← Module.End.mul_apply (ThetaE lam X),
    (ThetaE_comm_CasE_of_block lam SeE hq hs hS1 _).eq, Module.End.mul_apply,
    ThetaE_ThFE_vac lam hq hs hup]
  have hz : ∑ k, X k i₀ • ThFE lam k (some (false, e)) vac = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hx : X k i₀ = 0
    · rw [hx, zero_smul]
    · exact absurd hi (hout _ _ hx).2
  have hcomm : Polynomial.aeval (CasE lam SdE) (PglE lam e)
        * Polynomial.aeval (CasE lam SeE) (PspE lam i₀)
      = Polynomial.aeval (CasE lam SeE) (PspE lam i₀)
        * Polynomial.aeval (CasE lam SdE) (PglE lam e) :=
    (commute_aeval_right (commute_aeval_right (commute_CasE_SdE_SeE lam) _).symm _).eq.symm
  rw [hz, zero_sub, map_neg, map_neg, neg_eq_zero,
    ← Module.End.mul_apply (Polynomial.aeval (CasE lam SdE) (PglE lam e))
      (Polynomial.aeval (CasE lam SeE) (PspE lam i₀)), hcomm, Module.End.mul_apply, map_smul,
    map_smul, map_sum]
  have hz' : ∀ k, Polynomial.aeval (CasE lam SdE) (PglE lam e)
      (X (some (false, e)) k • ThFE lam i₀ k vac) = 0 := by
    intro k
    by_cases hx : X (some (false, e)) k = 0
    · rw [hx, zero_smul, map_zero]
    · have hk : k ∈ (SdE : Finset (IdxO N M)) := (hblk _ _ hx).mp (fe_mem_SdE he)
      obtain ⟨b, rfl, hb⟩ := mem_SdE.mp hk
      have hlt := hup _ _ hx
      rw [posE_false, posE_false, ordE_ge_N e he, ordE_ge_N b hb] at hlt
      rw [map_smul, aeval_PglE_kill lam hi he hb (Fin.lt_def.mpr (by omega)), smul_zero]
  simp only [hz', Finset.sum_const_zero, map_zero, smul_zero]

end OddSingularVector
