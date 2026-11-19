/-
The values of the Casimir-type operators in the model of the Borel subalgebra (II).

`OSP/CasScalar.lean` with the order `posE`. `HvalE S v` is the scalar by which `CasE S` acts on a
vector on which the diagonal operators act by the scalars `v` and which is annihilated by the
raising operators of `S` (`CasE_apply`). For the set `Sall false` of all the indices (the vector of
weight `0` is not one of them), `CasE` commutes with `U(osp(2M|2N))` (`CasE_comm_repE`), so it acts
on `U(osp) · vac` by the scalar of the vacuum (`CasE_repE`).
-/
import OddSingularVector.OSPE.Casimir
import OddSingularVector.OSP.LemmaA

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-- The scalar of the diagonal part of `CasE S`, for the order `posE`. -/
def HvalE (S : Finset (IdxO N M)) (v : IdxO N M → K) : K :=
  ∑ i ∈ S, sgp K i * v i * v i
    + ∑ i ∈ S, ∑ j ∈ S, if posE i < posE j then
        sgp K j * ccO K i j * (v i - ssO K i j * v j) else 0

/-- The diagonal operators on a vector of weight `μ`. -/
theorem ThFE_diag_of_weight (lam mu : Idx N M → K) (W : Fock K (DVE N M) 0)
    (hw : ∀ a, ThetaE lam (mat K false (.T a a)) W = mu a • W) (i : IdxO N M) :
    ThFE lam i i W = hatv mu i • W := by
  unfold ThFE
  rcases i with _ | ⟨_ | _, a⟩
  · rw [FM_nn, map_zero, LinearMap.zero_apply]
    show (0 : Fock K (DVE N M) 0) = (0 : K) • W
    rw [zero_smul]
  · rw [FM_ff false a a]
    exact hw a
  · rw [FM_tt false a a, sigT_self, map_smul, LinearMap.smul_apply, hw a]
    show (-1 : K) • mu a • W = (-mu a) • W
    rw [smul_smul, neg_one_mul]

/-- The value of `CasE S` on a vector on which the diagonal operators act by scalars. -/
theorem CasE_apply (lam : Idx N M → K) (S : Finset (IdxO N M)) (W : Fock K (DVE N M) 0)
    (v : IdxO N M → K) (hd : ∀ i, ThFE lam i i W = v i • W) :
    CasE lam S W = HvalE S v • W
      + (2 : K) • ∑ i ∈ S, ∑ j ∈ S, (if posE j < posE i then
          sgp K j • ThFE lam i j (ThFE lam j i W) else 0) := by
  rw [CasE_normal]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  unfold HvalE
  rw [add_smul, Finset.sum_smul, Finset.sum_smul]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Module.End.mul_apply, hd i, map_smul, hd i, smul_smul, smul_smul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, hd i, hd j,
          smul_smul, ← sub_smul, smul_smul]
      · rw [LinearMap.zero_apply, zero_smul]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [LinearMap.smul_apply, Module.End.mul_apply]
    · rw [LinearMap.zero_apply]

/-! ### The vacuum -/

/-- `posE` reverses under `barO`, away from the vector of weight `0`. -/
theorem posE_barO_lt {i j : IdxO N M} (hi : i ≠ none) (hj : j ≠ none) :
    posE (barO i) < posE (barO j) ↔ posE j < posE i := by
  rcases i with _ | ⟨_ | _, a⟩
  · exact absurd rfl hi
  all_goals rcases j with _ | ⟨_ | _, b⟩
  all_goals first
    | exact absurd rfl hj
    | (have ha := ordE_lt a; have hb := ordE_lt b
       simp only [barO, Bool.not_false, Bool.not_true, posE_false, posE_true]
       omega)

/-- The eigenvalue of an upper triangular matrix on the vacuum of (II). -/
def chiEE (lam : Idx N M → K) (E : Matrix (IdxO N M) (IdxO N M) K) : K :=
  ∑ i, E i i * LamE lam (posVE i)

/-- The vacuum is an eigenvector of an upper triangular matrix. -/
theorem ThetaE_up_vac (lam : Idx N M → K) {E : Matrix (IdxO N M) (IdxO N M) K}
    (hup : ∀ i j, E i j ≠ 0 → posE i ≤ posE j) :
    ThetaE lam E vac = chiEE lam E • vac := by
  classical
  show (∑ i, ∑ j, E i j • rhoE lam i j) vac = _
  rw [LinearMap.sum_apply]
  unfold chiEE
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [LinearMap.smul_apply, rhoE_vac_diag, smul_smul]
  · intro j _ hji
    by_cases h0 : E i j = 0
    · rw [h0, zero_smul, LinearMap.zero_apply]
    · have hle := hup i j h0
      have hne : posE i ≠ posE j := fun h => hji (posE_injective h).symm
      rw [LinearMap.smul_apply, rhoE_vac_of_lt lam (lt_of_le_of_ne hle hne), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem FM_single_upE {i j : IdxO N M} (hi : i ≠ none) (hj : j ≠ none) (h : posE i < posE j) :
    ∀ a b, FM K (Matrix.single i j (1 : K)) a b ≠ 0 → posE a < posE b := by
  intro a b hne
  rw [FM_single, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
    Matrix.single_apply] at hne
  by_cases h1 : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h1
    exact h
  · by_cases h2 : barO j = a ∧ barO i = b
    · obtain ⟨rfl, rfl⟩ := h2
      exact (posE_barO_lt hj hi).mpr h
    · rw [ite_neg' h1, ite_neg' h2, smul_zero, add_zero] at hne
      exact absurd rfl hne

/-- The raising operators annihilate the vacuum. -/
theorem ThFE_vac_of_lt (lam : Idx N M → K) {i j : IdxO N M} (hi : i ≠ none) (hj : j ≠ none)
    (h : posE i < posE j) : ThFE lam i j vac = 0 := by
  unfold ThFE
  rw [ThetaE_up_vac lam (fun a b hne => le_of_lt (FM_single_upE hi hj h a b hne))]
  have : chiEE lam (FM K (Matrix.single i j (1 : K))) = 0 := by
    unfold chiEE
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : FM K (Matrix.single i j (1 : K)) k k = 0 := by
      by_contra hne
      exact lt_irrefl _ (FM_single_upE hi hj h k k hne)
    rw [hk, zero_mul]
  rw [this, zero_smul]

theorem ThetaE_Tdiag_vac (lam : Idx N M → K) (a : Idx N M) :
    ThetaE lam (mat K false (.T a a)) vac = lam a • vac := by
  have h := hasWeightO_vacE lam a
  rw [gen_smul_toModelE, algebraMap_smul] at h
  exact (toModelE lam).injective (h.trans (LinearEquiv.map_smul _ _ _).symm)

/-- The value of `CasE S` on the vacuum, for a set `S` without the vector of weight `0`. -/
theorem CasE_vac (lam : Idx N M → K) (S : Finset (IdxO N M)) (hS : none ∉ S) :
    CasE lam S vac = HvalE S (hatv lam) • vac := by
  rw [CasE_apply lam S vac (hatv lam)
    (ThFE_diag_of_weight lam lam vac (ThetaE_Tdiag_vac lam))]
  have : ∑ i ∈ S, ∑ j ∈ S, (if posE j < posE i then
      sgp K j • ThFE lam i j (ThFE lam j i vac) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    split_ifs with h
    · have hi' : i ≠ none := fun e => hS (e ▸ hi)
      have hj' : j ≠ none := fun e => hS (e ▸ hj)
      rw [ThFE_vac_of_lt lam hj' hi' h, map_zero, smul_zero]
    · rfl
  rw [this, smul_zero, add_zero]

theorem none_not_mem_Sall_false : (none : IdxO N M) ∉ Sall false := by
  rw [mem_Sall_iff]
  exact fun h => h rfl rfl

/-- For the set of all the indices, `CasE` commutes with the action of `U(osp(2M|2N))`. -/
theorem CasE_comm_repE (lam : Idx N M → K) (x : UO K false N M) :
    repE lam x * CasE lam (Sall false) = CasE lam (Sall false) * repE lam x := by
  induction x using UO_induction with
  | h0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one]
  | h1 g =>
    rw [repE_gen]
    refine CasE_comm lam (Sall false) (gpar g) (mat K false g) (mat_parity false g)
      (starM_mat false g) ?_
    intro i j hne
    have hi : i ≠ none := fun e => hne (by rw [e]; exact (mat_none g j).1)
    have hj : j ≠ none := fun e => hne (by rw [e]; exact (mat_none g i).2)
    rw [mem_Sall_iff, mem_Sall_iff]
    exact ⟨fun _ _ => hj, fun _ _ => hi⟩
  | hmul x y hx hy =>
    rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | hadd x y hx hy =>
    rw [map_add, add_mul, mul_add, hx, hy]

/-- `CasE` of all the indices acts on `U(osp) · vac` by the scalar of the vacuum. -/
theorem CasE_repE (lam : Idx N M → K) (x : UO K false N M) :
    CasE lam (Sall false) (repE lam x vac) = HvalE (Sall false) (hatv lam) • repE lam x vac := by
  have h := congrArg (fun T : Op K (DVE N M) 0 => T vac) (CasE_comm_repE lam x)
  simp only [Module.End.mul_apply] at h
  rw [← h, CasE_vac lam _ none_not_mem_Sall_false, map_smul]

end OddSingularVector
