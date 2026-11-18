/-
The values of the Casimir-type operators.

* `hatv mu`: the eigenvalues of the diagonal operators `ThF i i` on a vector of weight `μ`.
* `Hval S v`: the scalar by which `Cas S` acts on a vector annihilated by the raising operators of
  `S`, in terms of the eigenvalues `v` of the diagonal operators (`Cas_apply`).
* `Cas_vac`: the value on the vacuum; `Cas_repO`: for the set `Sall` of all the indices, `Cas`
  commutes with the action of `U(osp)`, so it acts on `U(osp) · vac` by the scalar of the vacuum.
-/
import OddSingularVector.OSP.Weights

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-- The eigenvalue of `ThF i i` on a vector of weight `μ`. -/
def hatv (mu : Idx N M → K) : IdxO N M → K
  | some (false, a) => mu a
  | some (true, a) => -mu a
  | none => 0

/-- All the indices of the space on which `osp` acts: without `none` for `osp(2M|2N)`. -/
def Sall (odd : Bool) : Finset (IdxO N M) :=
  if odd then Finset.univ else Finset.univ.erase none

/-- The scalar of the diagonal part of `Cas S`. -/
def Hval (S : Finset (IdxO N M)) (v : IdxO N M → K) : K :=
  ∑ i ∈ S, sgp K i * v i * v i
    + ∑ i ∈ S, ∑ j ∈ S, if (posV i : Idx (DV N M) 0) < posV j then
        sgp K j * ccO K i j * (v i - ssO K i j * v j) else 0

/-- The diagonal operators on a vector of weight `μ`. -/
theorem ThF_diag_of_weight (odd : Bool) (lam mu : Idx N M → K) (W : Fock K (DV N M) 0)
    (hw : ∀ a, Theta lam (mat K odd (.T a a)) W = mu a • W) (i : IdxO N M) :
    ThF lam i i W = hatv mu i • W := by
  unfold ThF
  rcases i with _ | ⟨_ | _, a⟩
  · rw [FM_nn, map_zero, LinearMap.zero_apply]
    show (0 : Fock K (DV N M) 0) = (0 : K) • W
    rw [zero_smul]
  · rw [FM_ff odd a a]
    exact hw a
  · rw [FM_tt odd a a, sigT_self, map_smul, LinearMap.smul_apply, hw a]
    show (-1 : K) • mu a • W = (-mu a) • W
    rw [smul_smul, neg_one_mul]

/-- The value of `Cas S` on a vector on which the diagonal operators act by scalars. -/
theorem Cas_apply (lam : Idx N M → K) (S : Finset (IdxO N M)) (W : Fock K (DV N M) 0)
    (v : IdxO N M → K) (hd : ∀ i, ThF lam i i W = v i • W) :
    Cas lam S W = Hval S v • W
      + (2 : K) • ∑ i ∈ S, ∑ j ∈ S, (if (posV j : Idx (DV N M) 0) < posV i then
          sgp K j • ThF lam i j (ThF lam j i W) else 0) := by
  rw [Cas_normal]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  unfold Hval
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

theorem FM_single_up {i j : IdxO N M} (h : (posV i : Idx (DV N M) 0) < posV j) :
    ∀ a b, FM K (Matrix.single i j (1 : K)) a b ≠ 0 → (posV a : Idx (DV N M) 0) < posV b := by
  intro a b hne
  rw [FM_single, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
    Matrix.single_apply] at hne
  by_cases h1 : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h1
    exact h
  · by_cases h2 : barO j = a ∧ barO i = b
    · obtain ⟨rfl, rfl⟩ := h2
      exact (posV_bar_lt j i).mpr h
    · rw [ite_neg' h1, ite_neg' h2, smul_zero, add_zero] at hne
      exact absurd rfl hne

/-- The raising operators annihilate the vacuum. -/
theorem ThF_vac_of_lt (lam : Idx N M → K) {i j : IdxO N M}
    (h : (posV i : Idx (DV N M) 0) < posV j) : ThF lam i j vac = 0 := by
  unfold ThF
  rw [Theta_up_vac lam (fun a b hne => le_of_lt (FM_single_up h a b hne))]
  have : chiE lam (FM K (Matrix.single i j (1 : K))) = 0 := by
    unfold chiE
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : FM K (Matrix.single i j (1 : K)) k k = 0 := by
      by_contra hne
      exact lt_irrefl _ (FM_single_up h k k hne)
    rw [hk, zero_mul]
  rw [this, zero_smul]

theorem Theta_Tdiag_vac (odd : Bool) (lam : Idx N M → K) (a : Idx N M) :
    Theta lam (mat K odd (.T a a)) vac = lam a • vac := by
  rw [Theta_up_vac lam (isUp0_Tdiag (K := K) odd a).up, chiE_Tdiag]

/-- The value of `Cas S` on the vacuum. -/
theorem Cas_vac (lam : Idx N M → K) (S : Finset (IdxO N M)) :
    Cas lam S vac = Hval S (hatv lam) • vac := by
  rw [Cas_apply lam S vac (hatv lam)
    (ThF_diag_of_weight true lam lam vac (Theta_Tdiag_vac true lam))]
  have : ∑ i ∈ S, ∑ j ∈ S, (if (posV j : Idx (DV N M) 0) < posV i then
      sgp K j • ThF lam i j (ThF lam j i vac) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · rw [ThF_vac_of_lt lam h, map_zero, smul_zero]
    · rfl
  rw [this, smul_zero, add_zero]

/-- For the set of all the indices, `Cas` commutes with the action of `U(osp)`. -/
theorem Cas_comm_repO (odd : Bool) (lam : Idx N M → K) (x : UO K odd N M) :
    repO odd lam x * Cas lam (Sall odd) = Cas lam (Sall odd) * repO odd lam x := by
  induction x using UO_induction with
  | h0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one]
  | h1 g =>
    rw [repO_gen]
    refine Cas_comm lam (Sall odd) (gpar g) (mat K odd g) (mat_parity odd g) (starM_mat odd g) ?_
    intro i j hne
    unfold Sall
    cases odd with
    | true => simp
    | false =>
      have hi : i ≠ none := fun e => hne (by rw [e]; exact (mat_none g j).1)
      have hj : j ≠ none := fun e => hne (by rw [e]; exact (mat_none g i).2)
      simp [hi, hj]
  | hmul x y hx hy =>
    rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | hadd x y hx hy =>
    rw [map_add, add_mul, mul_add, hx, hy]

/-- `Cas` of all the indices acts on `U(osp) · vac` by the scalar of the vacuum. -/
theorem Cas_repO (odd : Bool) (lam : Idx N M → K) (x : UO K odd N M) :
    Cas lam (Sall odd) (repO odd lam x vac)
      = Hval (Sall odd) (hatv lam) • repO odd lam x vac := by
  have h := congrArg (fun T : Op K (DV N M) 0 => T vac) (Cas_comm_repO odd lam x)
  simp only [Module.End.mul_apply] at h
  rw [← h, Cas_vac, map_smul]

end OddSingularVector
