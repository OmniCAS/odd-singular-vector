/-
The families of the `ε`-degree `-1` for the Borel subalgebra (II), and the injectivity of the map
from the Verma module to the model on the `ε`-degrees `≥ -1`.

This collects, for (II), the statements of `OSP/LemmaA.lean`, `OSP/SingFam.lean` and
`OSP/Reduce.lean` that do not involve the Casimir operator:

* `gen_ZsE`: a generator maps the `ε`-degree `d` into the `ε`-degree `d + gdegE g`;
* `family_mem_ZsE`: the vector `∑_c f_c · QuE (p c) · v` of a family has `ε`-degree `-1`;
* `WofE`, `vermaEToModel_familyE`: its image in the model;
* `CdE_smul_of_weight`, `lamDE_shiftPlus`, `lamDE_shift`: a vector of weight `μ` has
  `C_ε`-eigenvalue `∑_{a an ε} μ_a`, and the weights `λ - (ε_p ± δ_q)` have `ε`-degree `-1`;
* `gdegE_pos`: the positive generators of (II) have `ε`-degree `≥ 0`;
* `inj_ZsE`: the homomorphism `vermaEToModel` is injective on the `ε`-degrees `≥ -1`.
-/
import OddSingularVector.OSPE.Graded

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The grading of the Verma module -/

/-- A generator maps the `ε`-degree `d` into the `ε`-degree `gdegE g + d`. -/
theorem gen_ZsE [CharZero K] (lam : Idx N M → K) (g : Gen N M) {d : ℤ}
    {x : VermaE lam} (hx : x ∈ ZsE lam d) :
    gen K false g • x ∈ ZsE lam (gdegE g + d) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, hd, rfl⟩ := hx
    have := gen_word_ZsE lam _ L rfl hL g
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

theorem IsLEE.isLowE {g : Gen N M} (h : IsLEE g) : IsLowE g := by
  cases g with
  | T a b => exact h.1
  | Q a b => exact trivial
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

theorem IsLOE.isLowE {g : Gen N M} (h : IsLOE g) : IsLowE g := by
  cases g with
  | T a b => exact ordE_lt_of_block h.1 h.2
  | Q a b => exact trivial
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

theorem IsLEE.gdegE_eq {g : Gen N M} (h : IsLEE g) : gdegE g = 0 := by
  cases g with
  | T a b =>
    rw [gdegE_T]
    by_cases ha : (a : ℕ) < N
    · have hb := h.2.mp ha
      rw [ite_neg' (not_le.mpr ha), ite_neg' (not_le.mpr hb), sub_self]
    · have hb : ¬ (b : ℕ) < N := fun hb => ha (h.2.mpr hb)
      rw [ite_pos' (not_lt.mp ha), ite_pos' (not_lt.mp hb), sub_self]
  | Q a b =>
    have hb : (b : ℕ) < N := h.1
    have ha : (a : ℕ) < N := lt_of_le_of_lt (Fin.le_def.mp h.2) hb
    rw [gdegE_Q, ite_neg' (not_le.mpr ha), ite_neg' (not_le.mpr hb), sub_self]
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

theorem IsLOE.gdegE_eq {g : Gen N M} (h : IsLOE g) : gdegE g = -1 := by
  cases g with
  | T a b =>
    rw [gdegE_T, ite_neg' (not_le.mpr h.1), ite_pos' h.2]
    rfl
  | Q a b =>
    rw [gdegE_Q, ite_neg' (not_le.mpr h.1), ite_pos' h.2]
    rfl
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

theorem wdegE_LEE : ∀ L : List (Gen N M), (∀ g ∈ L, IsLEE g) → wdegE L = 0
  | [], _ => rfl
  | g :: L, hL => by
    rw [wdegE_cons, wdegE_LEE L (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')),
      (hL g List.mem_cons_self).gdegE_eq, add_zero]

theorem QuE_smul_mem_ZsE (lam : Idx N M → K) (p : MvPolynomial (LEE N M) K) :
    QuE K p • hwvE lam ∈ ZsE lam 0 := by
  classical
  have e : QuE K p = ∑ e ∈ p.support, p.coeff e • QuE K (MvPolynomial.monomial e 1) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mono_smul, map_smul]
  rw [e, Finset.sum_smul]
  refine Submodule.sum_mem _ fun e _ => ?_
  rw [smul_assoc, QuE_monomial]
  refine Submodule.smul_mem _ _ ?_
  have := word_mem_ZsE (K := K) lam (cwordE e) (fun g hg => (cwordE_mem e g hg).isLowE)
  rwa [wdegE_LEE _ (cwordE_mem e)] at this

/-- The vector of a family lies in the `ε`-degree `-1`. -/
theorem family_mem_ZsE (lam : Idx N M → K) (P : LOE N M → MvPolynomial (LEE N M) K) :
    (∑ c, (gen K false c.1 * QuE K (P c)) • hwvE lam) ∈ ZsE lam (-1) := by
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [mul_smul]
  have := gen_low_ZsE lam c.2.isLowE (QuE_smul_mem_ZsE lam (P c))
  rwa [c.2.gdegE_eq, add_zero] at this

/-! ### The families in the model -/

/-- The vector of the model attached to a family of polynomials. -/
noncomputable def WofE (lam : Idx N M → K) (p : LOE N M → MvPolynomial (LEE N M) K) :
    Fock K (DVE N M) 0 :=
  ∑ c, ThetaE lam (mat K false c.1) (repE lam (QuE K (p c)) vac)

theorem WofE_add (lam : Idx N M → K) (p p' : LOE N M → MvPolynomial (LEE N M) K) :
    WofE lam (fun c => p c + p' c) = WofE lam p + WofE lam p' := by
  unfold WofE
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_add, map_add, LinearMap.add_apply, map_add]

theorem WofE_smul (lam : Idx N M → K) (s : K) (p : LOE N M → MvPolynomial (LEE N M) K) :
    WofE lam (fun c => s • p c) = s • WofE lam p := by
  unfold WofE
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, map_smul]

theorem vermaEToModel_familyE (lam : Idx N M → K) (p : LOE N M → MvPolynomial (LEE N M) K) :
    vermaEToModel lam (∑ c, (gen K false c.1 * QuE K (p c)) • hwvE lam)
      = toModelE lam (WofE lam p) := by
  unfold WofE
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [vermaEToModel_smul_hwvE, map_mul, repE_gen, Module.End.mul_apply]

/-- The largest degree of the polynomials of a family. -/
noncomputable def dgFE (p : LOE N M → MvPolynomial (LEE N M) K) : ℕ :=
  Finset.univ.sup fun c => (p c).totalDegree

theorem le_dgFE (p : LOE N M → MvPolynomial (LEE N M) K) (c : LOE N M) :
    (p c).totalDegree ≤ dgFE p :=
  Finset.le_sup (f := fun c => (p c).totalDegree) (Finset.mem_univ c)

/-- A non-zero family has a non-zero component of top degree. -/
theorem exists_hc_ne_zeroE (p : LOE N M → MvPolynomial (LEE N M) K) (hp : p ≠ 0) :
    ∃ c, MvPolynomial.homogeneousComponent (dgFE p) (p c) ≠ 0 := by
  by_contra hall
  have hall' : ∀ c, MvPolynomial.homogeneousComponent (dgFE p) (p c) = 0 := by
    intro c
    by_contra hne
    exact hall ⟨c, hne⟩
  rcases Nat.eq_zero_or_pos (dgFE p) with h0 | hpos
  · apply hp
    funext c
    have := le_dgFE p c
    rw [h0] at this
    have hz := hall' c
    rw [h0] at hz
    exact eq_zero_of_hc_zero (p c) this hz
  · obtain ⟨k, hk⟩ : ∃ k, dgFE p = k + 1 := ⟨dgFE p - 1, by omega⟩
    have hle : dgFE p ≤ k := by
      refine Finset.sup_le fun c _ => ?_
      have h1 := le_dgFE p c
      have h2 := hall' c
      rw [hk] at h1 h2
      exact totalDegree_le_of_hc (p c) k h1 h2
    omega

/-- A family whose vector of the model is zero is zero. -/
theorem WofE_eq_zero [CharZero K] (lam : Idx N M → K) (p : LOE N M → MvPolynomial (LEE N M) K)
    (h : WofE lam p = 0) : p = 0 := by
  funext c
  exact QuOE_vac_injective_deg lam (dgFE p) p (le_dgFE p) h c

/-! ### Weights and degrees -/

/-- A vector of weight `μ`, in any module, has `C_ε`-eigenvalue `∑_{a an ε} μ_a`. -/
theorem CdE_smul_of_weight {mu : Idx N M → K} {V : Type*} [AddCommGroup V]
    [Module K V] [Module (UO K false N M) V] [IsScalarTower K (UO K false N M) V] {x : V}
    (hw : HasWeightO K false mu x) : CdE K N M • x = lamDE mu • x := by
  unfold CdE lamDE
  rw [Finset.sum_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [hw c, algebraMap_smul]
  · rw [zero_smul, zero_smul]

/-- The weight `λ - (ε_p + δ_q)` (`d` the position of `δ_q`, `e` that of `ε_p`) has `ε`-degree
`-1`. -/
theorem lamDE_shiftPlus (lam : Idx N M → K) {d e : Idx N M} (hd : (d : ℕ) < N)
    (he : N ≤ (e : ℕ)) : lamDE (shiftPlus lam d e) = lamDE lam - 1 := by
  classical
  unfold lamDE shiftPlus
  have key : ∀ c : Idx N M, (if N ≤ (c : ℕ) then
        lam c - (if c = d then (1 : K) else 0) - (if c = e then 1 else 0) else 0)
      = (if N ≤ (c : ℕ) then lam c else 0) - (if c = e then 1 else 0) := by
    intro c
    by_cases hc : N ≤ (c : ℕ)
    · have hcd : ¬ c = d := fun h => by
        rw [h] at hc
        omega
      rw [ite_pos' hc, ite_pos' hc, ite_neg' hcd, sub_zero]
    · have hce : ¬ c = e := fun h => hc (by rw [h]; exact he)
      rw [ite_neg' hc, ite_neg' hc, ite_neg' hce, sub_zero]
  rw [Finset.sum_congr rfl fun c _ => key c, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ e, ite_pos' (Finset.mem_univ _)]

/-- The weight `λ - (ε_p - δ_q)` has `ε`-degree `-1`. -/
theorem lamDE_shift (lam : Idx N M → K) {d e : Idx N M} (hd : (d : ℕ) < N)
    (he : N ≤ (e : ℕ)) : lamDE (shift lam e d) = lamDE lam - 1 := by
  classical
  unfold lamDE shift
  have key : ∀ c : Idx N M, (if N ≤ (c : ℕ) then
        lam c - (if c = e then (1 : K) else 0) + (if c = d then 1 else 0) else 0)
      = (if N ≤ (c : ℕ) then lam c else 0) - (if c = e then 1 else 0) := by
    intro c
    by_cases hc : N ≤ (c : ℕ)
    · have hcd : ¬ c = d := fun h => by
        rw [h] at hc
        omega
      rw [ite_pos' hc, ite_pos' hc, ite_neg' hcd, add_zero]
    · have hce : ¬ c = e := fun h => hc (by rw [h]; exact he)
      rw [ite_neg' hc, ite_neg' hc, ite_neg' hce, sub_zero]
  rw [Finset.sum_congr rfl fun c _ => key c, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ e, ite_pos' (Finset.mem_univ _)]

/-- The positive generators of (II) have `ε`-degree at least `0`. -/
theorem gdegE_pos {e : Gen N M} (he : IsPosE e) : 0 ≤ gdegE e := by
  cases e with
  | T a b =>
    have h1 : ordE a < ordE b := he
    rw [gdegE_T]
    by_cases hb : N ≤ (b : ℕ)
    · have ha := ordE_lt_of_ge_N h1 hb
      rw [ite_pos' ha, ite_pos' hb, sub_self]
    · split_ifs <;> omega
  | P a b =>
    rw [gdegE_P]
    split_ifs <;> omega
  | Q a b => exact he.elim
  | Rp a => exact he.elim
  | Rm a => exact he.elim

/-! ### Injectivity on the degrees `≥ -1` -/

/-- The homomorphism from the Verma module of (II) to the model is injective on the vectors of
`ε`-degree at least `-1`. -/
theorem inj_ZsE [CharZero K] (lam : Idx N M → K) {d : ℤ} (hd : -1 ≤ d)
    {y : VermaE lam} (hy : y ∈ ZsE lam d) (h0 : vermaEToModel lam y = 0) : y = 0 := by
  rcases (by omega : d = -1 ∨ d = 0 ∨ 0 < d) with rfl | rfl | hpos
  · obtain ⟨P, hP⟩ := ZsE_neg_one_form lam hy
    rw [hP, vermaEToModel_familyE] at h0
    have hW : WofE lam P = 0 := (toModelE lam).injective (h0.trans (map_zero _).symm)
    have hz := WofE_eq_zero lam P hW
    rw [hP]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hz, Pi.zero_apply, map_zero, mul_zero, zero_smul]
  · obtain ⟨r, hr⟩ := ZsE_zero_form lam hy
    rw [hr, vermaEToModel_smul_hwvE] at h0
    have hz := QuE_vac_injective lam r
      ((toModelE lam).injective (h0.trans (map_zero _).symm))
    rw [hr, hz, map_zero, zero_smul]
  · exact ZsE_pos lam hpos hy

end OddSingularVector
