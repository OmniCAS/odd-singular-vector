/-
The ordered words with the odd letter at the end.

The vectors `u · f_c · vac`, with `u` an ordered word in the even lowering generators of `g_0` and
`f_c` an odd lowering generator, have the same leading terms as the vectors `f_c · u · vac`
(`OL_top`), so they are linearly independent as well (`OL_injective`).
-/
import OddSingularVector.OSP.Symbol

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-- The letters of `δ`-degree `0` and `-1`. -/
def LEO (odd : Bool) : Set (Gen N M) := {h | IsLE odd h ∨ IsLO odd h}

/-- Moving an odd lowering generator through a word in the even lowering generators of `g_0`
costs words of the same length. -/
theorem word_comm_LO [CharZero K] (odd : Bool) {c : Gen N M} (hc : IsLO odd c) :
    ∀ L : List (Gen N M), (∀ g ∈ L, IsLE odd g) →
      gprod K odd L * gen K odd c - gen K odd c * gprod K odd L ∈ Wd K odd (LEO odd) L.length
  | [], _ => by
    rw [gprod_nil, one_mul, mul_one, sub_self]
    exact Submodule.zero_mem _
  | g :: L, hL => by
    have hg : IsLE odd g := hL g List.mem_cons_self
    have hL' : ∀ g' ∈ L, IsLE odd g' := fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
    have ih := word_comm_LO odd hc L hL'
    have e : gprod K odd (g :: L) * gen K odd c - gen K odd c * gprod K odd (g :: L)
        = gen K odd g * (gprod K odd L * gen K odd c - gen K odd c * gprod K odd L)
          + (gen K odd g * gen K odd c - gen K odd c * gen K odd g) * gprod K odd L := by
      rw [gprod_cons]
      noncomm_ring
    rw [e, List.length_cons]
    refine Submodule.add_mem _ ?_ ?_
    · exact gen_mul_Wd odd (LEO odd) (Or.inl hg) _ ih
    · have h1 : gen K odd g * gen K odd c - gen K odd c * gen K odd g
          ∈ Submodule.span K (gen K odd '' LEO odd) :=
        Submodule.span_mono (Set.image_mono fun h hh => Or.inr hh) (comm_LE_LO odd hg hc)
      have h2 : gprod K odd L ∈ Wd K odd (LEO odd) L.length :=
        Submodule.subset_span ⟨L, fun g' hg' => Or.inl (hL' g' hg'), le_rfl, rfl⟩
      exact span_mul_Wd odd (LEO odd) h1 h2

theorem Wd_vac_mem_Fle (odd : Bool) (lam : Idx N M → K) (S : Set (Gen N M)) {k : ℕ}
    {x : UO K odd N M} (hx : x ∈ Wd K odd S k) :
    repO odd lam x vac ∈ Fle K (DV N M) 0 (k : ℤ) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, _, hk, rfl⟩ := hx
    exact Fle_mono (by exact_mod_cast hk) (word_mem_Fle odd lam L)
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ hx

theorem Qu_comm_LO [CharZero K] (odd : Bool) {c : Gen N M} (hc : IsLO odd c) (k : ℕ)
    (p : MvPolynomial (LE odd N M) K) (hp : p.totalDegree ≤ k) :
    Qu K odd p * gen K odd c - gen K odd c * Qu K odd p ∈ Wd K odd (LEO odd) k := by
  classical
  have e : Qu K odd p = ∑ e ∈ p.support, p.coeff e • Qu K odd (MvPolynomial.monomial e 1) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mono_smul, map_smul]
  rw [e, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun e he => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, Qu_monomial]
  refine Submodule.smul_mem _ _ (Wd_mono odd (LEO odd) ?_ (word_comm_LO odd hc _ (cword_mem odd e)))
  rw [cword_length]
  exact (MvPolynomial.le_totalDegree he).trans hp

/-- **The leading term with the odd letter at the end.** -/
theorem OL_top [CharZero K] (odd : Bool) (lam : Idx N M → K) (c : LO odd N M) (k : ℕ)
    (p : MvPolynomial (LE odd N M) K) (hp : p.totalDegree ≤ k) :
    repO odd lam (Qu K odd p) (Theta lam (mat K odd c.1) vac)
        - ellM (mat K odd c.1) (ftm (Lpoly K odd (MvPolynomial.homogeneousComponent k p)) 1)
      ∈ Fle K (DV N M) 0 (k : ℤ) := by
  have h1 := Wd_vac_mem_Fle odd lam (LEO odd) (Qu_comm_LO odd c.2 k p hp)
  rw [map_sub, map_mul, map_mul, repO_gen, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply] at h1
  have h2 := odd_top odd lam c.2
    (Fle_mono (by exact_mod_cast hp) (Qu_mem_Fle odd lam p)) (Qu_top odd lam k p hp)
  have e : repO odd lam (Qu K odd p) (Theta lam (mat K odd c.1) vac)
        - ellM (mat K odd c.1) (ftm (Lpoly K odd (MvPolynomial.homogeneousComponent k p)) 1)
      = (repO odd lam (Qu K odd p) (Theta lam (mat K odd c.1) vac)
          - Theta lam (mat K odd c.1) (repO odd lam (Qu K odd p) vac))
        + (Theta lam (mat K odd c.1) (repO odd lam (Qu K odd p) vac)
          - ellM (mat K odd c.1)
              (ftm (Lpoly K odd (MvPolynomial.homogeneousComponent k p)) 1)) := by abel
  rw [e]
  exact Submodule.add_mem _ h1 h2

/-- The vector of a family, with the odd letters at the end. -/
noncomputable def OLof (odd : Bool) (lam : Idx N M → K)
    (p : LO odd N M → MvPolynomial (LE odd N M) K) : Fock K (DV N M) 0 :=
  ∑ c, repO odd lam (Qu K odd (p c)) (Theta lam (mat K odd c.1) vac)

theorem OLof_lead [CharZero K] (odd : Bool) (lam : Idx N M → K) (k : ℕ)
    (p : LO odd N M → MvPolynomial (LE odd N M) K) (hp : ∀ c, (p c).totalDegree ≤ k)
    (h : OLof odd lam p ∈ Fle K (DV N M) 0 (k : ℤ)) (c₀ : LO odd N M) :
    MvPolynomial.homogeneousComponent k (p c₀) = 0 := by
  have h1 : OLof odd lam p - osymb odd (fun c => MvPolynomial.homogeneousComponent k (p c))
      ∈ Fle K (DV N M) 0 (k : ℤ) := by
    unfold OLof osymb
    rw [← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun c _ => OL_top odd lam c k (p c) (hp c)
  have h2 : osymb odd (fun c => MvPolynomial.homogeneousComponent k (p c))
      ∈ Fle K (DV N M) 0 (k : ℤ) := by
    have := Submodule.sub_mem _ h h1
    rwa [sub_sub_cancel] at this
  exact osymb_eq_zero odd k _
    (fun c => MvPolynomial.homogeneousComponent_isHomogeneous k (p c)) h2 c₀

/-- **Independence with the odd letter at the end.** -/
theorem OLof_injective [CharZero K] (odd : Bool) (lam : Idx N M → K) :
    ∀ (k : ℕ) (p : LO odd N M → MvPolynomial (LE odd N M) K), (∀ c, (p c).totalDegree ≤ k) →
      OLof odd lam p = 0 → ∀ c, p c = 0 := by
  intro k
  induction k with
  | zero =>
    intro p hp h c
    refine eq_zero_of_hc_zero (p c) (hp c) (OLof_lead odd lam 0 p hp ?_ c)
    rw [h]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro p hp h
    refine ih p (fun c => totalDegree_le_of_hc (p c) k (hp c)
      (OLof_lead odd lam (k + 1) p hp ?_ c)) h
    rw [h]
    exact Submodule.zero_mem _

end OddSingularVector
