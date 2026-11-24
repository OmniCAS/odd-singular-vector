/-
The statements of `Challenge/GlSecond.lean` (the second Borel subalgebra of `gl(m|n)`, with the odd
positions first; Proposition 9.2 of the paper), for every field of characteristic zero, by transport
along `φ = phiGl2 K m n : U(gl(m|n)) ≃ U(gl(n|m))` (`GlSecond/Iso.lean`) from the certified theorems for
`gl(n|m)` and its distinguished Borel subalgebra.

With `σ = finAddFlip`, `λ' = λ ∘ σ⁻¹`, `p' = σ q < n ≤ q' = σ p` (`flip_hp_Gl2`, `flip_hq_Gl2`):
`vermaMapGl2 : M_2(λ) → M(λ')` (`GlSecond/Verma.lean`) is injective, `u v_λ⁺ ↦ φ(u) v_{λ'}⁺`, sends
`S2 v_λ⁺` to `S v_{λ'}⁺` (`vermaMapGl2_S2`, from `phiGl2_S2` of `GlSecond/Formula.lean`), primitive
vectors to primitive vectors and weights `μ` to `μ ∘ σ⁻¹` (`shift2 λ p q ↦ shift λ' p' q'`,
`shift_finAddFlip_Gl2`), and the hyperplanes correspond (`atypical2_iff_Gl2`). The theorems used for
`gl(n|m)`: `hwv_ne_zero'`, `S_smul_hwv_ne_zero'` (`Model/Rep.lean`), `isPrimitive_S_smul`,
`hasWeight_S_smul` (`Singular.lean`), `unique_of_primitive` (`Model/Unique.lean`),
`primitive_eq_zero_off` (`GlOffHyperplane.lean`); the homomorphisms by `homVerma2_eq_of_span_Gl2`,
`homVerma2_eq_zero_Gl2`.
-/
import OddSingularVector.GlSecond.Verma
import OddSingularVector.GlSecond.Formula
import OddSingularVector.Model.Unique
import OddSingularVector.GlOffHyperplane

namespace OddSingularVector

universe u

variable {K : Type u} [Field K] {m n : ℕ}

/-! ### The data of the transport -/

omit [Field K] in
theorem hl_Gl2 (lam : Idx m n → K) :
    ∀ i : Idx m n, (fun i : Idx n m => lam (finAddFlip i)) (finAddFlip i) = lam i :=
  fun i => by simp only [finAddFlip_finAddFlip_Gl2]

theorem flip_hp_Gl2 {q : Idx m n} (hq : m ≤ (q : ℕ)) : ((finAddFlip q : Idx n m) : ℕ) < n :=
  (finAddFlip_lt_Gl2 q).mpr (not_lt.mpr hq)

theorem flip_hq_Gl2 {p : Idx m n} (hp : (p : ℕ) < m) : n ≤ ((finAddFlip p : Idx n m) : ℕ) :=
  not_lt.mp fun h => (finAddFlip_lt_Gl2 p).mp h hp

theorem shift_finAddFlip_Gl2 (lam : Idx m n → K) (p q : Idx m n) (i : Idx m n) :
    shift (fun i : Idx n m => lam (finAddFlip i)) (finAddFlip q) (finAddFlip p) (finAddFlip i)
      = shift2 lam p q i := by
  unfold shift shift2
  simp only [finAddFlip_finAddFlip_Gl2, finAddFlip.injective.eq_iff]
  ring

theorem vermaMapGl2_S2 (lam : Idx m n → K) {p q : Idx m n} (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) :
    vermaMapGl2 (hl_Gl2 lam) (S2 lam p q • hwv2 lam)
      = S (fun i : Idx n m => lam (finAddFlip i)) (finAddFlip q) (finAddFlip p)
        • hwv (fun i : Idx n m => lam (finAddFlip i)) := by
  rw [vermaMapGl2_smul, vermaMapGl2_hwv2, phiGl2_S2 lam hp hq]

/-! ### The statements -/

section Statements

variable {p q : Idx m n} (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ)) (lam : Idx m n → K)

theorem hwv2_ne_zero_Gl2 : hwv2 lam ≠ 0 := by
  intro h
  have e := vermaMapGl2_hwv2 (lam' := fun i : Idx n m => lam (finAddFlip i)) (hl_Gl2 lam)
  rw [h, map_zero] at e
  exact hwv_ne_zero' _ e.symm

include hp hq

theorem weight_Gl2 : HasWeight K (shift2 lam p q) (S2 lam p q • hwv2 lam) := by
  apply hasWeight_of_map_Gl2 (lam' := fun i : Idx n m => lam (finAddFlip i)) (hl_Gl2 lam) (shift_finAddFlip_Gl2 lam p q)
  rw [vermaMapGl2_S2 lam hp hq]
  exact hasWeight_S_smul (flip_hp_Gl2 hq) (flip_hq_Gl2 hp) (hasWeight_hwv _)

theorem ne_zero_Gl2 : S2 lam p q • hwv2 lam ≠ 0 := by
  intro h
  have e := vermaMapGl2_S2 lam hp hq
  rw [h, map_zero] at e
  exact S_smul_hwv_ne_zero' _ (lt_of_lt_of_le (flip_hp_Gl2 hq) (flip_hq_Gl2 hp)) e.symm

variable {lam}

theorem primitive_Gl2 (hlam : Atypical2 lam p q) : IsPrimitive2 K m n (S2 lam p q • hwv2 lam) := by
  apply isPrimitive2_of_map_Gl2 (lam' := fun i : Idx n m => lam (finAddFlip i)) (hl_Gl2 lam)
  rw [vermaMapGl2_S2 lam hp hq]
  exact isPrimitive_S_smul (flip_hp_Gl2 hq) (flip_hq_Gl2 hp) ((atypical2_iff_Gl2 lam hp hq).mp hlam)
    (isPrimitive_hwv _) (hasWeight_hwv _)

variable [CharZero K]

theorem unique_Gl2 (hlam : Atypical2 lam p q) (w : Verma2 lam) (hw : IsPrimitive2 K m n w)
    (hwt : HasWeight K (shift2 lam p q) w) :
    ∃ c : K, w = algebraMap K (U K m n) c • (S2 lam p q • hwv2 lam) := by
  obtain ⟨c, hc⟩ := unique_of_primitive (fun i : Idx n m => lam (finAddFlip i)) (flip_hp_Gl2 hq)
    (flip_hq_Gl2 hp) ((atypical2_iff_Gl2 lam hp hq).mp hlam) (isPrimitive_map_Gl2 (lam' := fun i : Idx n m => lam (finAddFlip i)) (hl_Gl2 lam) hw)
    (hasWeight_map_Gl2 (lam' := fun i : Idx n m => lam (finAddFlip i)) (hl_Gl2 lam) (shift_finAddFlip_Gl2 lam p q) hwt)
  refine ⟨c, ?_⟩
  apply vermaMapGl2_injective (lam' := fun i : Idx n m => lam (finAddFlip i)) (hl_Gl2 lam)
  rw [hc, vermaMapGl2_smul (hl_Gl2 lam) (algebraMap K (U K m n) c), AlgHom.commutes,
    vermaMapGl2_S2 lam hp hq, algebraMap_smul]

theorem hom_Gl2 (hlam : Atypical2 lam p q) :
    ∃ f : Verma2 (shift2 lam p q) →ₗ[U K m n] Verma2 lam, f ≠ 0 ∧
      ∀ g : Verma2 (shift2 lam p q) →ₗ[U K m n] Verma2 lam,
        ∃ c : K, ∀ x, g x = algebraMap K (U K m n) c • f x :=
  homVerma2_eq_of_span_Gl2 lam (shift2 lam p q) (primitive_Gl2 hp hq hlam) (weight_Gl2 hp hq lam)
    (ne_zero_Gl2 hp hq lam) (fun w hw hwt => unique_Gl2 hp hq hlam w hw hwt)

theorem off_Gl2 (hlam : ¬ Atypical2 lam p q) (w : Verma2 lam) (hw : IsPrimitive2 K m n w)
    (hwt : HasWeight K (shift2 lam p q) w) : w = 0 := by
  apply (vermaMapGl2_eq_zero_iff (lam' := fun i : Idx n m => lam (finAddFlip i)) (hl_Gl2 lam) w).mp
  exact primitive_eq_zero_off _ (flip_hp_Gl2 hq) (flip_hq_Gl2 hp)
    (fun h => hlam ((atypical2_iff_Gl2 lam hp hq).mpr h)) (isPrimitive_map_Gl2 (lam' := fun i : Idx n m => lam (finAddFlip i)) (hl_Gl2 lam) hw)
    (hasWeight_map_Gl2 (lam' := fun i : Idx n m => lam (finAddFlip i)) (hl_Gl2 lam) (shift_finAddFlip_Gl2 lam p q) hwt)

theorem hom_off_Gl2 (hlam : ¬ Atypical2 lam p q)
    (f : Verma2 (shift2 lam p q) →ₗ[U K m n] Verma2 lam) : f = 0 :=
  homVerma2_eq_zero_Gl2 lam (shift2 lam p q) (fun w hw hwt => off_Gl2 hp hq hlam w hw hwt) f

end Statements

/-- **Proposition 9.2.** -/
theorem parity_swap_Gl2 (m n : ℕ) :
    ∃ Φ : U K m n ≃ₐ[K] U K n m,
      (∀ i j : Idx m n, Φ (E K i j) = E K (finAddFlip i) (finAddFlip j)) ∧
      (∀ (lam : Idx m n → K) (x : U K m n),
        x ∈ vermaIdeal2 lam ↔ Φ x ∈ vermaIdeal (fun i : Idx n m => lam (finAddFlip i))) ∧
      (∀ (lam : Idx m n → K) (p q : Idx m n), (p : ℕ) < m → m ≤ (q : ℕ) →
        Φ (S2 lam p q)
          = S (fun i : Idx n m => lam (finAddFlip i)) (finAddFlip q) (finAddFlip p)) :=
  ⟨phiEquivGl2 K m n, fun i j => phiGl2_E i j,
    fun lam x => mem_vermaIdeal2_iff_Gl2 (hl_Gl2 lam) x,
    fun lam _ _ hp hq => phiGl2_S2 lam hp hq⟩

end OddSingularVector
