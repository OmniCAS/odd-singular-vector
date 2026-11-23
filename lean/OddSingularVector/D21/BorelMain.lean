/-
The statements of `Challenge/D21Borel.lean` (the Borel subalgebras `k = 0, 1, 2` of `D(2,1;α)`),
for every field of characteristic zero and **every** `α`, by transport along the isomorphisms of
`D21/BorelIso.lean` from the Borel subalgebra `0` (`D21/Main.lean`).

The data `IsoDataDk α α'` with `σ k = 0` (`exists_isoDataDk`), with `c = cD α`, `c' = cD α'`:

* `k = 0`: `σ = 1`, `a = 1`, `α' = α`;
* `k = 1`, `α ≠ -1`: `σ = (0 1)`, `a = (1, -(1+α), 1)`, `α' = -α/(1+α)`;
* `k = 1`, `α = -1`: `σ = (0 1)(0 2)` (`1 ↦ 0 ↦ 2 ↦ 1`), `a = (1, -1, 1)`, `α' = 0`;
* `k = 2`: `σ = (0 2)`, `a = 1`, `α' = -(1+α)`.

With `λ' = λ ∘ σ⁻¹`, `s' = s ∘ σ⁻¹` (so `s' 0 = s k`), the composite of `vermaMapDk` and
`vermaZeroDk` is an injective map `M_k(λ) → M(λ')` with `u v ↦ φ(u) v'`, sending primitive vectors
of weight `μ` to primitive vectors of weight `μ ∘ σ⁻¹`, `W_k(λ) v_λ⁺` to `τ W(λ') v_{λ'}⁺`
(`τ ≠ 0`; `transport_WDk`), and the hyperplane of `(k, λ, s)` to that of `(0, λ', s')`.
The weight of `W_k(λ) v_λ⁺` is `WDk_weight` (`D21/BorelWeight.lean`), the homomorphisms
`homVermaDk_eq_of_span`, `homVermaDk_eq_zero`.
-/
import OddSingularVector.D21.BorelVerma
import OddSingularVector.D21.BorelWeight

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K]

/-! ### The data -/

theorem swap_zero_one_two_Dk : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide

theorem swap_zero_two_one_Dk : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide

/-- `k = 0`: the identity. -/
def isoDataDk_zero (α : K) : IsoDataDk α α where
  σ := 1
  a := fun _ => 1
  ha := fun _ => one_ne_zero
  hc := fun i => by simp

/-- `k = 1`, `α ≠ -1`: `σ = (0 1)`, `α' = -α/(1+α)`. -/
def isoDataDk_one (α : K) (h : 1 + α ≠ 0) : IsoDataDk α (-α / (1 + α)) where
  σ := Equiv.swap 0 1
  a := ![1, -(1 + α), 1]
  ha := fun i => by
    have h' : -α + -1 ≠ 0 := fun e => h (by linear_combination -e)
    fin_cases i <;> simp [h']
  hc := fun i => by
    fin_cases i <;> simp [cD, Fin.prod_univ_three, swap_zero_one_two_Dk] <;> field_simp <;> ring

/-- `k = 1`, `α = -1`: `σ = (0 1)(0 2)`, `α' = 0`. -/
def isoDataDk_cyc : IsoDataDk (-1 : K) 0 where
  σ := Equiv.swap 0 1 * Equiv.swap 0 2
  a := ![1, -1, 1]
  ha := fun i => by fin_cases i <;> simp
  hc := fun i => by
    fin_cases i <;>
      simp [cD, Fin.prod_univ_three, Equiv.Perm.mul_apply, swap_zero_one_two_Dk,
        swap_zero_two_one_Dk]

/-- `k = 2`: `σ = (0 2)`, `α' = -(1+α)`. -/
def isoDataDk_two (α : K) : IsoDataDk α (-(1 + α)) where
  σ := Equiv.swap 0 2
  a := fun _ => 1
  ha := fun _ => one_ne_zero
  hc := fun i => by
    fin_cases i <;> simp [cD, swap_zero_two_one_Dk]

theorem isoDataDk_one_σ (α : K) (h : 1 + α ≠ 0) : (isoDataDk_one α h).σ 1 = 0 :=
  Equiv.swap_apply_right _ _

theorem isoDataDk_cyc_σ : (isoDataDk_cyc (K := K)).σ 1 = 0 := by
  show ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1) = 0
  decide

theorem isoDataDk_two_σ (α : K) : (isoDataDk_two α).σ 2 = 0 :=
  Equiv.swap_apply_right _ _

/-- **For every `α` and `k` there are data with `σ k = 0`.** -/
theorem exists_isoDataDk (α : K) (k : Fin 3) : ∃ (α' : K) (d : IsoDataDk α α'), d.σ k = 0 := by
  fin_cases k
  · exact ⟨α, isoDataDk_zero α, rfl⟩
  · by_cases h : 1 + α = 0
    · have e : α = -1 := by linear_combination h
      subst e
      exact ⟨0, isoDataDk_cyc, isoDataDk_cyc_σ⟩
    · exact ⟨_, isoDataDk_one α h, isoDataDk_one_σ α h⟩
  · exact ⟨_, isoDataDk_two α, isoDataDk_two_σ α⟩

/-! ### The transport to the Borel subalgebra `0` -/

section Transport

variable {α α' : K} (d : IsoDataDk α α') {k : Fin 3} (hk : d.σ k = 0) (lam : Fin 3 → K)

theorem hl_Dk : ∀ i, (lam ∘ d.σ.symm) (d.σ i) = lam i := fun i => by simp

include hk in
theorem s_zero_Dk {s : Fin 3 → Bool} (hs : s k = true) : (s ∘ d.σ.symm) 0 = true := by
  rw [Function.comp_apply, ← hk, Equiv.symm_apply_apply]
  exact hs

theorem transport_WDk (s : Fin 3 → Bool) :
    vermaZeroDk α' _ (vermaMapDk d hk (hl_Dk d lam) (WDk α k lam s • hwvDk α k lam))
      = tauDk d.a (fun i => !s i)
        • (WD α' (lam ∘ d.σ.symm) (s ∘ d.σ.symm) • hwvD α' (lam ∘ d.σ.symm)) := by
  rw [vermaMapDk_smul, vermaMapDk_hwvDk, phiDk_WDk d hk (hl_Dk d lam), map_smul,
    vermaZeroDk_hwvDk, WDk_zero, smul_assoc]

variable {lam} {s : Fin 3 → Bool}

include hk

theorem isPrimitiveDk_transport {w : VermaDk α k lam} (hw : IsPrimitiveDk α k w) :
    IsPrimitiveD α' (vermaZeroDk α' _ (vermaMapDk d hk (hl_Dk d lam) w)) :=
  (isPrimitiveDk_zero_iff _ _ _).mp (isPrimitiveDk_map d hk _ hw)

theorem hasWeightDk_transport {w : VermaDk α k lam} (hwt : HasWeightD α (shiftD lam s) w) :
    HasWeightD α' (shiftD (lam ∘ d.σ.symm) (s ∘ d.σ.symm))
      (vermaZeroDk α' _ (vermaMapDk d hk (hl_Dk d lam) w)) :=
  (hasWeightDk_zero_iff _ _ _ _).mp
    (hasWeightDk_map d hk _ (fun i => by simp [shiftD]) hwt)

theorem atypicalDk_transport_iff :
    AtypicalDk α k lam s ↔ AtypicalD α' (lam ∘ d.σ.symm) (s ∘ d.σ.symm) :=
  (atypicalDk_iff_map d hk (hl_Dk d lam) s).trans (atypicalDk_zero_iff _ _ _)

variable [CharZero K]

theorem primitive_of_isoDk (hs : s k = true) (hat : AtypicalDk α k lam s) :
    IsPrimitiveDk α k (WDk α k lam s • hwvDk α k lam) := by
  apply isPrimitiveDk_of_map d hk (hl_Dk d lam)
  rw [isPrimitiveDk_zero_iff, transport_WDk]
  have hP := WD_primitive α' (isPrimitiveD_hwvD α' _) (hasWeightD_hwvD α' _) (s_zero_Dk d hk hs)
    ((atypicalDk_transport_iff d hk).mp hat)
  intro g hg
  rw [genD_smul_comm_K, hP g hg, smul_zero]

theorem ne_zero_of_isoDk (hs : s k = true) : WDk α k lam s • hwvDk α k lam ≠ 0 := by
  intro h
  have e : vermaZeroDk α' _ (vermaMapDk d hk (hl_Dk d lam) (WDk α k lam s • hwvDk α k lam))
      = vermaZeroDk α' _ (vermaMapDk d hk (hl_Dk d lam) 0) := by rw [h]
  rw [transport_WDk, map_zero, map_zero, smul_eq_zero] at e
  rcases e with e | e
  · exact d.tau_ne_zero _ e
  · exact WD_ne_zero_of (fockModelD α') (s_zero_Dk d hk hs) _ e

theorem unique_of_isoDk (hs : s k = true) {w : VermaDk α k lam} (hw : IsPrimitiveDk α k w)
    (hwt : HasWeightD α (shiftD lam s) w) :
    ∃ c : K, w = algebraMap K (UD α) c • (WDk α k lam s • hwvDk α k lam) := by
  have hP := isPrimitiveDk_transport d hk hw
  obtain ⟨c, hc⟩ := inv_unique_of (fockModelD α') (s_zero_Dk d hk hs)
    (hasWeightDk_transport d hk hwt) (hP (.E 1) trivial) (hP (.E 2) trivial)
  refine ⟨c / tauDk d.a (fun i => !s i), ?_⟩
  apply vermaMapDk_injective d hk (hl_Dk d lam)
  apply (vermaZeroDk α' _).injective
  rw [hc, vermaMapDk_smul, AlgHom.commutes, map_smul, transport_WDk, algebraMap_smul, smul_smul,
    div_mul_cancel₀ _ (d.tau_ne_zero _)]

theorem off_of_isoDk (hs : s k = true) (hat : ¬ AtypicalDk α k lam s) {w : VermaDk α k lam}
    (hw : IsPrimitiveDk α k w) (hwt : HasWeightD α (shiftD lam s) w) : w = 0 := by
  have h0 := off_of (fockModelD α') (s_zero_Dk d hk hs)
    (fun h => hat ((atypicalDk_transport_iff d hk).mpr h)) (isPrimitiveDk_transport d hk hw)
    (hasWeightDk_transport d hk hwt)
  apply vermaMapDk_injective d hk (hl_Dk d lam)
  apply (vermaZeroDk α' _).injective
  rw [h0, map_zero, map_zero]

end Transport

/-! ### The statements, for every `α` -/

section All

variable [CharZero K] (α : K) (k : Fin 3) {s : Fin 3 → Bool} (hs : s k = true) (lam : Fin 3 → K)

include hs

theorem d21k_primitive_all (hlam : AtypicalDk α k lam s) :
    IsPrimitiveDk α k (WDk α k lam s • hwvDk α k lam) := by
  obtain ⟨α', d, hk⟩ := exists_isoDataDk α k
  exact primitive_of_isoDk d hk hs hlam

theorem d21k_ne_zero_all : WDk α k lam s • hwvDk α k lam ≠ 0 := by
  obtain ⟨α', d, hk⟩ := exists_isoDataDk α k
  exact ne_zero_of_isoDk d hk hs

theorem d21k_unique_all (w : VermaDk α k lam) (hw : IsPrimitiveDk α k w)
    (hwt : HasWeightD α (shiftD lam s) w) :
    ∃ c : K, w = algebraMap K (UD α) c • (WDk α k lam s • hwvDk α k lam) := by
  obtain ⟨α', d, hk⟩ := exists_isoDataDk α k
  exact unique_of_isoDk d hk hs hw hwt

theorem d21k_hom_all (hlam : AtypicalDk α k lam s) :
    ∃ f : VermaDk α k (shiftD lam s) →ₗ[UD α] VermaDk α k lam, f ≠ 0 ∧
      ∀ g : VermaDk α k (shiftD lam s) →ₗ[UD α] VermaDk α k lam,
        ∃ c : K, ∀ x, g x = algebraMap K (UD α) c • f x :=
  homVermaDk_eq_of_span lam (shiftD lam s) (d21k_primitive_all α k hs lam hlam)
    (WDk_weight α k (hasWeightD_hwvDk α k lam) s) (d21k_ne_zero_all α k hs lam)
    (fun w hw hwt => d21k_unique_all α k hs lam w hw hwt)

theorem d21k_off_all (hlam : ¬ AtypicalDk α k lam s) (w : VermaDk α k lam)
    (hw : IsPrimitiveDk α k w) (hwt : HasWeightD α (shiftD lam s) w) : w = 0 := by
  obtain ⟨α', d, hk⟩ := exists_isoDataDk α k
  exact off_of_isoDk d hk hs hlam hw hwt

theorem d21k_hom_off_all (hlam : ¬ AtypicalDk α k lam s)
    (f : VermaDk α k (shiftD lam s) →ₗ[UD α] VermaDk α k lam) : f = 0 :=
  homVermaDk_eq_zero lam (shiftD lam s) (fun w hw hwt => d21k_off_all α k hs lam hlam w hw hwt) f

end All

end OddSingularVector
