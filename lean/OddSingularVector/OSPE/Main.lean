/-
The statements of `Challenge/OspEps.lean` (Borel subalgebra (II) of `osp(2M|2N)`, roots
`β = ε_p ± δ_q`), over any field of characteristic zero.

* `chainE_family`: the chain-sum vector of the Verma module is a family `∑_c f_c Qu(P c) v` whose
  vector in the model is `chainE · vac`.
* `chainE_primitive`: if the Casimir scalars of `λ` and of the weight `μ` of the chain-sum vector
  agree, it is annihilated by the positive generators (Lemma A, `lemmaAE`, with the equations of
  `g_0` from `ThFE_chainE_g0`).
* `chainE_ne_zeroE`: it is never zero (`repE_chainE_ne_zero`).
* `chainE_plus_*`, `chainE_minus_*`: the statements for the two kinds of roots; uniqueness by
  `primitiveE_unique`, homomorphisms by `homE_eq_of_span`, off the hyperplane by
  `primitiveE_eq_zero_plus`, `primitiveE_eq_zero_minus`.
-/
import OddSingularVector.OSPE.LemmaA
import OddSingularVector.OSPE.ChainTop
import OddSingularVector.OSPE.Unique
import OddSingularVector.OSPE.Spec
import OddSingularVector.OSPE.Off
import OddSingularVector.OSPE.Hom

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The chain-sum vector in the Verma module -/

theorem chainE_family [CharZero K] (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {e : Idx N M} (he : N ≤ (e : ℕ)) :
    ∃ P : LOE N M → MvPolynomial (LEE N M) K,
      chainE lam i₀ e • hwvE lam = ∑ c, (gen K false c.1 * QuE K (P c)) • hwvE lam ∧
      WofE lam P = repE lam (chainE lam i₀ e) vac := by
  obtain ⟨P, hP⟩ := ZsE_neg_one_form lam (chainE_mem_ZsE lam hi he)
  refine ⟨P, hP, ?_⟩
  have h := congrArg (vermaEToModel lam) hP
  rw [vermaEToModel_smul_hwvE, vermaEToModel_familyE] at h
  exact ((toModelE lam).injective h).symm

/-- **On the hyperplane the chain-sum vector is annihilated by `n⁺`.** -/
theorem chainE_primitive [CharZero K] (lam mu : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {e : Idx N M} (he : N ≤ (e : ℕ))
    (hwt : HasWeightO K false mu (chainE lam i₀ e • hwvE lam))
    (hH : HvalE (Sall false) (hatv lam) = HvalE (Sall false) (hatv mu)) :
    IsPrimitiveE K N M (chainE lam i₀ e • hwvE lam) := by
  obtain ⟨P, hP, hW⟩ := chainE_family lam hi he
  have hwt' : ∀ a, ThetaE lam (mat K false (.T a a)) (WofE lam P) = mu a • WofE lam P := by
    intro a
    rw [hW]
    exact model_of_hasWeightE lam mu _ hwt a
  have hg0 : ∀ j i : IdxO N M, j ∈ Sall false → i ∈ Sall false → posE j < posE i →
      dE j = dE i → ThFE lam j i (WofE lam P) = 0 := by
    intro j i hj hi' hlt hd
    rw [hW]
    exact ThFE_chainE_g0 lam hi he hj hi' hlt hd
  intro g hg
  have hZ := gen_ZsE lam g (chainE_mem_ZsE lam hi he)
  refine inj_ZsE lam (by have := gdegE_pos hg; omega) hZ ?_
  rw [map_smul, vermaEToModel_smul_hwvE, gen_smul_toModelE, ← hW,
    lemmaAE lam mu P hwt' hg0 hH g hg, map_zero]

/-- **The chain-sum vector is never zero.** -/
theorem chainE_ne_zeroE [CharZero K] (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {e : Idx N M} (he : N ≤ (e : ℕ)) :
    chainE lam i₀ e • hwvE lam ≠ 0 := by
  intro h
  have h1 := congrArg (vermaEToModel lam) h
  rw [vermaEToModel_smul_hwvE, map_zero] at h1
  exact repE_chainE_ne_zero lam hi he
    ((toModelE lam).injective (h1.trans (map_zero _).symm))

/-! ### The two kinds of roots -/

theorem td_mem_SeE {d : Idx N M} (hd : (d : ℕ) < N) (b : Bool) :
    (some (b, d) : IdxO N M) ∈ (SeE : Finset (IdxO N M)) := mem_SeE.mpr ⟨b, d, rfl, hd⟩

theorem HvalE_eq_of_zero [CharZero K] {a b c : K} (h : a - b = 4 * c) (hc : c = 0) : a = b := by
  rw [hc, mul_zero] at h
  exact sub_eq_zero.mp h

theorem chainE_plus_primitive [CharZero K] (lam : Idx N M → K) {e d : Idx N M}
    (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N) (hat : AtypicalPlusE lam e d) :
    IsPrimitiveE K N M (chainE lam (some (true, d)) e • hwvE lam) :=
  chainE_primitive lam _ (td_mem_SeE hd true) he (chainE_plus_weight lam)
    (HvalE_eq_of_zero (HvalE_shiftPlus lam he hd) hat)

theorem chainE_minus_primitive [CharZero K] (lam : Idx N M → K) {e d : Idx N M}
    (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N) (hat : AtypicalMinusE lam e d) :
    IsPrimitiveE K N M (chainE lam (some (false, d)) e • hwvE lam) :=
  chainE_primitive lam _ (td_mem_SeE hd false) he (chainE_minus_weight lam)
    (HvalE_eq_of_zero (HvalE_shift lam he hd) hat)

theorem chainE_plus_unique [CharZero K] (lam : Idx N M → K) {e d : Idx N M}
    (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N) (hat : AtypicalPlusE lam e d) {w : VermaE lam}
    (hw : IsPrimitiveE K N M w) (hwt : HasWeightO K false (shiftPlus lam d e) w) :
    ∃ c : K, w = c • (chainE lam (some (true, d)) e • hwvE lam) :=
  primitiveE_unique lam _ (lamDE_shiftPlus lam hd he) hw hwt
    (chainE_plus_primitive lam he hd hat) (chainE_plus_weight lam)
    (chainE_ne_zeroE lam (td_mem_SeE hd true) he)

theorem chainE_minus_unique [CharZero K] (lam : Idx N M → K) {e d : Idx N M}
    (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N) (hat : AtypicalMinusE lam e d) {w : VermaE lam}
    (hw : IsPrimitiveE K N M w) (hwt : HasWeightO K false (shift lam e d) w) :
    ∃ c : K, w = c • (chainE lam (some (false, d)) e • hwvE lam) :=
  primitiveE_unique lam _ (lamDE_shift lam hd he) hw hwt
    (chainE_minus_primitive lam he hd hat) (chainE_minus_weight lam)
    (chainE_ne_zeroE lam (td_mem_SeE hd false) he)

theorem chainE_plus_hom [CharZero K] (lam : Idx N M → K) {e d : Idx N M}
    (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N) (hat : AtypicalPlusE lam e d) :
    ∃ f : VermaE (shiftPlus lam d e) →ₗ[UO K false N M] VermaE lam, f ≠ 0 ∧
      ∀ g : VermaE (shiftPlus lam d e) →ₗ[UO K false N M] VermaE lam,
        ∃ c : K, ∀ x, g x = c • f x :=
  homE_eq_of_span lam _ (chainE_plus_primitive lam he hd hat) (chainE_plus_weight lam)
    (chainE_ne_zeroE lam (td_mem_SeE hd true) he)
    (fun _ hw hwt => chainE_plus_unique lam he hd hat hw hwt)

theorem chainE_minus_hom [CharZero K] (lam : Idx N M → K) {e d : Idx N M}
    (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N) (hat : AtypicalMinusE lam e d) :
    ∃ f : VermaE (shift lam e d) →ₗ[UO K false N M] VermaE lam, f ≠ 0 ∧
      ∀ g : VermaE (shift lam e d) →ₗ[UO K false N M] VermaE lam,
        ∃ c : K, ∀ x, g x = c • f x :=
  homE_eq_of_span lam _ (chainE_minus_primitive lam he hd hat) (chainE_minus_weight lam)
    (chainE_ne_zeroE lam (td_mem_SeE hd false) he)
    (fun _ hw hwt => chainE_minus_unique lam he hd hat hw hwt)

end OddSingularVector
