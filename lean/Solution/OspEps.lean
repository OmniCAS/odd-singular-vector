/-
Solution file for `comparator`: the statements of `Challenge/OspEps.lean` (the Borel subalgebra (II)
of `osp(2M|2N)`, in which the `ε`'s come first, and the roots `β = ε_p ± δ_q`), proved by the
development in `OddSingularVector/OSPE/` (`OSPE/Main.lean`): the weight in any module
(`OSPE/Weight.lean`); annihilation by `n⁺` on the hyperplane from the product of the shifted
Casimir operators of `gl(M)` and `sp(2N)` and Lemma A (`OSPE/ChainFormula.lean`,
`OSPE/LemmaA.lean`); non-vanishing from the top term in the model (`OSPE/ChainTop.lean`);
uniqueness from the leading terms of the vectors of `ε`-degree `-1` (`OSPE/Unique.lean`); off the
hyperplane from the Casimir operator (`OSPE/Off.lean`).
-/
import OddSingularVector.OSPE.Main
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-! ### The roots `β = ε_p + δ_q` -/

/-- The chain-sum vector for `β = ε_p + δ_q` has weight `λ - β`. -/
theorem eps_plus_weight {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) :
    HasWeightO ℂ false (shiftPlus lam d e) (chainE lam (some (true, d)) e • hwvE lam) :=
  chainE_plus_weight lam

/-- On the hyperplane the chain-sum vector for `β = ε_p + δ_q` is annihilated by `n⁺`. -/
theorem eps_plus_primitive {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalPlusE lam e d) :
    IsPrimitiveE ℂ N M (chainE lam (some (true, d)) e • hwvE lam) :=
  chainE_plus_primitive lam he hd hlam

/-- The chain-sum vector for `β = ε_p + δ_q` is never zero. -/
theorem eps_plus_ne_zero {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) : chainE lam (some (true, d)) e • hwvE lam ≠ 0 :=
  chainE_ne_zeroE lam (td_mem_SeE hd true) he

/-- On the hyperplane the chain-sum vector for `β = ε_p + δ_q` spans. -/
theorem eps_plus_unique {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalPlusE lam e d) (w : VermaE lam)
    (hw : IsPrimitiveE ℂ N M w) (hwt : HasWeightO ℂ false (shiftPlus lam d e) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ false N M) c • (chainE lam (some (true, d)) e • hwvE lam) := by
  obtain ⟨c, hc⟩ := chainE_plus_unique lam he hd hlam hw hwt
  exact ⟨c, by rw [algebraMap_smul]; exact hc⟩

/-- **`Hom_g(M(λ - β), M(λ)) = ℂ` on the hyperplane, `β = ε_p + δ_q`.** -/
theorem eps_plus_hom {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalPlusE lam e d) :
    ∃ f : VermaE (shiftPlus lam d e) →ₗ[UO ℂ false N M] VermaE lam, f ≠ 0 ∧
      ∀ g : VermaE (shiftPlus lam d e) →ₗ[UO ℂ false N M] VermaE lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ false N M) c • f x := by
  obtain ⟨f, hf, huq⟩ := chainE_plus_hom lam he hd hlam
  refine ⟨f, hf, fun g => ?_⟩
  obtain ⟨c, hc⟩ := huq g
  exact ⟨c, fun x => by rw [algebraMap_smul]; exact hc x⟩

/-- Off the hyperplane there is no singular vector of weight `λ - (ε_p + δ_q)`. -/
theorem eps_plus_off {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : ¬ AtypicalPlusE lam e d) (w : VermaE lam)
    (hw : IsPrimitiveE ℂ N M w) (hwt : HasWeightO ℂ false (shiftPlus lam d e) w) : w = 0 :=
  primitiveE_eq_zero_plus lam he hd hlam hw hwt

/-- Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0` for `β = ε_p + δ_q`. -/
theorem eps_hom_plus_off {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : ¬ AtypicalPlusE lam e d)
    (f : VermaE (shiftPlus lam d e) →ₗ[UO ℂ false N M] VermaE lam) : f = 0 :=
  homE_eq_zero_of_primitive lam _
    (fun _ hw hwt => primitiveE_eq_zero_plus lam he hd hlam hw hwt) f

/-! ### The roots `β = ε_p - δ_q` -/

/-- The chain-sum vector for `β = ε_p - δ_q` has weight `λ - β`. -/
theorem eps_minus_weight {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) :
    HasWeightO ℂ false (shift lam e d) (chainE lam (some (false, d)) e • hwvE lam) :=
  chainE_minus_weight lam

/-- On the hyperplane the chain-sum vector for `β = ε_p - δ_q` is annihilated by `n⁺`. -/
theorem eps_minus_primitive {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalMinusE lam e d) :
    IsPrimitiveE ℂ N M (chainE lam (some (false, d)) e • hwvE lam) :=
  chainE_minus_primitive lam he hd hlam

/-- The chain-sum vector for `β = ε_p - δ_q` is never zero. -/
theorem eps_minus_ne_zero {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) : chainE lam (some (false, d)) e • hwvE lam ≠ 0 :=
  chainE_ne_zeroE lam (td_mem_SeE hd false) he

/-- On the hyperplane the chain-sum vector for `β = ε_p - δ_q` spans. -/
theorem eps_minus_unique {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalMinusE lam e d) (w : VermaE lam)
    (hw : IsPrimitiveE ℂ N M w) (hwt : HasWeightO ℂ false (shift lam e d) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ false N M) c • (chainE lam (some (false, d)) e • hwvE lam) := by
  obtain ⟨c, hc⟩ := chainE_minus_unique lam he hd hlam hw hwt
  exact ⟨c, by rw [algebraMap_smul]; exact hc⟩

/-- **`Hom_g(M(λ - β), M(λ)) = ℂ` on the hyperplane, `β = ε_p - δ_q`.** -/
theorem eps_minus_hom {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalMinusE lam e d) :
    ∃ f : VermaE (shift lam e d) →ₗ[UO ℂ false N M] VermaE lam, f ≠ 0 ∧
      ∀ g : VermaE (shift lam e d) →ₗ[UO ℂ false N M] VermaE lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ false N M) c • f x := by
  obtain ⟨f, hf, huq⟩ := chainE_minus_hom lam he hd hlam
  refine ⟨f, hf, fun g => ?_⟩
  obtain ⟨c, hc⟩ := huq g
  exact ⟨c, fun x => by rw [algebraMap_smul]; exact hc x⟩

/-- Off the hyperplane there is no singular vector of weight `λ - (ε_p - δ_q)`. -/
theorem eps_minus_off {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : ¬ AtypicalMinusE lam e d) (w : VermaE lam)
    (hw : IsPrimitiveE ℂ N M w) (hwt : HasWeightO ℂ false (shift lam e d) w) : w = 0 :=
  primitiveE_eq_zero_minus lam he hd hlam hw hwt

/-- Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0` for `β = ε_p - δ_q`. -/
theorem eps_hom_minus_off {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : ¬ AtypicalMinusE lam e d)
    (f : VermaE (shift lam e d) →ₗ[UO ℂ false N M] VermaE lam) : f = 0 :=
  homE_eq_zero_of_primitive lam _
    (fun _ hw hwt => primitiveE_eq_zero_minus lam he hd hlam hw hwt) f

end OddSingularVector
