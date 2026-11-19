/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, the results of the paper (`paper/main.tex`, Theorems 1.1 and 1.2)
for `osp(2M|2N)` with the Borel subalgebra (II), in which the `ε`'s come first:

  `ε_1 ≺ ⋯ ≺ ε_M ≺ δ_1 ≺ ⋯ ≺ δ_N ≺ δ̄_N ≺ ⋯ ≺ δ̄_1 ≺ ε̄_M ≺ ⋯ ≺ ε̄_1`,

with the odd simple root `ε_M - δ_1`. The odd positive roots are `β = ε_p + δ_q` and
`β = ε_p - δ_q`; `e = N + p - 1` is the position of `ε_p` and `d = q - 1` that of `δ_q` (**the
numbering of the `δ`'s differs from the files of the Borel subalgebra (I)**, see
`Defs/OSPEps.lean`). The weights `λ - β` are written with the functions of `Defs/OSP.lean` and
`Defs/GL.lean`, whose documentation refers to the Borel subalgebra (I): here `shiftPlus lam d e`
(`λ - (ε_p + δ_q)`) subtracts `1` at `d` and at `e`, and `shift lam e d` (`λ - (ε_p - δ_q)`)
subtracts `1` at `e` and adds `1` at `d`. For each of the two kinds of roots:

* `*_weight`: the chain-sum vector `chainE • v_λ⁺` has weight `λ - β` (every `λ`);
* `*_primitive`: if `2 (λ + ρ, β) = (β, β)`, it is annihilated by `n⁺`;
* `*_ne_zero`: it is never zero;
* `*_unique`: if `2 (λ + ρ, β) = (β, β)`, every vector of weight `λ - β` annihilated by `n⁺` is a
  multiple of it;
* `*_hom`: then `Hom_g(M(λ - β), M(λ)) = ℂ`;
* `*_off`, `eps_hom_*_off`: if `2 (λ + ρ, β) ≠ (β, β)`, there is no non-zero such vector and every
  homomorphism `M(λ - β) → M(λ)` is zero.

Everything the statements depend on is in `OddSingularVector/Defs/OSPEps.lean`,
`OddSingularVector/Defs/OSPChain.lean`, `OddSingularVector/Defs/OSP.lean`,
`OddSingularVector/Defs/GL.lean` and Mathlib.
-/
import OddSingularVector.Defs.OSPEps
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-! ### The roots `β = ε_p + δ_q` -/

/-- The chain-sum vector for `β = ε_p + δ_q` has weight `λ - β`. -/
theorem eps_plus_weight {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) :
    HasWeightO ℂ false (shiftPlus lam d e) (chainE lam (some (true, d)) e • hwvE lam) := by
  sorry

/-- On the hyperplane the chain-sum vector for `β = ε_p + δ_q` is annihilated by `n⁺`. -/
theorem eps_plus_primitive {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalPlusE lam e d) :
    IsPrimitiveE ℂ N M (chainE lam (some (true, d)) e • hwvE lam) := by
  sorry

/-- The chain-sum vector for `β = ε_p + δ_q` is never zero. -/
theorem eps_plus_ne_zero {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) : chainE lam (some (true, d)) e • hwvE lam ≠ 0 := by
  sorry

/-- On the hyperplane the chain-sum vector for `β = ε_p + δ_q` spans. -/
theorem eps_plus_unique {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalPlusE lam e d) (w : VermaE lam)
    (hw : IsPrimitiveE ℂ N M w) (hwt : HasWeightO ℂ false (shiftPlus lam d e) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ false N M) c • (chainE lam (some (true, d)) e • hwvE lam) := by
  sorry

/-- **`Hom_g(M(λ - β), M(λ)) = ℂ` on the hyperplane, `β = ε_p + δ_q`.** -/
theorem eps_plus_hom {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalPlusE lam e d) :
    ∃ f : VermaE (shiftPlus lam d e) →ₗ[UO ℂ false N M] VermaE lam, f ≠ 0 ∧
      ∀ g : VermaE (shiftPlus lam d e) →ₗ[UO ℂ false N M] VermaE lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ false N M) c • f x := by
  sorry

/-- Off the hyperplane there is no singular vector of weight `λ - (ε_p + δ_q)`. -/
theorem eps_plus_off {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : ¬ AtypicalPlusE lam e d) (w : VermaE lam)
    (hw : IsPrimitiveE ℂ N M w) (hwt : HasWeightO ℂ false (shiftPlus lam d e) w) : w = 0 := by
  sorry

/-- Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0` for `β = ε_p + δ_q`. -/
theorem eps_hom_plus_off {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : ¬ AtypicalPlusE lam e d)
    (f : VermaE (shiftPlus lam d e) →ₗ[UO ℂ false N M] VermaE lam) : f = 0 := by
  sorry

/-! ### The roots `β = ε_p - δ_q` -/

/-- The chain-sum vector for `β = ε_p - δ_q` has weight `λ - β`. -/
theorem eps_minus_weight {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) :
    HasWeightO ℂ false (shift lam e d) (chainE lam (some (false, d)) e • hwvE lam) := by
  sorry

/-- On the hyperplane the chain-sum vector for `β = ε_p - δ_q` is annihilated by `n⁺`. -/
theorem eps_minus_primitive {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalMinusE lam e d) :
    IsPrimitiveE ℂ N M (chainE lam (some (false, d)) e • hwvE lam) := by
  sorry

/-- The chain-sum vector for `β = ε_p - δ_q` is never zero. -/
theorem eps_minus_ne_zero {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) : chainE lam (some (false, d)) e • hwvE lam ≠ 0 := by
  sorry

/-- On the hyperplane the chain-sum vector for `β = ε_p - δ_q` spans. -/
theorem eps_minus_unique {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalMinusE lam e d) (w : VermaE lam)
    (hw : IsPrimitiveE ℂ N M w) (hwt : HasWeightO ℂ false (shift lam e d) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ false N M) c • (chainE lam (some (false, d)) e • hwvE lam) := by
  sorry

/-- **`Hom_g(M(λ - β), M(λ)) = ℂ` on the hyperplane, `β = ε_p - δ_q`.** -/
theorem eps_minus_hom {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : AtypicalMinusE lam e d) :
    ∃ f : VermaE (shift lam e d) →ₗ[UO ℂ false N M] VermaE lam, f ≠ 0 ∧
      ∀ g : VermaE (shift lam e d) →ₗ[UO ℂ false N M] VermaE lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UO ℂ false N M) c • f x := by
  sorry

/-- Off the hyperplane there is no singular vector of weight `λ - (ε_p - δ_q)`. -/
theorem eps_minus_off {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : ¬ AtypicalMinusE lam e d) (w : VermaE lam)
    (hw : IsPrimitiveE ℂ N M w) (hwt : HasWeightO ℂ false (shift lam e d) w) : w = 0 := by
  sorry

/-- Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0` for `β = ε_p - δ_q`. -/
theorem eps_hom_minus_off {N M : ℕ} (e d : Idx N M) (he : N ≤ (e : ℕ)) (hd : (d : ℕ) < N)
    (lam : Idx N M → ℂ) (hlam : ¬ AtypicalMinusE lam e d)
    (f : VermaE (shift lam e d) →ₗ[UO ℂ false N M] VermaE lam) : f = 0 := by
  sorry

end OddSingularVector
