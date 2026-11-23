/-
Solution file for `comparator`: the statements of `Challenge/D21Borel.lean` (the three Borel
subalgebras `k = 0, 1, 2` of `D(2,1;α)` with one odd simple root, `ε_{k+1} - ε_i - ε_j` first), proved
by the development in `OddSingularVector/D21/Borel*.lean`:

* `D21/BorelIso.lean`: for a permutation `σ` of the three copies of `sl(2)` and non-zero scalars `a`
  with `c_i = (∏ a) c'_{σ i}` (`c = cD α`, `c' = cD α'`), the map `E i ↦ a_i E'(σ i)`,
  `F i ↦ a_i⁻¹ F'(σ i)`, `H i ↦ H'(σ i)`, `V s ↦ τ_s V'(s ∘ σ⁻¹)` is an isomorphism
  `UD α ≃ₐ UD α'`;
* `D21/BorelVerma.lean`: for `σ k = 0` it carries `M_k(λ)` to `M(λ ∘ σ⁻¹)`, primitive vectors and
  weights to primitive vectors and weights, the hyperplane of `k` to that of `0`, and `W_k(λ)` to a
  non-zero multiple of `W(λ ∘ σ⁻¹)`;
* `D21/BorelWeight.lean`: the weight of `W_k(λ) v_λ⁺` directly (every `k`, `α`), and the
  homomorphisms of Verma modules;
* `D21/BorelMain.lean`: the data (`k = 1`: `σ = (0 1)`, `α' = -α/(1+α)` for `α ≠ -1`, and
  `σ = (0 1)(0 2)`, `α' = 0` for `α = -1`; `k = 2`: `σ = (0 2)`, `α' = -(1+α)`), and the statements of
  `Challenge/D21.lean` for `α'` (`D21/Main.lean`) transported back.

The hypotheses `α ≠ 0`, `α ≠ -1` are not used: the statements hold for every `α`
(`d21k_*_all`, for every field of characteristic zero).
-/
import OddSingularVector.Defs.D21Borel
import OddSingularVector.D21.BorelMain
import Mathlib.Basic.Complex.Basic

set_option linter.unusedVariables false

namespace OddSingularVector

/-- `W(λ) v_λ⁺` has weight `λ - β`. -/
theorem d21k_weight (α : ℂ) (k : Fin 3) (s : Fin 3 → Bool) (hs : s k = true) (lam : Fin 3 → ℂ) :
    HasWeightD α (shiftD lam s) (WDk α k lam s • hwvDk α k lam) :=
  WDk_weight α k (hasWeightD_hwvDk α k lam) s

/-- On the hyperplane `W(λ) v_λ⁺` is annihilated by `n⁺`. -/
theorem d21k_primitive (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (k : Fin 3) (s : Fin 3 → Bool)
    (hs : s k = true) (lam : Fin 3 → ℂ) (hlam : AtypicalDk α k lam s) :
    IsPrimitiveDk α k (WDk α k lam s • hwvDk α k lam) :=
  d21k_primitive_all α k hs lam hlam

/-- `W(λ) v_λ⁺` is never zero. -/
theorem d21k_ne_zero (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (k : Fin 3) (s : Fin 3 → Bool)
    (hs : s k = true) (lam : Fin 3 → ℂ) :
    WDk α k lam s • hwvDk α k lam ≠ 0 :=
  d21k_ne_zero_all α k hs lam

/-- On the hyperplane `W(λ) v_λ⁺` spans the vectors of weight `λ - β` annihilated by `n⁺`. -/
theorem d21k_unique (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (k : Fin 3) (s : Fin 3 → Bool)
    (hs : s k = true) (lam : Fin 3 → ℂ) (hlam : AtypicalDk α k lam s) (w : VermaDk α k lam)
    (hw : IsPrimitiveDk α k w) (hwt : HasWeightD α (shiftD lam s) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UD α) c • (WDk α k lam s • hwvDk α k lam) :=
  d21k_unique_all α k hs lam w hw hwt

/-- **`Hom_g(M(λ - β), M(λ)) = ℂ` on the hyperplane.** -/
theorem d21k_hom (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (k : Fin 3) (s : Fin 3 → Bool)
    (hs : s k = true) (lam : Fin 3 → ℂ) (hlam : AtypicalDk α k lam s) :
    ∃ f : VermaDk α k (shiftD lam s) →ₗ[UD α] VermaDk α k lam, f ≠ 0 ∧
      ∀ g : VermaDk α k (shiftD lam s) →ₗ[UD α] VermaDk α k lam,
        ∃ c : ℂ, ∀ x, g x = algebraMap ℂ (UD α) c • f x :=
  d21k_hom_all α k hs lam hlam

/-- Off the hyperplane there is no non-zero vector of weight `λ - β` annihilated by `n⁺`. -/
theorem d21k_off (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (k : Fin 3) (s : Fin 3 → Bool)
    (hs : s k = true) (lam : Fin 3 → ℂ) (hlam : ¬ AtypicalDk α k lam s) (w : VermaDk α k lam)
    (hw : IsPrimitiveDk α k w) (hwt : HasWeightD α (shiftD lam s) w) : w = 0 :=
  d21k_off_all α k hs lam hlam w hw hwt

/-- Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0`. -/
theorem d21k_hom_off (α : ℂ) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (k : Fin 3) (s : Fin 3 → Bool)
    (hs : s k = true) (lam : Fin 3 → ℂ) (hlam : ¬ AtypicalDk α k lam s)
    (f : VermaDk α k (shiftD lam s) →ₗ[UD α] VermaDk α k lam) : f = 0 :=
  d21k_hom_off_all α k hs lam hlam f

end OddSingularVector
