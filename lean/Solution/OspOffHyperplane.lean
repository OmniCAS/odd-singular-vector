/-
Solution file for `comparator`: the statements of `Challenge/OspOffHyperplane.lean`, proved by the
development in `OddSingularVector/` (`OSP/OffHyperplane.lean`: the Casimir-type operator acts on
the image of `M(λ)` in the model by the scalar of `λ` and on a primitive vector of weight `μ` by
the scalar of `μ`; the two differ by `-4` times the left-hand side of the atypicality condition).
-/
import OddSingularVector.OSP.OffHyperplane
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-! ### Vectors -/

/-- **Off the hyperplane there is no singular vector of weight `λ - (δ_s + ε_t)`.** -/
theorem sing_plus_off {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : ¬ AtypicalPlus odd lam p q)
    (w : VermaO odd lam) (hw : IsPrimitiveO ℂ odd N M w)
    (hwt : HasWeightO ℂ odd (shiftPlus lam p q) w) : w = 0 :=
  primitive_eq_zero_plus odd lam hp hq hlam hw hwt

/-- **Off the hyperplane there is no singular vector of weight `λ - (δ_s - ε_t)`.** -/
theorem sing_minus_off {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : ¬ Atypical lam p q)
    (w : VermaO odd lam) (hw : IsPrimitiveO ℂ odd N M w)
    (hwt : HasWeightO ℂ odd (shift lam p q) w) : w = 0 :=
  primitive_eq_zero_minus odd lam hp hq hlam hw hwt

/-- **Off the hyperplane there is no singular vector of weight `λ - δ_s`** (`osp(2M+1|2N)`,
every `M ≥ 0`). -/
theorem sing_zero_off {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N) (lam : Idx N M → ℂ)
    (hlam : ¬ AtypicalZero lam p) (w : VermaO true lam) (hw : IsPrimitiveO ℂ true N M w)
    (hwt : HasWeightO ℂ true (shiftZero lam p) w) : w = 0 :=
  primitive_eq_zero_zero lam hp hlam hw hwt

/-! ### Homomorphisms -/

/-- **Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0` for `β = δ_s + ε_t`.** -/
theorem hom_plus_off {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : ¬ AtypicalPlus odd lam p q)
    (f : VermaO odd (shiftPlus lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam) : f = 0 :=
  hom_eq_zero_of_primitive odd lam _
    (fun _ hw hwt => primitive_eq_zero_plus odd lam hp hq hlam hw hwt) f

/-- **Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0` for `β = δ_s - ε_t`.** -/
theorem hom_minus_off {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : ¬ Atypical lam p q)
    (f : VermaO odd (shift lam p q) →ₗ[UO ℂ odd N M] VermaO odd lam) : f = 0 :=
  hom_eq_zero_of_primitive odd lam _
    (fun _ hw hwt => primitive_eq_zero_minus odd lam hp hq hlam hw hwt) f

/-- **Off the hyperplane `Hom_g(M(λ - δ_s), M(λ)) = 0`** (`osp(2M+1|2N)`, every `M ≥ 0`). -/
theorem hom_zero_off {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N) (lam : Idx N M → ℂ)
    (hlam : ¬ AtypicalZero lam p)
    (f : VermaO true (shiftZero lam p) →ₗ[UO ℂ true N M] VermaO true lam) : f = 0 :=
  hom_eq_zero_of_primitive true lam _
    (fun _ hw hwt => primitive_eq_zero_zero lam hp hlam hw hwt) f

end OddSingularVector
