/-
The Fock model of `D21/Model.lean` as a family of models with `λ`-independent lowering operators
(`fockModelD`), so that the results of `D21/Final.lean` apply: for every field of characteristic
zero and every `α`, for the four odd positive roots `β = ε_1 ± ε_2 ± ε_3` of the Borel subalgebra
with simple roots `ε_1 - ε_2 - ε_3`, `2ε_2`, `2ε_3`:

* `WD_weight`, `WD_primitive` (`D21/Exist.lean`): `W(λ) v_λ⁺` has weight `λ - β` and is annihilated
  by `n⁺` on the hyperplane;
* `WD_ne_zero_of`: it is never zero;
* `inv_unique_of`: it spans the vectors of weight `λ - β` annihilated by `E 1`, `E 2`;
* `off_of`: off the hyperplane there is no non-zero vector of weight `λ - β` annihilated by `n⁺`;
* `homD_eq_of_span`, `hom_eq_zero_of_primitiveD`: the homomorphisms of Verma modules.
-/
import OddSingularVector.D21.Final
import OddSingularVector.D21.Model

namespace OddSingularVector

universe u

variable {K : Type u} [Field K] [CharZero K]

/-- The Fock model of `gl(9|8)`, restricted to `D(2,1;α)` along the adjoint representation. -/
noncomputable def fockModelD (α : K) : LowModelD α (Fock K DimD 0) where
  ρ := repD α
  f₀ := vac
  ne := vac_ne_zero
  pos lam _ hx := repD_vac_pos α lam hx
  wt lam i := repD_vac_H α lam i
  lowF lam lam' i := repD_low_F α lam lam' i
  lowV lam lam' _ ht := repD_low_V α lam lam' ht

end OddSingularVector
