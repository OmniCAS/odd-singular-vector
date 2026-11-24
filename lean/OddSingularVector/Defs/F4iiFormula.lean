/-
Trusted definitions for the explicit singular vectors of `F(4)` with the Borel subalgebra of row (ii) of
Table 3 (Definition 8.6 of the paper `paper/main.tex`, Section 8.3), on top of `Defs/F4ii.lean`,
`Defs/F4Formula.lean` and `Defs/F4.lean`, which are not changed.

Here the grading is by twice the coefficient of `ε_1`: `g₀ = sl(2) ⊕ so(5) ⊕ ℂ T_{0,0}`, where `sl(2)` is
spanned by `E`, `F`, `H` (the roots `±δ`) and `so(5) ⊂ so(7)` by the basis elements of `so(7)` whose indices
are not `0` (`IsB2`; the roots `±ε_2 ± ε_3`, `±ε_2`, `±ε_3`). `g₋₁` is spanned by the `V t d'` with
`t 0 = false`; it is `ℂ² ⊠ ℂ⁴`, with `ℂ⁴` the spin module of `so(5)`. So `σ = 2` and the formula uses two
Casimir elements.

* `casA1 = ½ H² + E F + F E`: the Casimir element of `sl(2)` for the trace form of `ℂ²`
  (`tr(H H) = 2`, `tr(E F) = 1`). `cvalA1 μ = (μ_3² + 2 μ_3) / 2`, `μ_3 = μ(H)`: its eigenvalue on a vector
  of weight `μ` annihilated by `E`.
* `casB2`: the Casimir element of `so(5)` for the restriction of the trace form of the spin module of `so(7)`
  used in `Defs/F4Formula.lean` (on `so(5)` it is the trace form of the `so(5)`-module `g₋₁`): the terms of
  `casB7` whose indices are not `0`. `cvalB2 μ = (μ_1² + μ_2² + 3 μ_1 + μ_2) / 2`: its eigenvalue on a vector
  of weight `μ` annihilated by the positive root vectors of `so(5)` (`ρ_{so(5)} = (3/2, 1/2)`).
  The statements of `Challenge/F4iiFormula.lean` certify that `casA1` and `casB2` commute with `sl(2)`,
  respectively `so(5)`, and act by these scalars.
* The weight of `V t d'` is `rootFii K t d'` of `Defs/F4ii.lean`, `(±½, ±½, ±½, ±1)` (the formula there is
  the weight of `V t d'` for every `t`).
* Let `β` be the odd positive root of `V s d`, `s 0 = true`. Then `f_β = V (oppSpinF s) (!d)`.
  `U_1(-β)`, for `sl(2)`: the weights `-β` and, if `d = false`, `-β + δ`, the weight of
  `V (oppSpinF s) false`; for `d = true`, `-β + δ` is not a weight of `g₋₁`.
  `U_2(-β)`, for `so(5)`: the weights of the `V t (!d)` with `t 0 = false` such that
  `wt(t) + wt(s) = x_1 ε_2 + x_2 ε_3` (`x_a = [s a] + [t a] - 1`) is a sum of positive roots of `so(5)`; in
  the simple roots `ε_2 - ε_3`, `ε_3` it is `x_1 (ε_2 - ε_3) + (x_1 + x_2) ε_3`, so the condition is
  `0 ≤ x_1`, `0 ≤ x_1 + x_2` (`inUFii`).
* `WFii lam s d = ∏_{μ ∈ U_1(-β), μ ≠ -β} (casA1 - cvalA1 (λ + μ)) · ∏_{μ ∈ U_2(-β), μ ≠ -β}
  (casB2 - cvalB2 (λ + μ)) · f_β`, the second product over the explicit list `listSpinF`.
-/
import OddSingularVector.Defs.F4ii
import OddSingularVector.Defs.F4Formula

namespace OddSingularVector

universe u

/-- The basis elements of `so(7)` that lie in `so(5)`: those whose indices are not `0`. -/
def IsB2 : GenB7 → Prop
  | .T a b => a ≠ 0 ∧ b ≠ 0
  | .P a _ _ => a ≠ 0
  | .Q a _ _ => a ≠ 0
  | .Rp a => a ≠ 0
  | .Rm a => a ≠ 0

variable (K : Type u) [Field K]

/-- The Casimir element of the `sl(2)` of `δ` for the trace form of `ℂ²`. -/
def casA1 : UF4 K :=
  (2 : K)⁻¹ • (genF K .H * genF K .H) + genF K .E * genF K .F + genF K .F * genF K .E

/-- The eigenvalue of `casA1` on a vector of weight `μ` annihilated by `E`: `(μ_3² + 2 μ_3) / 2`. -/
def cvalA1 (mu : Fin 4 → K) : K := (mu 3 ^ 2 + 2 * mu 3) / 2

/-- The Casimir element of `so(5)`: the terms of `casB7` whose indices are not `0`. -/
def casB2 : UF4 K :=
  (2 : K)⁻¹ • (genF K (.G (.T 1 1)) * genF K (.G (.T 1 1)) + genF K (.G (.T 1 2)) * genF K (.G (.T 2 1))
      + genF K (.G (.T 2 1)) * genF K (.G (.T 1 2)) + genF K (.G (.T 2 2)) * genF K (.G (.T 2 2)))
  - (2 : K)⁻¹ • (genF K (.G (.P 1 2 (by decide))) * genF K (.G (.Q 1 2 (by decide)))
      + genF K (.G (.Q 1 2 (by decide))) * genF K (.G (.P 1 2 (by decide))))
  - (2 : K)⁻¹ • (genF K (.G (.Rp 1)) * genF K (.G (.Rm 1)) + genF K (.G (.Rm 1)) * genF K (.G (.Rp 1))
      + genF K (.G (.Rp 2)) * genF K (.G (.Rm 2)) + genF K (.G (.Rm 2)) * genF K (.G (.Rp 2)))

/-- The eigenvalue of `casB2` on a vector of weight `μ` annihilated by the positive root vectors of
`so(5)`: `(μ_1² + μ_2² + 3 μ_1 + μ_2) / 2`. -/
def cvalB2 (mu : Fin 4 → K) : K := (mu 1 ^ 2 + mu 2 ^ 2 + 3 * mu 1 + mu 2) / 2

/-- `V t (!d)` lies in `U_2(-β)` for the root `β` of `V s d` (`s 0 = true`): `t 0 = false` and
`wt(s) + wt(t)` is a sum of positive roots of `so(5)`. -/
def inUFii (s t : SpinF) : Bool :=
  let x : Idx 0 3 → ℤ := fun a => (if s a then 1 else 0) + (if t a then 1 else 0) - 1
  !t 0 && decide (0 ≤ x 1 ∧ 0 ≤ x 1 + x 2)

/-- **Definition 8.6 for `F(4)` (ii)**, for the odd positive root `β` of `V s d`. -/
def WFii (lam : Fin 4 → K) (s : SpinF) (d : Bool) : UF4 K :=
  (if d then 1
    else casA1 K - algebraMap K (UF4 K) (cvalA1 K fun i => lam i + rootFii K (oppSpinF s) false i))
    * ((listSpinF.filter fun t => inUFii s t && t != oppSpinF s).map fun t =>
        casB2 K - algebraMap K (UF4 K) (cvalB2 K fun i => lam i + rootFii K t (!d) i)).prod
    * genF K (.V (oppSpinF s) (!d))

end OddSingularVector
