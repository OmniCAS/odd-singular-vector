/-
Trusted definitions for the explicit singular vectors of `G(3)` (Definition 8.6 of the paper
`paper/main.tex`, Section 8.3), for the Borel subalgebra of `Defs/G3.lean` (second row of Table 3).
`Defs/G3.lean` is not changed; this file only adds definitions on top of it.

Here the grading is by the coefficient of `δ`: `E` and `F` (the roots `±2δ`) lie in `g_{±2}`,
`g₀ = G_2 ⊕ ℂ H` and `[g₀, g₀] = G_2`; `g₋₁` is spanned by the `V q true` (`q : W7`), on which `H` acts by
the scalar `-1`. So the paper's product runs over the one simple ideal `G_2` (`σ = 1` in its notation).

* `casG2`: the Casimir element of `G_2` **for the trace form of `ℂ⁷`** (the `G_2`-module `g₋₁`), i.e.
  `Ω = ∑ x x^∨` with `x^∨` the dual basis for `(X, Y) = tr(X Y)` on `ℂ⁷`. In the basis of `Defs/G3.lean`:
  `tr(L_{a,b} L_{b,a}) = 2`, `tr(S_{false,a} S_{true,a}) = -3`, and on the Cartan part
  `tr(K_0 K_0) = 12`, `tr(K_0 K_1) = -6`, `tr(K_1 K_1) = 4`; all other pairs of basis elements have trace `0`.
  So `Ω = ½ ∑_{a ≠ b} L_{a,b} L_{b,a} - ⅓ ∑_a (S_{false,a} S_{true,a} + S_{true,a} S_{false,a})
  + ⅓ K_0² + ½ (K_0 K_1 + K_1 K_0) + K_1²`. (This is a fixed multiple of the Casimir element for the
  restriction of the invariant form of `G(3)`; the paper's statements do not depend on the multiple.)
* `cvalG μ`: its eigenvalue on a vector of weight `μ` annihilated by the positive root vectors of `G_2`,
  `(μ_0² + 3 μ_0 μ_1 + 3 μ_1² + 5 μ_0 + 9 μ_1) / 3` in the coordinates `μ_0 = μ(K_0)`, `μ_1 = μ(K_1)`
  (it does not depend on `μ(H)`). The statements of `Challenge/G3Formula.lean` certify that `casG2` commutes
  with `G_2` and acts by `cvalG` on such vectors.
* `inUG p q`: for the odd positive root `β = δ + wt(e_p)` and the weight `μ' = -δ + wt(e_q)` of `V q true`,
  whether `μ' + β = wt(e_p) + wt(e_q)` is a sum of positive roots of `G_2` (the empty sum included). With
  `wt(e_p) + wt(e_q) = a ε_1 + b (ε_2 - ε_1)` and `(x, y)` its coordinates in `(K_0, K_1)`, `a = 2x + 3y`,
  `b = x + 2y`; the condition is `0 ≤ a` and `0 ≤ b` (integral weight data `wtZ7`).
* `WG lam p = ∏_{q, inUG p q, q ≠ opp p} (casG2 - cvalG (λ + wt(V q true))) · f_β`
  (`wt(V q true) = rootG q - 2δ`, `δ = (0, 0, 1)`), with
  `f_β = V (opp p) true` the root vector of `-β`, the product over the explicit list `listW7` (the factors
  commute with each other, so the order does not matter; `List.prod` because `UG` is not commutative).
-/
import OddSingularVector.Defs.G3

namespace OddSingularVector

universe u

variable (K : Type u) [Field K]

/-- The Casimir element of `G_2` for the trace form of `ℂ⁷`. -/
def casG2 : UG K :=
  (2 : K)⁻¹ • (∑ a : Idx 0 3, ∑ b : Idx 0 3,
      if h : a = b then 0 else genG K (.G (.L a b h)) * genG K (.G (.L b a (Ne.symm h))))
  - (3 : K)⁻¹ • ∑ a : Idx 0 3, (genG K (.G (.S false a)) * genG K (.G (.S true a))
      + genG K (.G (.S true a)) * genG K (.G (.S false a)))
  + (3 : K)⁻¹ • (genG K (.G (.K 0)) * genG K (.G (.K 0)))
  + (2 : K)⁻¹ • (genG K (.G (.K 0)) * genG K (.G (.K 1)) + genG K (.G (.K 1)) * genG K (.G (.K 0)))
  + genG K (.G (.K 1)) * genG K (.G (.K 1))

/-- The eigenvalue of `casG2` on a vector of weight `μ` annihilated by the positive root vectors of
`G_2`: `(μ_0² + 3 μ_0 μ_1 + 3 μ_1² + 5 μ_0 + 9 μ_1) / 3`. -/
def cvalG (mu : Fin 3 → K) : K :=
  (mu 0 ^ 2 + 3 * mu 0 * mu 1 + 3 * mu 1 ^ 2 + 5 * mu 0 + 9 * mu 1) / 3

/-- The `(K_0, K_1)`-coordinates of the weight of `e_q ∈ ℂ⁷`, as integers (`ε_1 = (2, -1)`,
`ε_2 = (-1, 1)`, `ε_3 = (-1, 0)`, as `epsG`). -/
def wtZ7 : W7 → ℤ × ℤ
  | some (false, a) => (![2, -1, -1] a, ![-1, 1, 0] a)
  | some (true, a) => (-![2, -1, -1] a, -![-1, 1, 0] a)
  | none => (0, 0)

/-- The opposite basis vector: `e_q ↦ e_{-q}`. -/
def oppW7 : W7 → W7
  | some (b, a) => some (!b, a)
  | none => none

/-- `V q true` lies in `U(-β)` for `β = δ + wt(e_p)`: `wt(e_p) + wt(e_q)` is a sum of positive roots of
`G_2`. -/
def inUG (p q : W7) : Bool :=
  decide (0 ≤ 2 * ((wtZ7 p).1 + (wtZ7 q).1) + 3 * ((wtZ7 p).2 + (wtZ7 q).2) ∧
    0 ≤ ((wtZ7 p).1 + (wtZ7 q).1) + 2 * ((wtZ7 p).2 + (wtZ7 q).2))

/-- The seven basis vectors of `ℂ⁷`, in a fixed order. -/
def listW7 : List W7 :=
  [some (false, 0), some (false, 1), some (false, 2), none, some (true, 0), some (true, 1),
    some (true, 2)]

/-- **Definition 8.6 for `G(3)`**: `W(λ) = ∏_{μ ∈ U(-β), μ ≠ -β} (Ω - c(λ + μ)) f_β`, for the odd
positive root `β = δ + wt(e_p)`. -/
def WG (lam : Fin 3 → K) (p : W7) : UG K :=
  ((listW7.filter fun q => inUG p q && q != oppW7 p).map fun q =>
      casG2 K - algebraMap K (UG K) (cvalG K fun i => lam i + (rootG K q i - ![0, 0, 2] i))).prod
    * genG K (.V (oppW7 p) true)

end OddSingularVector
