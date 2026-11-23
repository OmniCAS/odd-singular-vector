/-
Trusted definitions for the explicit singular vectors of `F(4)` with its distinguished Borel subalgebra
(Definition 8.6 of the paper `paper/main.tex`, Section 8.3; row (i) of Table 3), on top of `Defs/F4.lean`,
which is not changed.

Here the grading is by twice the coefficient of `δ`: `E` and `F` (the roots `±δ`) lie in `g_{±2}`,
`g₀ = so(7) ⊕ ℂ H` and `[g₀, g₀] = so(7)`; `g₋₁` is spanned by the `V t true` (`t : SpinF`, the spin module),
on which `H` acts by the scalar `-1`. So the formula uses the Casimir element of `so(7)` only (`σ = 1`).

* `casB7`: the Casimir element of `so(7)` **for the trace form of the spin module** (the `so(7)`-module
  `g₋₁`), i.e. `Ω = ∑ x x^∨` with `x^∨` the dual basis for `(X, Y) = tr(σ(X) σ(Y))` on `Λ(ℂ³)`. In the basis
  of `Defs/F4.lean`: `tr(σ(T_{a,b}) σ(T_{b,a})) = 2` (also for `a = b`), `tr(σ(P_{a,b}) σ(Q_{a,b})) = -2`,
  `tr(σ(Rp_a) σ(Rm_a)) = -2`, all other pairs `0`. So
  `Ω = ½ ∑_{a,b} T_{a,b} T_{b,a} - ½ ∑_{a<b} (P_{a,b} Q_{a,b} + Q_{a,b} P_{a,b}) - ½ ∑_a (Rp_a Rm_a + Rm_a Rp_a)`.
* `cvalF μ`: its eigenvalue on a vector of weight `μ` annihilated by the positive root vectors of `so(7)`,
  `(μ_0² + μ_1² + μ_2² + 5 μ_0 + 3 μ_1 + μ_2) / 2` in the coordinates `μ_a = μ(T a a)` (it does not depend on
  `μ(H)`). The statements of `Challenge/F4Formula.lean` certify that `casB7` commutes with `so(7)` and acts
  by `cvalF` on such vectors.
* `inUF s t`: for the odd positive root `β = ½ δ + wt(s)` and the weight `μ' = -½ δ + wt(t)` of `V t true`,
  whether `μ' + β = wt(s) + wt(t)` is a sum of positive roots of `so(7)` (the empty sum included). Its
  coordinates are the integers `x_a = [s a] + [t a] - 1`; in the simple roots `ε_1 - ε_2`, `ε_2 - ε_3`, `ε_3`
  it is `x_0 (ε_1 - ε_2) + (x_0 + x_1)(ε_2 - ε_3) + (x_0 + x_1 + x_2) ε_3`, so the condition is
  `0 ≤ x_0`, `0 ≤ x_0 + x_1`, `0 ≤ x_0 + x_1 + x_2`.
* `WF lam s = ∏_{t, inUF s t, t ≠ opp s} (casB7 - cvalF (λ + wt(V t true))) · f_β` with
  `wt(V t true) = rootF t - δ` (`δ = (0, 0, 0, 2)`) and `f_β = V (opp s) true`, the product over the explicit
  list `listSpinF`.
* `linB7 lam s = ∑_{a < 3} (λ_a + ρ_a) β_a`, the linear form `(λ + ρ_{so(7)}, β̄)` of Proposition 8.10(c)
  (`ρ_{so(7)} = (5/2, 3/2, 1/2)`, `β̄` the `so(7)` part of `β`, the form `(ε_i, ε_j) = δ_{ij}`).
-/
import OddSingularVector.Defs.F4

namespace OddSingularVector

universe u

variable (K : Type u) [Field K]

/-- The Casimir element of `so(7)` for the trace form of the spin module. -/
def casB7 : UF4 K :=
  (2 : K)⁻¹ • (∑ a : Idx 0 3, ∑ b : Idx 0 3, genF K (.G (.T a b)) * genF K (.G (.T b a)))
  - (2 : K)⁻¹ • (genF K (.G (.P 0 1 (by decide))) * genF K (.G (.Q 0 1 (by decide)))
      + genF K (.G (.Q 0 1 (by decide))) * genF K (.G (.P 0 1 (by decide)))
      + genF K (.G (.P 0 2 (by decide))) * genF K (.G (.Q 0 2 (by decide)))
      + genF K (.G (.Q 0 2 (by decide))) * genF K (.G (.P 0 2 (by decide)))
      + genF K (.G (.P 1 2 (by decide))) * genF K (.G (.Q 1 2 (by decide)))
      + genF K (.G (.Q 1 2 (by decide))) * genF K (.G (.P 1 2 (by decide))))
  - (2 : K)⁻¹ • ∑ a : Idx 0 3, (genF K (.G (.Rp a)) * genF K (.G (.Rm a))
      + genF K (.G (.Rm a)) * genF K (.G (.Rp a)))

/-- The eigenvalue of `casB7` on a vector of weight `μ` annihilated by the positive root vectors of
`so(7)`: `(μ_0² + μ_1² + μ_2² + 5 μ_0 + 3 μ_1 + μ_2) / 2`. -/
def cvalF (mu : Fin 4 → K) : K :=
  (mu 0 ^ 2 + mu 1 ^ 2 + mu 2 ^ 2 + 5 * mu 0 + 3 * mu 1 + mu 2) / 2

/-- The opposite spinor basis vector (the complement). -/
def oppSpinF (s : SpinF) : SpinF := fun a => !s a

/-- `V t true` lies in `U(-β)` for `β = ½ δ + wt(s)`: `wt(s) + wt(t)` is a sum of positive roots of
`so(7)`. -/
def inUF (s t : SpinF) : Bool :=
  let x : Idx 0 3 → ℤ := fun a => (if s a then 1 else 0) + (if t a then 1 else 0) - 1
  decide (0 ≤ x 0 ∧ 0 ≤ x 0 + x 1 ∧ 0 ≤ x 0 + x 1 + x 2)

/-- The eight basis vectors of the spin module, in a fixed order. -/
def listSpinF : List SpinF :=
  [![false, false, false], ![false, false, true], ![false, true, false], ![false, true, true],
    ![true, false, false], ![true, false, true], ![true, true, false], ![true, true, true]]

/-- **Definition 8.6 for `F(4)` (i)**: `W(λ) = ∏_{μ ∈ U(-β), μ ≠ -β} (Ω - c(λ + μ)) f_β`, for the odd
positive root `β` of `V s false`. -/
def WF (lam : Fin 4 → K) (s : SpinF) : UF4 K :=
  ((listSpinF.filter fun t => inUF s t && t != oppSpinF s).map fun t =>
      casB7 K - algebraMap K (UF4 K) (cvalF K fun i => lam i + (rootF K t i - ![0, 0, 0, 2] i))).prod
    * genF K (.V (oppSpinF s) true)

/-- The linear form `(λ + ρ_{so(7)}, β̄)` of Proposition 8.10(c). -/
def linB7 (lam : Fin 4 → K) (s : SpinF) : K :=
  (lam 0 + 5 / 2) * rootF K s 0 + (lam 1 + 3 / 2) * rootF K s 1 + (lam 2 + 1 / 2) * rootF K s 2

end OddSingularVector
