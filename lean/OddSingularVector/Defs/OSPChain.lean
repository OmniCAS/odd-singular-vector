/-
Trusted definitions for the chain-sum formula for the odd singular vectors of the ortho-symplectic
Lie superalgebras. This file, `OddSingularVector/Defs/OSP.lean` and `OddSingularVector/Defs/GL.lean`
contain everything that the statements of `Challenge/OspChain.lean` depend on, besides Mathlib.

Notation of `Defs/OSP.lean`: `osp(2M|2N)` (`odd = false`) or `osp(2M+1|2N)` (`odd = true`) acts on
the space `V` with basis `IdxO N M`; a position `a < N` is a `δ`, a position `a ≥ N` is an `ε`.

## The root vectors `F x y`

For two basis vectors `x`, `y` of `V` write `x̄` for the vector of opposite weight. The matrix
`E_{x,y} - θ E_{ȳ,x̄}` (`θ = ±1`) lies in `osp`; `FO x y` is this matrix written with the generators
of `Defs/OSP.lean`:

  `F (0,a) (0,b) = T a b`,   `F (1,a) (1,b) = σ T b a` (`σ = sigT b a`),
  `F (0,a) (1,b) = P a b`,   `F (1,a) (0,b) = Q a b`,
  `F (0,a) z = Rp a`,   `F (1,a) z = Rm a`,   `F z (1,b) = ρ Rp b` (`ρ = rhoP b`),
  `F z (0,b) = -Rm b`,

where `z = none` is the vector of weight `0`. `F x y` has weight `wt x - wt y`.

## The order of the basis and the two blocks

The basis of `V` is ordered as

  `(0,0) < (0,1) < ⋯ < (0,r-1) < z < (1,r-1) < ⋯ < (1,0)`,   `r = N + M`

(`posO` is the position, `atO` the vector at a position). `F x y` is a positive root vector when
`x` comes before `y`, for the positive roots of `Defs/OSP.lean`. The vectors `(0,a)` with `a < N`
(the `δ`'s, positions `0, …, N-1`) span the standard representation of `gl(N)`; the vectors of weight
`±ε_k`, and `z` when `odd = true` (positions `N, …, 2r-N`), span the standard representation of
`so(2M)` or `so(2M+1)`.

## The formula

Fix a `δ`, at the position `p < N`, and a vector `i₀` of the second block; `F i₀ (0,p)` is the root
vector of the odd negative root `-β`, `β = δ_s - wt i₀`:

* `i₀ = (1,q)`: `β = δ_s + ε_t`;  `i₀ = (0,q)`: `β = δ_s - ε_t`;  `i₀ = z` (`odd = true`): `β = δ_s`

(`s = N - p`, `t = q - N + 1`). Let `R` be the set of the positions of the second block before
`i₀` (`rowsO`) and `C` the set of the positions `k` of the `δ`'s after `p` (`colsO`). For `I ⊆ R`,
`I = {x₁ > ⋯ > x_a}`, and `J ⊆ C`, `J = {k₁ < ⋯ < k_b}`, put `x₀ = i₀`, `k₀ = p`. Then

  `chainO = ∑_{I ⊆ R} ∑_{J ⊆ C} ∏_{x ∈ R \ I} A(x) ∏_{k ∈ C \ J} B(k)`
            `· F x₀ x₁ ⋯ F x_{a-1} x_a · F k₁ k₀ ⋯ F k_b k_{b-1} · F x_a k_b`

with the scalars

* `A(x) = ℓ(i₀) - ℓ(x)`, where `ℓ (0,a) = λ_a + ρ_a`, `ℓ (1,a) = -(λ_a + ρ_a)`, `ℓ z = -1/2`, and
  `ρ_a = N + M - 1 - a` (`+ 1/2` when `odd = true`) is the coordinate of the half sum of the positive
  roots of `so` at the position `a` (`ellO`); equivalently
  `A(x) = (|l + wt i₀|² - |l + wt x|²) / 2` with `l = λ + ρ` restricted to the `ε`'s;
* `B(k) = λ_p - λ_k + (k - p)`.

The conditions `2 (λ + ρ, β) = (β, β)` are `AtypicalPlus` (`Defs/OSP.lean`) for `δ_s + ε_t`,
`Atypical` (`Defs/GL.lean`) for `δ_s - ε_t`, and `AtypicalZero` below for `δ_s`; the weights `λ - β`
are `shiftPlus`, `shift` and `shiftZero`.
-/
import OddSingularVector.Defs.OSP

namespace OddSingularVector

universe u

section ChainFormula

variable {K : Type u} [Field K] {N M : ℕ}

/-- The position of a basis vector of `V` in the order
`(0,0) < ⋯ < (0,r-1) < z < (1,r-1) < ⋯ < (1,0)`, `r = N + M`. -/
def posO : IdxO N M → ℕ
  | some (false, a) => a
  | none => N + M
  | some (true, a) => 2 * (N + M) - a

/-- The basis vector of `V` at the position `n ≤ 2 (N + M)`. -/
def atO (n : ℕ) : IdxO N M :=
  if h : n < N + M then some (false, ⟨n, h⟩)
  else if h' : 2 * (N + M) - n < N + M then some (true, ⟨2 * (N + M) - n, h'⟩)
  else none

variable (K) in
/-- The element `F x y` of `osp` with matrix `E_{x,y} - θ E_{ȳ,x̄}`, in terms of the generators. -/
def FO (odd : Bool) : IdxO N M → IdxO N M → UO K odd N M
  | some (false, a), some (false, b) => gen K odd (.T a b)
  | some (true, a), some (true, b) => sigT K b a • gen K odd (.T b a)
  | some (false, a), some (true, b) => gen K odd (.P a b)
  | some (true, a), some (false, b) => gen K odd (.Q a b)
  | some (false, a), none => gen K odd (.Rp a)
  | some (true, a), none => gen K odd (.Rm a)
  | none, some (true, b) => rhoP K b • gen K odd (.Rp b)
  | none, some (false, b) => -gen K odd (.Rm b)
  | none, none => 0

/-- The scalar `ℓ(x)`: the coordinate of `λ + ρ` on the weight of `x`, where `ρ` is the half sum
of the positive roots of `so`, and `-1/2` for the vector of weight `0`. -/
def ellO (odd : Bool) (lam : Idx N M → K) : IdxO N M → K
  | some (false, a) =>
      lam a + ((N : K) + (M : K) - 1 - ((a : ℕ) : K) + (if odd then 1 / 2 else 0))
  | some (true, a) =>
      -(lam a + ((N : K) + (M : K) - 1 - ((a : ℕ) : K) + (if odd then 1 / 2 else 0)))
  | none => -(1 / 2)

/-- The positions before `n` of the vectors of weight `±ε_k`, and of weight `0` when
`odd = true`. -/
def rowsO (odd : Bool) (N M n : ℕ) : Finset ℕ :=
  (Finset.Ico N n).filter (fun k => k = N + M → odd = true)

/-- The positions of the `δ`'s after `p`. -/
def colsO (p : Idx N M) : Finset (Idx N M) :=
  Finset.univ.filter (fun k => p < k ∧ (k : ℕ) < N)

variable (K) in
/-- The product `F x₀ x₁ * F x₁ x₂ * ⋯` along a list of positions `[x₀, x₁, …]`. -/
def chainDownO (odd : Bool) : List ℕ → UO K odd N M
  | a :: b :: l => FO K odd (atO a) (atO b) * chainDownO odd (b :: l)
  | _ => 1

variable (K) in
/-- The product `T k₁ k₀ * T k₂ k₁ * ⋯` along a list of positions `[k₀, k₁, …]`. -/
def chainUpO (odd : Bool) : List (Idx N M) → UO K odd N M
  | a :: b :: l => gen K odd (.T b a) * chainUpO odd (b :: l)
  | _ => 1

/-- The chain-sum element for the vector `i₀` and the position `p` of a `δ`: the sum over the
subsets `I` of `rowsO` and `J` of `colsO` of the products of the scalars `A`, `B` over the
complements, times the product of the root vectors along the two chains. -/
def chainO (odd : Bool) (lam : Idx N M → K) (i₀ : IdxO N M) (p : Idx N M) : UO K odd N M :=
  ∑ I ∈ (rowsO odd N M (posO i₀)).powerset, ∑ J ∈ (colsO p).powerset,
    ((∏ n ∈ rowsO odd N M (posO i₀) \ I, (ellO odd lam i₀ - ellO odd lam (atO n)))
      * ∏ k ∈ colsO p \ J, (lam p - lam k + (((k : ℕ) : K) - ((p : ℕ) : K))))
    • (chainDownO K odd (posO i₀ :: I.sort (· ≥ ·)) * chainUpO K odd (p :: J.sort (· ≤ ·))
        * FO K odd (atO ((I.sort (· ≥ ·)).getLastD (posO i₀)))
            (some (false, (J.sort (· ≤ ·)).getLastD p)))

/-- The condition `2 (λ + ρ, β) = (β, β)` for the non-isotropic odd root `β = δ_s` of
`osp(2M+1|2N)` (position `p < N`, `s = N - p`): `a_s + s - M - 1 = 0`. -/
def AtypicalZero (lam : Idx N M → K) (p : Idx N M) : Prop :=
  lam p + ((N : K) - ((p : ℕ) : K)) - (M : K) - 1 = 0

/-- The weight `λ - δ_s`: subtract `1` at `p`. -/
def shiftZero (lam : Idx N M → K) (p : Idx N M) : Idx N M → K :=
  fun i => lam i - (if i = p then 1 else 0)

end ChainFormula

end OddSingularVector
