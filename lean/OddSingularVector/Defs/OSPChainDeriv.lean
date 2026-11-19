/-
Trusted definitions for the derivative of the chain-sum formula along an odd root. This file and
`OddSingularVector/Defs/OSPChain.lean`, `OddSingularVector/Defs/OSP.lean`,
`OddSingularVector/Defs/GL.lean` contain everything that the statements of
`Challenge/OspChainDeriv.lean` depend on, besides Mathlib.

Notation of `Defs/OSPChain.lean`. Fix the position `p < N` of a `δ` and the position `q ≥ N` of an
`ε`, and let `β = δ_s + ε_t` be the corresponding odd root (`s = N - p`, `t = q - N + 1`), so that
`i₀ = (1,q)`. Along the line `λ + τ β` (`linePlus`) the scalars of the chain-sum formula are

  `A(x) + τ A'(x)`,   `A'(x) = -2` for `x = (0,q)` and `A'(x) = -1` for the other `x`,
  `B(k) + τ`,

because `ℓ(i₀) = -(λ_q + ρ_q)` decreases by `τ`, `ℓ (0,q) = λ_q + ρ_q` increases by `τ`, and the
other `ℓ(x)` with `x` before `i₀` do not change. Hence `chainO (λ + τ β)` is a polynomial in `τ`
with coefficients in the enveloping algebra; its coefficient of `τ` is, by the product rule,

  `dchainO = ∑_{I ⊆ R} ∑_{J ⊆ C}`
     `( (∑_{y ∈ R \ I} A'(y) ∏_{x ∈ R \ I, x ≠ y} A(x)) ∏_{k ∈ C \ J} B(k)`
       `+ ∏_{x ∈ R \ I} A(x) ∑_{l ∈ C \ J} ∏_{k ∈ C \ J, k ≠ l} B(k) )`
     `· F x₀ x₁ ⋯ F x_{a-1} x_a · F k₁ k₀ ⋯ F k_b k_{b-1} · F x_a k_b`

with the same products of root vectors as in `chainO`.
-/
import OddSingularVector.Defs.OSPChain

namespace OddSingularVector

universe u

section ChainDerivative

variable {K : Type u} [Field K] {N M : ℕ}

/-- The weight `λ + τ (δ_s + ε_t)`: add `τ` at `p` and at `q`. -/
def linePlus (lam : Idx N M → K) (p q : Idx N M) (τ : K) : Idx N M → K :=
  fun i => lam i + τ * ((if i = p then 1 else 0) + (if i = q then 1 else 0))

/-- The derivative at `τ = 0` of the chain-sum element `chainO odd (λ + τ (δ_s + ε_t)) (1,q) p`,
written out by the product rule. -/
def dchainO (odd : Bool) (lam : Idx N M → K) (p q : Idx N M) : UO K odd N M :=
  ∑ I ∈ (rowsO odd N M (posO (some (true, q) : IdxO N M))).powerset, ∑ J ∈ (colsO p).powerset,
    ((∑ y ∈ rowsO odd N M (posO (some (true, q) : IdxO N M)) \ I,
          (if y = (q : ℕ) then (-2 : K) else -1)
            * ∏ n ∈ (rowsO odd N M (posO (some (true, q) : IdxO N M)) \ I).erase y,
                (ellO odd lam (some (true, q)) - ellO odd lam (atO n)))
        * ∏ k ∈ colsO p \ J, (lam p - lam k + (((k : ℕ) : K) - ((p : ℕ) : K)))
      + (∏ n ∈ rowsO odd N M (posO (some (true, q) : IdxO N M)) \ I,
          (ellO odd lam (some (true, q)) - ellO odd lam (atO n)))
        * ∑ l ∈ colsO p \ J, ∏ k ∈ (colsO p \ J).erase l,
            (lam p - lam k + (((k : ℕ) : K) - ((p : ℕ) : K))))
    • (chainDownO K odd (posO (some (true, q) : IdxO N M) :: I.sort (· ≥ ·))
        * chainUpO K odd (p :: J.sort (· ≤ ·))
        * FO K odd (atO ((I.sort (· ≥ ·)).getLastD (posO (some (true, q) : IdxO N M))))
            (some (false, (J.sort (· ≤ ·)).getLastD p)))

end ChainDerivative

end OddSingularVector
