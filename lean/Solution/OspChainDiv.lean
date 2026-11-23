/-
Solution file for `comparator`: the statement of `Challenge/OspChainDiv.lean`, proved by the
development in `OddSingularVector/` (`OSP/ChainDiv.lean`, on top of `OSP/ChainDeriv.lean` and
`OSP/ChainZero.lean`).

Taylor expansion of the scalars of the chain sum along the line `λ + τ β` at the point `τ = -l_t`,
which lies on the hyperplane `l_t = 0`, writes the chain-sum element of `λ` as the chain-sum element
of `λ - l_t β` plus `l_t` times a combination of the chain monomials with coefficients polynomial in
`λ`. The first one kills the highest weight vector of `M(λ)`: it kills that of `M(λ - l_t β)`, and
the chain monomials act on the model independently of the weight. Half of that combination is the
family `v(λ)`; at `l_t = 0` its coefficients are the coefficients of `τ`, so it is half of `dchainO`.
-/
import OddSingularVector.OSP.ChainDiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-- **The chain-sum vector divided by `2 l_t` is a polynomial family that vanishes nowhere, and equals
half the derivative of the chain sum along `β` where `l_t = 0`** (`osp(2M|2N)`, `β = δ_s + ε_t`). -/
theorem chain_plus_div_even {N M : ℕ} (p q : Idx N M) (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) :
    ∃ (k : ℕ) (u : Fin k → UO ℂ false N M) (P : Fin k → MvPolynomial (Idx N M) ℂ),
      ∀ lam : Idx N M → ℂ,
        chainO false lam (some (true, q)) p • hwvO false lam
            = algebraMap ℂ (UO ℂ false N M) (2 * (lam q + ((N : ℂ) + (M : ℂ) - 1 - ((q : ℕ) : ℂ))))
              • ((∑ j, MvPolynomial.eval lam (P j) • u j) • hwvO false lam) ∧
          (∑ j, MvPolynomial.eval lam (P j) • u j) • hwvO false lam ≠ 0 ∧
          (lam q + ((N : ℂ) + (M : ℂ) - 1 - ((q : ℕ) : ℂ)) = 0 →
            dchainO false lam p q • hwvO false lam
              = algebraMap ℂ (UO ℂ false N M) 2
                • ((∑ j, MvPolynomial.eval lam (P j) • u j) • hwvO false lam)) :=
  chainO_plus_Div p q hp hq

end OddSingularVector
