/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states, with `sorry` as proof, Theorem `thm:formula`(c) of the paper of this repository
(`paper/main.tex`) for `osp(2M|2N)` and `β = δ_s + ε_t`, the only case where the chain-sum vector has to be
divided by a linear form. The chain-sum vector `W(λ) v_λ⁺ = chainO false lam (some (true, q)) p • hwvO false lam`
of `Challenge/OspChain.lean` is `2 l_t` times a family of vectors `v(λ)` whose coefficients are polynomials
in `λ`; that family vanishes for no `λ`; and where `l_t = 0` it is half the derivative of the chain sum
along `β`, `2 v(λ) = dchainO false lam p q • v_λ⁺` (`Defs/OSPChainDeriv.lean`). Here
`l_t = (λ + ρ_{so(2M)})(ε_t) = λ_q + (N + M - 1 - q)` (positions `p < N ≤ q`, `t = q - N + 1`); the
chain-sum vector itself vanishes exactly on `l_t = 0` (`chain_plus_eq_zero_iff_even`).

"A family whose coefficients are polynomials in `λ`" is stated as: finitely many fixed elements `u_j` of
the enveloping algebra and polynomials `P_j` in the coordinates of `λ` (`MvPolynomial (Idx N M) ℂ`), the
family being `v(λ) = (∑_j P_j(λ) u_j) v_λ⁺`. The first equation determines `v(λ)` where `l_t ≠ 0`, and
the third where `l_t = 0`.

With the statements of `Challenge/OspChain.lean`, `Challenge/OspChainZero.lean` and
`Challenge/OspChainDeriv.lean` this gives, for every `β`-atypical `λ`: `v(λ)` is a non-zero vector of
weight `λ - β` annihilated by `n⁺`, and every such vector is a multiple of it (where `l_t ≠ 0` by
`chain_plus_weight`, `chain_plus_primitive`, `chain_plus_unique`; where `l_t = 0` by `dchain_plus_weight`,
`dchain_plus_primitive`, `dchain_plus_unique`).

Everything the statement depends on is in `OddSingularVector/Defs/OSPChainDeriv.lean`,
`OddSingularVector/Defs/OSPChain.lean`, `OddSingularVector/Defs/OSP.lean`, `OddSingularVector/Defs/GL.lean`
and Mathlib.
-/
import OddSingularVector.Defs.OSPChainDeriv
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
                • ((∑ j, MvPolynomial.eval lam (P j) • u j) • hwvO false lam)) := by
  sorry

end OddSingularVector
