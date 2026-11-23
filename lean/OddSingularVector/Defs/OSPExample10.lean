/-
Trusted definitions for Example 10 of Liu–Luo–Wang (arXiv:1903.04683, end of §2.4): the singular vector of
`osp(6|2)` for `β = δ_1 + ε_1`, written in the generators of `Defs/OSP.lean`, which is not changed.

Here `odd = false`, `N = 1`, `M = 3`; the positions are `0 = δ_1`, `1 = ε_1`, `2 = ε_2`, `3 = ε_3`, and a
weight `λ = (a | b_1, b_2, b_3)` is `lam` with `lam 0 = a`, `lam k = b_k`. The paper's root vectors are, in
the generators of `Defs/OSP.lean` (same matrices, checked by `scripts/example10_check.py` of the project):

  `e_{ε_k - ε_l} = T k l`, `e_{ε_k - δ} = T k 0`, `e_{-ε_k - ε_l} = Q l k` (`k < l`), `e_{-ε_k - δ} = Q k 0`.

`ex10O lam` is the paper's `S_{-β}` (fifteen terms, coefficients as printed), with **two monomials
corrected**: the third term is printed `e_{-ε_3-ε_2} e_{ε_3-ε_2} e_{ε_2-ε_1} e_{ε_1-δ}` and the sixth
`e_{-ε_3-ε_1} e_{-ε_3-ε_1} e_{ε_1-δ}`; here they are `e_{-ε_3-ε_2} e_{ε_3-ε_1} e_{ε_2-ε_1} e_{ε_1-δ}` and
`e_{-ε_3-ε_1} e_{ε_3-ε_1} e_{ε_1-δ}` (the printed ones do not have weight `-β`; with them the vector is not
annihilated by `n⁺`, and with the corrections it is, by the check script). The hyperplane
`(λ + ρ, β) = 0`, `a = b_1 + 4`, is `AtypicalPlus false lam 0 1` of `Defs/OSP.lean`, and `λ - β` is
`shiftPlus lam 0 1`.
-/
import OddSingularVector.Defs.OSP

namespace OddSingularVector

universe u

section Example10

variable (K : Type u) [Field K]

/-- A generator of `osp(6|2)` in its enveloping algebra. -/
abbrev genO10 (x : Gen 1 3) : UO K false 1 3 := gen K false x

/-- **Example 10 of Liu–Luo–Wang**, with the two misprinted monomials corrected: `S_{-β}` for
`osp(6|2)` and `β = δ_1 + ε_1`. -/
def ex10O (lam : Idx 1 3 → K) : UO K false 1 3 :=
  genO10 K (.T 3 2) * genO10 K (.Q 3 2) * genO10 K (.T 2 1) * genO10 K (.T 2 1) * genO10 K (.T 1 0)
  + (-(lam 2 + lam 3 + 2)) • (genO10 K (.T 3 2) * genO10 K (.Q 3 1) * genO10 K (.T 2 1) * genO10 K (.T 1 0))
  + (-(lam 2 - lam 3 + 2)) • (genO10 K (.Q 3 2) * genO10 K (.T 3 1) * genO10 K (.T 2 1) * genO10 K (.T 1 0))
  + (-(2 * lam 1 + 4)) • (genO10 K (.T 3 2) * genO10 K (.Q 3 2) * genO10 K (.T 2 1) * genO10 K (.T 2 0))
  + (-((lam 1 - lam 2) * (lam 1 + lam 2 + 3) + (lam 2 - lam 3 + 2) * (lam 2 + lam 3 + 2))) • (genO10 K (.Q 2 1) * genO10 K (.T 2 1) * genO10 K (.T 1 0))
  + (-((lam 1 - lam 2) * (lam 1 + lam 2 + 3))) • (genO10 K (.Q 3 1) * genO10 K (.T 3 1) * genO10 K (.T 1 0))
  + ((lam 1 + lam 2 + 3) * (lam 1 + lam 3 + 2)) • (genO10 K (.T 3 2) * genO10 K (.T 2 1) * genO10 K (.Q 3 0))
  + ((lam 1 + lam 2 + 3) * (lam 1 - lam 3 + 2)) • (genO10 K (.Q 3 2) * genO10 K (.T 2 1) * genO10 K (.T 3 0))
  + ((lam 1 - lam 2 + 1) * (lam 2 + lam 3 + 2) - (lam 1 - lam 2) * (lam 1 + lam 2 + 3)) • (genO10 K (.T 3 2) * genO10 K (.Q 3 1) * genO10 K (.T 2 0))
  + ((lam 1 - lam 2 + 1) * (lam 2 - lam 3 + 2) - (lam 1 - lam 2) * (lam 1 + lam 2 + 3)) • (genO10 K (.Q 3 2) * genO10 K (.T 3 1) * genO10 K (.T 2 0))
  + ((lam 1 - lam 2) ^ 2 * (lam 1 + lam 2 + 3) + (lam 1 - lam 2 + 1) * (lam 2 - lam 3 + 2) * (lam 2 + lam 3 + 2)) • (genO10 K (.Q 2 1) * genO10 K (.T 2 0))
  + ((lam 1 + lam 2 + 3) * (lam 1 - lam 3 + 2) * (lam 1 + lam 3 + 2)) • (genO10 K (.T 2 1) * genO10 K (.Q 2 0))
  + ((lam 1 - lam 2) * (lam 1 + lam 2 + 3) * (lam 1 + lam 3 + 2)) • (genO10 K (.T 3 1) * genO10 K (.Q 3 0))
  + ((lam 1 - lam 2) * (lam 1 + lam 2 + 3) * (lam 1 - lam 3 + 2)) • (genO10 K (.Q 3 1) * genO10 K (.T 3 0))
  + ((lam 1 - lam 2 + 1) * (lam 1 + lam 2 + 3) * (lam 1 - lam 3 + 2) * (lam 1 + lam 3 + 2)) • (genO10 K (.Q 1 0))

end Example10

end OddSingularVector
