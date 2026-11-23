# Status

Updated 2026-11-23.

## Proved and checked by comparator

`scripts/comparator/run-all.sh` prints `Your solution is okay!` for the twenty-eight configurations
(114 targets): Theorem 1 of the paper (6 statements) and, for `gl(m|n)`, the half off the
hyperplane (2 statements: no singular vector of weight `λ - β` and `Hom = 0` when `λ` is not
`β`-atypical), Example 2 (3 statements), Proposition 9
(6 statements), Conjecture 8 for `osp` and `β = δ_s + ε_t` (5 statements: the conjecture
for the two series, and separately the existence, the uniqueness for each series, and the
conjecture for `osp(2M+1|2N)`), and a chain-sum formula for the singular vectors of `osp`, which
is not in the paper (9 statements), with the exact set where the vector it gives vanishes
(5 statements), uniqueness for the remaining roots (3 statements), and an explicit singular
vector on the hyperplane where the chain-sum vector vanishes (6 statements); off the hyperplane
there is no singular vector and no non-zero homomorphism (6 statements); the uniqueness for the
root `δ_s` without `M ≥ 1` (2 statements); and, for `osp(2M|2N)` with the other Borel subalgebra
(the `ε`'s first), the chain-sum formula, its uniqueness, `Hom = ℂ` and the vanishing off the
hyperplane for the roots `ε_p ± δ_q` (14 statements); and, for the exceptional Lie superalgebra
`D(2,1;α)` with the Borel subalgebra of the first row of Table 3 of the paper of this repository,
the vector of Definition 8.6, its uniqueness, `Hom = ℂ` and the vanishing off the hyperplane for the
four odd positive roots (7 statements; stated for every `α`: for `α ≠ 0, -1` the algebra is
`D(2,1;α)`, for `α = 0, -1` it is not simple, a side case — Section 8 of the paper only concerns
`α ≠ 0, -1`); and, for `G(3)` with the Borel subalgebra of the second row of Table 3 (simple roots
`δ + ε_3`, `ε_1`, `ε_2 - ε_1`) and its seven odd positive roots `δ + μ` (including the
non-isotropic root `δ`), Theorem 8.1: on the hyperplane the singular vectors of weight `λ - β` form
a line and `Hom = ℂ`, off it there is none and `Hom = 0` (4 statements); and the same for `F(4)`
with its distinguished Borel subalgebra (row (i) of Table 3; simple roots `½(δ - ε_1 - ε_2 - ε_3)`,
`ε_1 - ε_2`, `ε_2 - ε_3`, `ε_3`) and its eight odd positive roots `½(δ ± ε_1 ± ε_2 ± ε_3)`
(4 statements); and, for `G(3)` and `F(4)` (i), the explicit vector of Definition 8.6 (a product of
shifted Casimir elements of `G_2`, respectively `so(7)`, applied to `f_β v_λ⁺`): the Casimir elements are
central in `G_2`, `so(7)` and act on primitive vectors by the stated scalars, the vector has weight
`λ - β`, is annihilated by `n⁺` on the hyperplane, spans there, never vanishes for `G(3)` and for five
roots of `F(4)`, and vanishes exactly on `(λ + ρ_{so(7)}, β̄) = 0` for the other three (Proposition 8.10
(b), (c); 6 + 7 statements); and, for `D(2,1;α)` with the two other Borel subalgebras with one odd simple
root (`ε_2` or `ε_3` first), the seven statements of the first row (7 statements; stated for `α ≠ 0, -1`,
the proof works for every `α`); and Theorem 8.1 for `F(4)` with the Borel subalgebra of row (ii) of
Table 3 (simple roots `½(ε_1 - ε_2 - ε_3 - δ)`, `δ`, `ε_2 - ε_3`, `ε_3`) and its eight odd positive roots
`½(ε_1 ± ε_2 ± ε_3 ± δ)` (4 statements); and LLW Corollary 3, existence half: the odd Šapovalov element
`θ_β` satisfies `θ_β v_λ⁺ = S_{-β} v_λ⁺` for every `λ` and is a Šapovalov element (2 statements); LLW
Example 10 with the two misprinted monomials corrected (5 statements: weight, never zero, annihilated by
`n⁺` and spanning on the hyperplane, and the chain-sum vector is `-2 (λ_1 + 2)` times it); and, for the
chain-sum formula of `osp(2M|2N)` and `δ_s + ε_t`, that the vector divided by `2 l_t` is a polynomial
family that never vanishes and is half the derivative of the chain sum where `l_t = 0` (1 statement).

| Statement | File | Paper |
| --- | --- | --- |
| `primitive_S_smul_hwv` | `Challenge/Singular.lean` | Theorem 1: for a `β`-atypical `λ`, `S_{-β} v_λ⁺` is annihilated by `n⁺` |
| `hasWeight_S_smul_hwv` | `Challenge/Singular.lean` | Theorem 1: `S_{-β} v_λ⁺` has weight `λ - β` (for every `λ`) |
| `hwv_ne_zero` | `Challenge/Existence.lean` | the Verma module `M(λ)` is not zero |
| `theorem_1_singular` | `Challenge/Existence.lean` | Theorem 1: for a `β`-atypical `λ`, `S_{-β} v_λ⁺` is a singular vector (not zero, annihilated by `n⁺`) of weight `λ - β` |
| `theorem_1_unique` | `Challenge/Main.lean` | Theorem 1: every vector of weight `λ - β` annihilated by `n⁺` is a scalar multiple of `S_{-β} v_λ⁺` |
| `theorem_1_hom` | `Challenge/Main.lean` | (1): `Hom_g(M(λ - β), M(λ)) = ℂ` |
| `theorem_1_off`, `theorem_1_hom_off` | `Challenge/GlOffHyperplane.lean` | not in the paper: if `λ` is not `β`-atypical, no non-zero vector of weight `λ - β` annihilated by `n⁺`, and `Hom_g(M(λ - β), M(λ)) = 0` |
| `corollary_3_hwv`, `corollary_3_singular` | `Challenge/GLShapovalov.lean` | Corollary 3, existence half: `θ_β = ∑_J E_J ∏_{k ∉ J} C_k` satisfies `θ_β v_λ⁺ = S_{-β} v_λ⁺` for every `λ`; for `β`-atypical `λ` it gives a singular vector of weight `λ - β` (the uniqueness claim is false as printed and not stated) |
| `example_2_1`, `example_2_2`, `example_2_3` | `Challenge/Examples.lean` | Example 2: the explicit formulas for `S_{-β}`, `β = δ_2 - ε_1`, `δ_3 - ε_1`, `δ_2 - ε_2` (identities in `U(gl(m|n))`, for every `λ`) |
| `prop_9_primitive` | `Challenge/Osp.lean` | Proposition 9: for `osp(2M|2N)` and `osp(2M+1|2N)`, `β = δ_s - ε_t` and a `β`-atypical `λ`, `S_{-β} v_λ⁺` is annihilated by `n⁺` |
| `prop_9_weight` | `Challenge/Osp.lean` | Proposition 9: `S_{-β} v_λ⁺` has weight `λ - β` (for every `λ`) |
| `hwvO_ne_zero` | `Challenge/OspExistence.lean` | the Verma module of `osp` is not zero |
| `prop_9_singular` | `Challenge/OspExistence.lean` | Proposition 9: `S_{-β} v_λ⁺` is a singular vector (not zero, annihilated by `n⁺`) of weight `λ - β` |
| `prop_9_unique` | `Challenge/OspUnique.lean` | Proposition 9: every vector of weight `λ - β` annihilated by `n⁺` is a scalar multiple of `S_{-β} v_λ⁺` |
| `prop_9_hom` | `Challenge/OspUnique.lean` | Conjecture 8 for `osp` and `β = δ_s - ε_t`: `Hom_g(M(λ - β), M(λ)) = ℂ` |
| `conjecture_8_plus_unique_odd` | `Challenge/OspPlusUnique.lean` | Conjecture 8, uniqueness half, for `osp(2M+1|2N)` and `β = δ_s + ε_t`: for every `λ`, two homomorphisms `M(λ - β) → M(λ)` are proportional |
| `conjecture_8_plus_unique_even` | `Challenge/OspPlusUnique.lean` | the same for `osp(2M|2N)` |
| `conjecture_8_plus_exists` | `Challenge/OspPlus.lean` | Conjecture 8, existence half, for `osp(2M+1|2N)` and `osp(2M|2N)` and `β = δ_s + ε_t`: for a `β`-atypical `λ` there is a non-zero homomorphism `M(λ - β) → M(λ)` |
| `conjecture_8_plus_odd` | `Challenge/OspPlus.lean` | Conjecture 8 for `osp(2M+1|2N)` and `β = δ_s + ε_t`: for a `β`-atypical `λ`, `Hom_g(M(λ - β), M(λ)) = ℂ` |
| `conjecture_8_plus` | `Challenge/OspConjecture.lean` | Conjecture 8 for `osp(2M+1|2N)` and `osp(2M|2N)` and `β = δ_s + ε_t`: for a `β`-atypical `λ`, `Hom_g(M(λ - β), M(λ)) = ℂ` |
| `chain_plus_weight`, `chain_minus_weight`, `chain_zero_weight` | `Challenge/OspChain.lean` | not in the paper: for `β = δ_s + ε_t`, `δ_s - ε_t`, and `δ_s` (`osp(2M+1|2N)`), the chain-sum vector `chainO • v_λ⁺` has weight `λ - β` (for every `λ`) |
| `chain_plus_primitive`, `chain_minus_primitive`, `chain_zero_primitive` | `Challenge/OspChain.lean` | not in the paper: if `2 (λ + ρ, β) = (β, β)`, the chain-sum vector is annihilated by `n⁺` |
| `chain_plus_singular`, `chain_minus_singular`, `chain_zero_singular` | `Challenge/OspChain.lean` | not in the paper: if moreover no linear form of the formula vanishes at `λ`, the chain-sum vector is a singular vector (not zero) |
| `chain_plus_ne_zero_odd`, `chain_minus_ne_zero`, `chain_zero_ne_zero` | `Challenge/OspChainZero.lean` | for every `λ` the chain-sum vector is not zero: `osp(2M+1|2N)` and `δ_s + ε_t`; the two series and `δ_s - ε_t`; `osp(2M+1|2N)` and `δ_s` |
| `chain_plus_eq_zero_iff_even` | `Challenge/OspChainZero.lean` | `osp(2M|2N)` and `δ_s + ε_t`: the chain-sum vector is zero exactly when `λ_q + (N + M - 1 - q) = 0`, that is `l_t = 0` |
| `chain_plus_unique` | `Challenge/OspChainZero.lean` | `δ_s + ε_t`, `β`-atypical `λ`, vector not zero: every vector of weight `λ - β` annihilated by `n⁺` is a scalar multiple of the chain-sum vector |
| `chain_minus_unique` | `Challenge/OspChainUnique.lean` | `δ_s - ε_t`, `β`-atypical `λ`: every vector of weight `λ - β` annihilated by `n⁺` is a scalar multiple of the chain-sum vector |
| `chain_zero_unique` | `Challenge/OspChainUnique.lean` | the root `δ_s` of `osp(2M+1|2N)`, `M ≥ 1`, and `2 (λ + ρ, β) = (β, β)`: the same |
| `hom_delta` | `Challenge/OspChainUnique.lean` | the root `δ_s` of `osp(2M+1|2N)`, `M ≥ 1`, and `2 (λ + ρ, β) = (β, β)`: `Hom_g(M(λ - β), M(λ)) = ℂ` |
| `chain_zero_unique_all`, `hom_delta_all` | `Challenge/OspChainUniqueAll.lean` | the same two statements for every `M ≥ 0`; the new case is `M = 0`, `osp(1|2N)` |
| `eps_plus_weight`, `eps_minus_weight` | `Challenge/OspEps.lean` | `osp(2M|2N)`, Borel subalgebra (II) (`ε_1 ≺ ⋯ ≺ ε_M ≺ δ_1 ≺ ⋯ ≺ δ_N ≺ δ̄_N ≺ ⋯ ≺ ε̄_1`), `β = ε_p ± δ_q`: the chain-sum vector `chainE • v_λ⁺` has weight `λ - β` (every `λ`) |
| `eps_plus_primitive`, `eps_minus_primitive` | `Challenge/OspEps.lean` | the same, on the hyperplane `2 (λ + ρ, β) = (β, β)`: it is annihilated by `n⁺` |
| `eps_plus_ne_zero`, `eps_minus_ne_zero` | `Challenge/OspEps.lean` | the same, every `λ`: the chain-sum vector is not zero |
| `eps_plus_unique`, `eps_minus_unique` | `Challenge/OspEps.lean` | on the hyperplane: every vector of weight `λ - β` annihilated by `n⁺` is a scalar multiple of the chain-sum vector |
| `eps_plus_hom`, `eps_minus_hom` | `Challenge/OspEps.lean` | on the hyperplane: `Hom_g(M(λ - β), M(λ)) = ℂ` |
| `eps_plus_off`, `eps_minus_off`, `eps_hom_plus_off`, `eps_hom_minus_off` | `Challenge/OspEps.lean` | off the hyperplane: no non-zero such vector, `Hom = 0` |
| `d21_weight` | `Challenge/D21.lean` | `D(2,1;α)` (every `α`), simple roots `ε_1 - ε_2 - ε_3`, `2ε_2`, `2ε_3`, `β = ε_1 ± ε_2 ± ε_3`: the vector `W(λ) v_λ⁺` of Definition 8.6 has weight `λ - β` (every `λ`) |
| `d21_primitive` | `Challenge/D21.lean` | on the hyperplane `2 (λ + ρ, β) = (β, β)` it is annihilated by `n⁺` |
| `d21_ne_zero` | `Challenge/D21.lean` | it is never zero (Proposition 8.10 (b)) |
| `d21_unique`, `d21_hom` | `Challenge/D21.lean` | on the hyperplane it spans the vectors of weight `λ - β` annihilated by `n⁺`; `Hom_g(M(λ - β), M(λ)) = ℂ` (Theorem 8.1 (b)) |
| `d21_off`, `d21_hom_off` | `Challenge/D21.lean` | off the hyperplane: no non-zero such vector, `Hom = 0` (Theorem 8.1 (a)) |
| `d21k_weight`, `d21k_primitive`, `d21k_ne_zero`, `d21k_unique`, `d21k_hom`, `d21k_off`, `d21k_hom_off` | `Challenge/D21Borel.lean` | the same seven statements for the Borel subalgebra `k : Fin 3` of `D(2,1;α)` (positive odd roots `ε_{k+1} ± ε_i ± ε_j`, `ρ_k`, the factors of Definition 8.6 for the two copies `i ≠ k`), `α ≠ 0, -1` |
| `g3_singular` | `Challenge/G3.lean` | `G(3)`, simple roots `δ + ε_3`, `ε_1`, `ε_2 - ε_1`, `β = δ + μ`, `μ ∈ {0, ±ε_i}`: on the hyperplane `2 (λ + ρ, β) = (β, β)` there is a non-zero vector of weight `λ - β` annihilated by `n⁺`, and every such vector is a multiple of it (Theorem 8.1 (b)) |
| `g3_hom` | `Challenge/G3.lean` | on the hyperplane: `Hom_g(M(λ - β), M(λ)) = ℂ` |
| `g3_off`, `g3_hom_off` | `Challenge/G3.lean` | off the hyperplane: no non-zero such vector, `Hom = 0` (Theorem 8.1 (a)) |
| `f4_singular` | `Challenge/F4.lean` | `F(4)`, distinguished Borel subalgebra, `β = ½(δ ± ε_1 ± ε_2 ± ε_3)`: on the hyperplane `2 (λ + ρ, β) = (β, β)` there is a non-zero vector of weight `λ - β` annihilated by `n⁺`, and every such vector is a multiple of it (Theorem 8.1 (b)) |
| `f4_hom` | `Challenge/F4.lean` | on the hyperplane: `Hom_g(M(λ - β), M(λ)) = ℂ` |
| `f4_off`, `f4_hom_off` | `Challenge/F4.lean` | off the hyperplane: no non-zero such vector, `Hom = 0` (Theorem 8.1 (a)) |
| `f4ii_singular`, `f4ii_hom`, `f4ii_off`, `f4ii_hom_off` | `Challenge/F4ii.lean` | the same four for `F(4)` with the Borel subalgebra of row (ii) of Table 3 and `β = ½(ε_1 ± ε_2 ± ε_3 ± δ)` |
| `casG2_comm`, `casG2_smul` | `Challenge/G3Formula.lean` | the Casimir element `casG2` of `G_2` (for the trace form of `ℂ⁷`, written out in the basis) commutes with `G_2` and acts by `cvalG μ` on a vector of weight `μ` annihilated by the positive root vectors of `G_2` |
| `g3W_weight`, `g3W_primitive`, `g3W_ne_zero`, `g3W_spans` | `Challenge/G3Formula.lean` | Definition 8.6: `W(λ) v_λ⁺ = ∏ (casG2 - cvalG(λ + μ)) f_β v_λ⁺` has weight `λ - β`, is annihilated by `n⁺` on the hyperplane, is never zero (Proposition 8.10(b)), spans there |
| `casB7_comm`, `casB7_smul` | `Challenge/F4Formula.lean` | the same for the Casimir element `casB7` of `so(7)` (for the trace form of the spin module) |
| `f4W_weight`, `f4W_primitive`, `f4W_ne_zero`, `f4W_eq_zero_iff`, `f4W_spans` | `Challenge/F4Formula.lean` | Definition 8.6 for `F(4)` (i): weight, annihilated by `n⁺` on the hyperplane, never zero for five roots, zero exactly on `(λ + ρ_{so(7)}, β̄) = 0` for the other three (Proposition 8.10(b), (c)), spans on the hyperplane where it is not zero |
| `dchain_plus_derivative` | `Challenge/OspChainDeriv.lean` | `δ_s + ε_t`, the two series, every `λ`: the element `dchainO` is the derivative of the chain-sum element along `β` (the chain-sum element at `λ + τ β` is a polynomial in `τ` whose coefficient of `τ` is `dchainO`) |
| `dchain_plus_ne_zero` | `Challenge/OspChainDeriv.lean` | `osp(2M|2N)`, `δ_s + ε_t`, every `λ`: the vector `dchainO • v_λ⁺` is not zero |
| `dchain_plus_weight`, `dchain_plus_primitive`, `dchain_plus_singular` | `Challenge/OspChainDeriv.lean` | `osp(2M|2N)`, `δ_s + ε_t`, `β`-atypical `λ` with `l_t = 0` (where the chain-sum vector vanishes): `dchainO • v_λ⁺` has weight `λ - β`, is annihilated by `n⁺`, is a singular vector |
| `dchain_plus_unique` | `Challenge/OspChainDeriv.lean` | the same weights: every vector of weight `λ - β` annihilated by `n⁺` is a scalar multiple of `dchainO • v_λ⁺` |
| `chain_plus_div_even` | `Challenge/OspChainDiv.lean` | `osp(2M|2N)`, `δ_s + ε_t`: fixed `u_j` and polynomials `P_j` with chain-sum vector `= 2 l_t (∑ P_j(λ) u_j) v_λ⁺` and `(∑ P_j(λ) u_j) v_λ⁺ ≠ 0` for every `λ`, and `dchainO v_λ⁺ = 2 (∑ P_j(λ) u_j) v_λ⁺` where `l_t = 0` |
| `example_10_weight`, `example_10_ne_zero`, `example_10_primitive`, `example_10_unique`, `example_10_chain` | `Challenge/OspExample10.lean` | Example 10 (`osp(6|2)`, `β = δ_1 + ε_1`), two monomials corrected: weight `λ - β`, never zero, annihilated by `n⁺` and spanning on `a = b_1 + 4`, and the chain-sum vector is `-2 (b_1 + 2)` times it (every `λ`) |
| `sing_plus_off`, `sing_minus_off`, `sing_zero_off` | `Challenge/OspOffHyperplane.lean` | off the hyperplane `2 (λ + ρ, β) = (β, β)`: every vector of weight `λ - β` annihilated by `n⁺` is zero; `δ_s + ε_t`, `δ_s - ε_t` (both series), `δ_s` (`osp(2M+1|2N)`, every `M ≥ 0`) |
| `hom_plus_off`, `hom_minus_off`, `hom_zero_off` | `Challenge/OspOffHyperplane.lean` | the same: `Hom_g(M(λ - β), M(λ)) = 0` |

The challenge statements are over `ℂ`. The proofs work over any field, except those of the
uniqueness statements (`theorem_1_unique`, `theorem_1_hom`, `prop_9_unique`, `prop_9_hom`,
`conjecture_8_plus_unique_odd`, `conjecture_8_plus_unique_even`) and of the other statements
for `β = δ_s + ε_t` (`conjecture_8_plus_exists`, `conjecture_8_plus_odd`, `conjecture_8_plus`)
and of the chain-sum formula (`chain_*`, `dchain_*` except `dchain_plus_derivative`) and off the
hyperplane (`*_off`) and of the Borel subalgebra (II) (`eps_*`), which need characteristic zero.

* `OddSingularVector/Singular.lean`: the vector is annihilated by `n⁺`, for any vector of weight
  `λ` annihilated by `n⁺` in any `U(gl(m|n))`-module. The sum over subsets is replaced by the
  recursion `h_p^x = E_{x,p} v`, `h_{r+1}^x = c_{r+1} h_r^x + E_{x,r+1} h_r^{r+1}`, for which
  `S v = h_{q-1}^q` (`OddSingularVector/Recursion.lean`), and an induction on `r` (`Stage`).
* `OddSingularVector/Model/`: a model of the Verma module, which the paper takes from the PBW
  theorem. On the super Fock space (polynomials in the even variables tensor the exterior algebra on
  the odd variables) the operators `rho lam i j` are built row by row (`step`) and satisfy the
  relations of `gl(m|n)` (`rho_rel`); the vacuum has weight `λ` and is annihilated by `n⁺`, so there
  is a homomorphism `M(λ) → Model lam`. In the model `S v` is computed and is not zero.
* `OddSingularVector/Span.lean`, `OddSingularVector/Weight.lean`: the Verma module is spanned by
  the ordered monomials `E_{a₁,b₁} ⋯ E_{a_k,b_k} v_λ⁺` (`a_i > b_i`, `a₁ ≥ ⋯ ≥ a_k`), and a vector of
  weight `λ - β` is a combination of the chains `E_{q,r₁} E_{r₁,r₂} ⋯ E_{r_k,p} v_λ⁺`.
* `OddSingularVector/Model/Unique.lean`: uniqueness. In the model a chain is a monomial in the
  creation operators and the annihilation operators read off coefficients; a combination of chains
  annihilated by the `E_{a,a+1}` is determined by the coefficient of its longest chain.

* `OddSingularVector/GLShapovalov.lean`: Corollary 3, existence half: the Cartan elements `C_k` act on
  `v_λ⁺` by the scalars `c_k(λ)` (`cCart_smul_hwv`, a list induction for the product), so
  `θ_β v_λ⁺ = ∑_J d_J E_J v_λ⁺ = S_{-β} v_λ⁺`; with Theorem 1 a singular vector.

* `OddSingularVector/GlOffHyperplane.lean`: off the hyperplane for `gl(m|n)`, by the Casimir
  argument in `U(gl(m|n))` (no model): `Ω = ∑_{i,j} (-1)^{|j|} E_{i,j} E_{j,i}` commutes with every
  `E_{k,l}` (four double sums with a Kronecker delta cancel in pairs), hence is central; on a vector
  of weight `μ` annihilated by `n⁺` it acts by a scalar `HvalGL μ`, and
  `HvalGL λ - HvalGL (λ - β)` is twice the left-hand side of `Atypical`.
* `OddSingularVector/OSP/`: Proposition 9, first part. The generators `T a b` of `U(osp)` satisfy
  the relations of `gl(N|M)`, so the first half of Theorem 1 (proved for every module) applies; the
  remaining positive root vectors span a subspace stable under the bracket with `gl(N|M)`, so they
  annihilate `S v` as well. Each relation of `U(osp)` comes from an identity between matrices.
  Non-vanishing (`OSP/Model.lean`, `Restrict.lean`, `Intertwine.lean`, `Existence.lean`): `osp` is put
  inside `gl(V)`, with the basis of `V` ordered so that the positive root vectors of `osp` are upper
  triangular, and the model of `Model/` (which works for every parity sequence) is restricted to
  `osp`; no bracket of `osp` has to be computed, because the relations of `U(osp)` are the brackets of
  the matrices. Setting the variables outside a block to zero maps this module to the model of
  `gl(N|M)`, compatibly with the generators `T a b`, and sends `S v` to the vector of `gl(N|M)`.
  Uniqueness (`OSP/Unique.lean`): `U(osp) v` is spanned by the vectors `x₁ ⋯ x_k u v` with
  `u ∈ U(gl(N|M))` and the `x_i` negative root vectors outside `gl(N|M)`; the sum of the Cartan
  generators separates the part with `k = 0`, which contains the vectors of weight `λ - β`; and the
  uniqueness argument of `gl(N|M)`, proved for any module that maps to the model, applies.

* `OddSingularVector/OSP/` (`Star`, `Lower`, `PBW`, `Graded`, `Symbol`, `Invariant`, `Gradient`,
  `Weights`, `SingFam`, `UniqueB`) and `Model/Degree.lean`: the uniqueness half of Conjecture 8 for
  `osp(2M+1|2N)` and `β = δ_s + ε_t`. The algebra is graded by the eigenvalues of
  `C_δ = ∑ T a a` over the `δ`'s, with `g_0 = gl(N) ⊕ so(2M+1)`; a vector of weight `λ - β` has
  degree `-1`, so it is `∑_c f_c u_c v` with `f_c` the odd lowering root vectors and `u_c` in
  `U(n_0^-)` (`Graded.lean`). In the model these vectors have leading terms, polynomials times an
  odd variable, which gives their linear independence and a symbol `(P_c)` (`PBW.lean`). If the
  vector is annihilated by the positive part of `g_0`, the symbols of top degree satisfy linear
  differential equations (`Symbol.lean`), the generic element of `n_0^+` commutes with the matrix
  of the symbols (`Invariant.lean`, by the cyclicity of the trace), and elimination leaves only
  the symbol at the root vector of the simple odd root, an invariant polynomial. An invariant
  polynomial involves only the simple root vectors (`Gradient.lean`), hence is a monomial fixed by
  the weight; so two such vectors are proportional (`UniqueB.lean`). No atypicality is used.

* `OddSingularVector/OSP/` (`RowD`, `GradientD`, `UniqueGen`, `UniqueD`): the same for
  `osp(2M|2N)`. The generic element of `n⁺` of `so(2M)` has no entry between the two middle
  positions, so two steps change. Rows (`RowD.lean`): the equations `𝒴 a = 0` leave one relation
  between the two middle entries of a column `a` of the matrix of the symbols; a second relation
  comes from one more element commuting with the generic element, `e_1 ∧ ζ` with `ζ` in the
  kernel of `𝒴`, that is, from a combination of the derivations that vanishes identically; its
  coefficients solve a triangular system. Invariants (`GradientD.lean`): at the fork of the
  Dynkin diagram the chain of equations is replaced by three equations in three unknowns, whose
  determinant is twice a product of variables. For `M = 1` there is no root vector of `so(2)`;
  the symbol at `T N (N-1)` vanishes because of its weight, and the symbol sits at `Q (N-1) N`
  (`UniqueD.lean`). The last steps, common to the two series, are in `UniqueGen.lean`.

* `OddSingularVector/OSP/` (`Casimir`, `CasScalar`, `HvalShift`, `LemmaA`, `Reduce`, `OddLast`,
  `Chain`, `Exist`, `Limit`, `Line`, `Family`) and `Model/Affine.lean`: the existence half of
  Conjecture 8 for `β = δ_s + ε_t`, for the two series. With the grading above, `g_0 = gl(N) ⊕ so`.
  (1) Reduction (`LemmaA.lean`, `Reduce.lean`): a vector `w` of weight `λ - β` annihilated by the
  positive part of `g_0` is annihilated by `n⁺` when `λ` is `β`-atypical. The quadratic Casimir
  operator of `osp` acts on the model by a scalar; in its ordered form, on `w`, the terms of `g_0`
  vanish and the scalar parts differ by `-4 (λ + ρ, β)` (`HvalShift.lean`), so
  `∑_c f_c e_c w = 0`, the sum over the odd root vectors of degree `∓1`; the `e_c w` have degree
  `0` and the linear independence of `PBW.lean` gives `e_c w = 0`.
  (2) Construction (`Chain.lean`, `Exist.lean`): let `φ` be the odd root vector of weight `-β`.
  The Casimir operators `Ω'` of `gl(N)` and `Ω''` of `so` act on a vector `u φ' vac` (`u` in
  `U(n_0^-)`, `φ'` an odd root vector of degree `-1`) by a scalar modulo the vectors of the same
  kind with a higher `φ'`. The product of the factors `Ω' - c'`, `Ω'' - c''` over the root
  vectors higher than `φ`, applied to `φ vac`, is annihilated by the positive part of `g_0`, has
  weight `λ - β`, and equals `κ(λ) φ vac` modulo the vectors with another `φ'`; so it is not zero
  when the product `κ(λ)` of the differences of the scalars is not zero (`OddLast.lean`: the
  vectors `u φ' vac` are linearly independent).
  (3) Limit (`Line.lean`, `Limit.lean`, `Family.lean`): along the line `λ + τ β` the factors of
  `κ` are affine in `τ` with slopes `2`, `-4` or `-8`, so `κ` vanishes at finitely many points.
  The equations "weight `λ - β`, annihilated by the positive part of `g_0`" are affine in `τ`
  (`Model/Affine.lean`), on a finite-dimensional space of vectors that does not depend on `τ`;
  a linear system that has a non-zero solution for infinitely many `τ` has one for every `τ`,
  in particular at `τ = 0`. This argument alone gives no formula at the weights where the
  candidate vanishes; the explicit formula, and the exact set where it vanishes, are the next two
  items.

* `OddSingularVector/Defs/OSPChain.lean` and `OddSingularVector/OSP/` (`ChainAbs`, `ChainScalar`,
  `ChainModel`, `ChainFormula`): a formula for the vector. For a position `p` of a `δ` and a
  vector `i₀` of the block of the `ε`'s, `chainO` is the sum over the subsets `I` of the positions
  of that block before `i₀` and `J` of the positions of the `δ`'s after `p` of
  `∏_{x ∉ I} A(x) ∏_{k ∉ J} B(k)` times the product of the root vectors along the two chains
  (`F x y` is the root vector with matrix `E_{x,y} - θ E_{ȳ,x̄}`); `A`, `B` are linear forms in
  `λ`. The three choices of `i₀` give the roots `δ_s + ε_t`, `δ_s - ε_t` and `δ_s`.
  (1) `ChainAbs.lean` (no `osp`): if `Ω E_i = c_i E_i + κ ∑_{l < i} L_{i,l} E_l` and the `L_{i,l}`
  commute with `Ω`, then `∏_{x < i} (Ω - c_x) E_i` is the sum over the chains below `i` with the
  coefficients `κ^{|I|} ∏_{x ∉ I} (c_i - c_x)`. The proof uses a parameter `γ` in place of `c_i`
  (the chain sum is `(χ_i / (X - γ))(Ω) E_i`) and no genericity.
  (2) `ChainModel.lean`: the two Casimir operators in triangular form (the constants are `4` and
  `2`), and the lemma applied to each block: the candidate `wCas` of the existence proof is a
  double sum over chains. `ChainScalar.lean`: the differences of the Casimir scalars are `4 A(x)`
  and `2 B(k)`; the Casimir scalar of `osp` for the weights `λ - (δ_s - ε_t)` and `λ - δ_s`.
  (3) `ChainFormula.lean`: `wCas = 4^{|R|} 2^{|C|} · chainO · vac`; Lemma A for any weight `μ`
  with the Casimir scalar of `λ`; the chain-sum vector of the Verma module has degree `-1`, where
  the map to the model is injective, so it has weight `λ - β` and is annihilated by `n⁺` on the
  hyperplane. It is not zero when no `A(x)`, `B(k)` vanishes (the product is the scalar `κ`).
  The formula is not in the paper, but its `g_0` part is classical: it is the lowering-operator
  formula of the Mickelsson–Zhelobenko algebras (see Molev's survey, arXiv:math/0211289), and the
  product of Casimir factors is the projection given by the characteristic identities.

* `OddSingularVector/OSP/` (`ChainTopAbs`, `ChainTop`, `ChainTopD`, `ChainZero`): where the
  chain-sum vector vanishes. In the model a chain with `k` letters has degree `k`, so only the
  longest chains contribute to the top degree. The abstract chain sum satisfies a recursion when
  the largest element is added to the set, and, filtered by the degree, only the step to the
  nearest earlier position survives (`ChainTopAbs.lean`); the top term is a power of `4` and of
  `2` times the creation part of the odd letter applied to a product of linear polynomials
  (`ChainTop.lean`), which is not zero. This settles `osp(2M+1|2N)` and the roots `δ_s - ε_t`.
  For `so(2M)` and `δ_s + ε_t` the chain has to pass the two middle positions, between which the
  root vector is zero: two chains have the top degree, their top polynomials are equal, and the
  coefficients add up to `-8 l_t` (`ChainTopD.lean`). So the vector is not zero when `l_t ≠ 0`.
  When `l_t = 0` its degree drops by one; by the uniqueness theorem the top degree of a non-zero
  vector annihilated by the positive part of `g_0` depends only on the weight difference, so the
  vector is zero (`ChainZero.lean`). Where it is not zero it spans, by the uniqueness of the
  homomorphism.

* `OddSingularVector/OSP/ChainDiv.lean`: the chain-sum vector divided by `2 l_t`. Along `λ + τβ` the
  scalars of the chain sum are polynomials `F(τ)`; the Taylor expansion at `τ = -l_t` (`Polynomial.divX`)
  gives `chainO λ = chainO (λ - l_t β) + l_t ∑ (divX F)(-l_t) · (chain monomial)` (`chainO_eq_Div`). The
  first term vanishes in `M(λ)`: its vector in `M(λ - l_t β)` is zero (`l_t = 0` there), the chain
  monomials act on the model independently of the weight, and the model is injective in `δ`-degree `-1`
  (`inj_Zs`) (`chainO_star_smul_Div`). The coefficients are polynomials in `λ` (`cpolyDiv`, `coefDiv`);
  at `l_t = 0` they are the coefficients of `τ`, which give `dchainO` (`chainCoefO_one`).

* `OddSingularVector/OSP/Example10Br.lean`, `OddSingularVector/OSP/Example10.lean`: Example 10. In the
  enveloping algebra (on any module) the chain-sum element is `-2 (λ_1 + 2)` times the corrected vector,
  and `dchainO` is `-2` times it where `λ_1 + 2 = 0`: the chain sum is expanded over the 32 subsets of
  its rows, every word is written in the canonical lowering generators and normal-ordered with the
  brackets of the even ones (15 lemmas from `gen_T_T`, `gen_T_Q` and the supercommutation of the `Q`),
  and both sides become combinations of the 15 normal words of weight `-β` (generated by
  `scripts/gen_example10_cert.py` of the project notes). The other statements follow from the certified
  chain-sum statements where `l_1 ≠ 0` and from those of `dchainO` where `l_1 = 0`; the weight is
  computed word by word.

* `OddSingularVector/OSP/OffHyperplane.lean`: off the hyperplane. The Casimir-type operator
  `Cas (Sall odd)` acts on the image of `M(λ)` in the model by the scalar `H(λ)` of the vacuum
  (`Cas_repO`); in normal order (`Cas_apply`) it acts on a vector of weight `μ` annihilated by the
  raising operators `F_{j,i}` by `H(μ)`, and these raising operators are, up to sign, the operators
  of the positive generators (`ThF_up_of_primitive`). So `(H(λ) - H(λ - β)) w = 0` for a vector
  `w` of weight `λ - β` annihilated by `n⁺`; the difference is `-4` times the left-hand side of the
  atypicality condition (`Hval_shiftPlus`, `Hval_shift`, `Hval_shiftZero`), and on the vectors of
  `δ`-degree `-1` the map to the model is injective (`inj_Zs`). A homomorphism is determined by the
  image of the highest weight vector, which is such a vector.

* `OddSingularVector/OSP/ChainUniqueAll.lean`: the root `δ_s` for `M = 0`, `osp(1|2N)`. Here
  `g_0 = gl(N)` and the odd lowering generators are the `Rm a`; the highest odd generator
  `T N (N-1)` of `UniqueB.lean` does not exist, and its place is taken by `Rm (N-1)`, the root
  vector of `-δ_1`. In the row `none` of the matrix of the symbols the entries in the columns
  `(0, b)`, `b + 1 < N`, vanish (`col_elim`), and by its symmetry they are the symbols at `Rm b`;
  the remaining symbol is invariant, so it involves only the simple generators of `gl(N)`
  (`pderiv_eq_zero_of_invB`), and its exponent is fixed by the weight (`topData_zero`). The last
  steps are those of `UniqueGen.lean`.

* `OddSingularVector/OSPE/`: the Borel subalgebra (II) of `osp(2M|2N)` (the `ε`'s first;
  `Defs/OSPEps.lean`), in parallel with the files of (I), with the order `posE`, the `ε`-degree `dE`
  and `g_0 = gl(M) ⊕ sp(2N)`. `Model` (the Fock model of the order (II)); `Weight` (the weight of
  `chainE • v`, in any module); `Lower`, `PBW`, `Graded`, `Inj` (the vectors of `ε`-degree `0` and
  `-1`, their leading terms in the model, injectivity there; the long root `Q a a` has leading
  coefficient `2`); `Casimir`, `CasScalar`, `HvalE` (the Casimir operator in normal form for `posE`;
  its scalar is `2 (μ, μ + 2ρ)`), `OffModel`, `Off` (off the hyperplane); `ChainModel` (the two
  Casimir operators of `g_0` on `F_{i,j} vac` in triangular form, constants `-4` and `-2`),
  `BlockScalars`, `ChainExp`, `ChainInv`, `ChainFormula` (the product of the shifted Casimir
  operators is `(-4)^{|R|} (-2)^{|C|} chainE · vac`; by Cayley–Hamilton for the triangular systems it
  is annihilated by `n_0⁺` for every `λ` — no limit argument), `LemmaA`, `Spec` (annihilation by
  `n⁺` on the hyperplane); `ChainTop` (the top term in the model: the vector never vanishes; the
  inner block has no vanishing letter, the middle step is the long root); `Symbol`, `Weights`,
  `SingFam`, `Invariant`, `Gradient`, `Unique` (two vectors of `ε`-degree `-1` and the same weight
  annihilated by `n⁺` are proportional, for every `λ`; the corner generator is the root vector of
  `-(ε_M - δ_1)`, the pivots are those of `gl(M)` and `sp(2N)`); `Hom`, `Main`.

* `OddSingularVector/D21/`: `D(2,1;α)` (`Defs/D21.lean`), for every `α` and every field of
  characteristic zero, without a Casimir argument (for `α = 0, -1` the invariant form degenerates).
  `Basic`, `Calc`, `Exist`: in the enveloping algebra, `W(λ) v` is a combination of at most four
  vectors `F_1^a F_2^b V(t) v`; `E 0`, `E 1`, `E 2` annihilate it for every `λ`, and the simple odd
  root vector sends it to `-2^k` times the left-hand side of `AtypicalD` times
  `F_1^{[s 1]} F_2^{[s 2]} v` (using `c_0 + c_1 + c_2 = 0`). `Span`, `WtSpace`: `M(λ)` is spanned
  by the words in the lowering generators; projecting to the weight `λ - β` (independence of the
  simultaneous generalised eigenspaces) leaves the vectors of the expansion. `Struct`,
  `JacobiA`–`JacobiF`, `Jacobi`, `Model`, `Main`: the adjoint representation puts `D(2,1;α)` into
  `gl(9|8)` (basis ordered by height, so the Borel subalgebra is upper triangular) and the Fock
  model of `Model/` restricts to it; its relations are the super Jacobi identity, checked entry by
  entry by the kernel (the structure constants are `bP + α bQ` with integer tables, so every entry is
  a polynomial of degree at most `2` in `α` with integer coefficients; 153 `decide` theorems,
  generated by a script of the project notes). The lowering generators act independently of `λ`.
  `Indep`, `Final`: a relation `u v_λ = 0` (`u` a combination of lowering monomials) holds in the
  model for every `λ'`, and raising operators at suitable `λ'` give linear independence; hence
  `W(λ) v ≠ 0`, a vector of weight `λ - β` annihilated by `E 1`, `E 2` is a multiple of `W(λ) v`
  (for every `λ`), and off the hyperplane the simple odd root vector gives zero.

* `OddSingularVector/G3/`: `G(3)` (`Defs/G3.lean`), over every field of characteristic zero.
  `Table`, `Index`, `Struct`, `Rel`, `RelChk`: the rational structure constants `bcG` and the
  bracket in the enveloping algebra, from the existential relations of `RelG` (for `G_2` the matrix
  identity, for two odd generators the trace condition, checked for the given coefficients).
  `JacobiA`–`JacobiD`, `Jacobi`, `Model`: the super Jacobi identity (kernel `decide`, pair by pair)
  and the Fock model of `gl(17|14)` restricted along the adjoint representation; the lowering
  generators act independently of `λ`. `PBWWord`, `PBWSpan`, `PBWTop`, `PBWIndep`: in `δ`-degrees
  `0` and `-1` the weight spaces are spanned by the ordered words `y^n v` and `V_q⁻ y^n v` (`y^n` a
  monomial in the six negative root vectors of `G_2`), which are linearly independent (their top
  terms in the model). `Basic`, `CertBr`, `CertPrim`, `CertR0`–`CertR6`, `MainR0`–`MainR6`, `Main`:
  certificates generated by a script of the project notes and checked by Lean, one file for each
  root (the weight space `λ - β` has dimension 10, 18, 1, 4, 2, 27, 7 for `δ + ε_1`, `δ + ε_2`,
  `δ + ε_3`, `δ - ε_1`, `δ - ε_2`, `δ - ε_3`, `δ`): the action of `E_1`, `E_2` and of the simple
  odd root vector `e_*` on the basis by normal ordering (236 bracket lemmas); a vector `W(λ) v`
  with polynomial coefficients, one of them `1`, annihilated by `E_1`, `E_2` for every `λ`, with
  `e_* W(λ) v = (2 (λ + ρ, β) - (β, β)) • U(λ) v`, `U(λ) v` with a non-zero constant coefficient;
  an `(N - 1)`-minor of the equations of `E_1`, `E_2` that is a non-zero constant, so that every
  vector of weight `λ - β` annihilated by `E_1`, `E_2` is a multiple of `W(λ) v`; the positive
  generators are generated by `E_1`, `E_2`, `e_*`. The vector of Definition 8.6 is in `G3/Form*` (below).

* `OddSingularVector/F4/`: `F(4)` (`Defs/F4.lean`), over every field of characteristic zero, in
  parallel with `G3/` (42 files). The model layer (`Table`, `Index`, `Struct`, `Rel`, `RelChk`,
  `JacobiA`–`JacobiE`, `Jacobi`, `Model`; the matrices of the spin representation are reduced to an
  integer table through an explicit `Λ(ℂ³) ≃ Fin 8`) puts `F(4)` into `gl(24|16)`. `PBW*`: spanning
  and independence in `δ`-degrees `0` and `-1` with the nine negative root vectors of `so(7)`.
  `Basic`, `CertBr`, `CertBr0`–`CertBr5` (410 bracket lemmas), `CertPrim`, `CertR0`–`CertR7`,
  `MainR0`–`MainR7`, `Main`: generated certificates, one file for each root (the weight spaces
  have dimension 1, 2, 4, 7, 8, 14, 26, 42), with the three simple root vectors `T 0 1`, `T 1 2`,
  `Rp 2` of `so(7)` and the simple odd root vector; for every root an `(N - 1)`-minor of the
  equations is a non-zero constant (also for the three roots where the vector of Definition 8.6
  vanishes on a hyperplane). The vector of Definition 8.6 is in `F4/Form*` (below).

* `OddSingularVector/D21/Borel*.lean`: the two other Borel subalgebras of `D(2,1;α)` (`Defs/D21Borel.lean`).
  `BorelIso`: for a permutation `σ` of the three copies of `sl(2)` and scalars `a_i ≠ 0` with
  `c_i = (∏ a_j) c'_{σ i}`, the algebra isomorphism `U(D(2,1;α)) ≅ U(D(2,1;α'))` with `E_i ↦ a_i E_{σ i}`,
  `F_i ↦ a_i⁻¹ F_{σ i}`, `H_i ↦ H_{σ i}`, `V_s ↦ (∏_{s_i} a_i) V_{s ∘ σ⁻¹}`; `BorelVerma`: it carries the
  Verma module, the primitive vectors, the weights, the hyperplane and `W` of the Borel subalgebra `k` to
  those of the Borel subalgebra `σ k`; `BorelMain`: with `σ k = 0` (`k = 2`: `σ = (0 2)`, `α' = -1 - α`;
  `k = 1`: `σ = (0 1)`, `∏ a = -(1 + α)`, `α' = -α/(1 + α)`, and for `α = -1` a 3-cycle, `α' = 0`) the
  certified statements of `Challenge/D21.lean` for `α'` give those for `k`, for every `α`; `BorelWeight`: the
  weight directly, and the homomorphisms of the Verma modules `VermaDk`.

* `OddSingularVector/F4ii/`: `F(4)` with the Borel subalgebra of row (ii) (`Defs/F4ii.lean`), on top of `F4/`
  (30 files; the algebra, the bracket table, `genF_mul` and the super Jacobi identity do not depend on the
  positive system). `Table`, `Struct`: the positions ordered by the height for row (ii) and the
  triangularity of the adjoint matrices (through the additivity of the weights, checked on the table);
  `Model`: the Fock model of `gl(24|16)` for these positions. `PBW*`: for the grading by the coefficient of
  `ε_1`, the weight spaces `λ - β` are spanned by the words `V ![false, b₁, b₂] d · y^n` (`y` the negative
  root vectors of `so(5)` and `F`), which are linearly independent. `CertBr0`–`CertBr3` (296 bracket
  lemmas), `CertBasic`, `CertPrim`, `CertR0`–`CertR7`, `MainR0`–`MainR7`, `Main`: generated certificates
  (`scripts/exceptional/gen_f4ii_cert.py` of the project notes) with the simple root vectors `E`, `T 1 2`,
  `Rp 2` and `V ![true, false, false] true`; the weight spaces have dimension 2, 1, 4, 2, 8, 4, 14, 7, and for
  every root an `(N - 1)`-minor of the equations is a non-zero constant.

* `OddSingularVector/G3/Form*.lean`, `OddSingularVector/F4/Form*.lean`: Definition 8.6
  (`Defs/G3Formula.lean`, `Defs/F4Formula.lean`). `FormBr`: the bracket lemmas still missing for a PBW
  normal ordering of `U(G_2)`, `U(so(7))`; `FormCas`: the Casimir element commutes with every basis element
  (both sides in PBW normal form) and acts by the stated scalar on primitive vectors; `FormR*`, one file for
  each root: the matrix of the Casimir element on the weight space `λ - β`, the factors of `W(λ)` applied one
  by one to `f_β v_λ⁺`, and `W(λ) v_λ⁺ = c(λ) • W_r` with the certified vector `W_r` of `CertR*` (`c` a
  non-zero constant, or `±2 (λ + ρ_{so(7)}, β̄)` for three roots of `F(4)`); `FormMain*`: the statements.
  Generated by scripts of the project notes (`gen_formula_g3.py`, `gen_formula_f4.py`).

## Stated, not proved

None: every file of `Challenge/` has a solution file and all its statements are proved.
`Challenge/D21Borel.lean` and `Challenge/F4ii.lean`, proved above, were stated only from their review until
their proof on 2026-11-23.

`Challenge/F4.lean` and `Challenge/G3.lean`, proved above, were until 2026-11-19 stated only.
`Challenge/F4.lean`: 4 statements for the exceptional Lie superalgebra `F(4)` with its distinguished Borel subalgebra
(row (i) of Table 3 of the paper of this repository; simple roots `½(δ - ε_1 - ε_2 - ε_3)`,
`ε_1 - ε_2`, `ε_2 - ε_3`, `ε_3`) and its eight odd positive roots `β = ½(δ ± ε_1 ± ε_2 ± ε_3)`: on
the hyperplane `2 (λ + ρ, β) = (β, β)` the vectors of weight `λ - β` annihilated by `n⁺` form a
line and `Hom_g(M(λ - β), M(λ)) = ℂ`; off the hyperplane there is no such vector and `Hom = 0`.
The definitions (`OddSingularVector/Defs/F4.lean`: `so(7)` by the matrices of `Defs/OSP.lean`, the
spin module `Λ(ℂ³)` by Clifford matrices, the odd-odd brackets by the moment maps of the trace
forms, the Verma module, the hyperplanes) were reviewed and frozen before the proofs were written.

`Challenge/G3.lean`:
4 statements for the exceptional Lie superalgebra `G(3)` with the Borel subalgebra of the second
row of Table 3 of the paper of this repository (simple roots `δ + ε_3`, `ε_1`, `ε_2 - ε_1`) and its
seven odd positive roots `β = δ + μ`, `μ ∈ {0, ±ε_i}` (including the non-isotropic root `δ`): on
the hyperplane `2 (λ + ρ, β) = (β, β)` the vectors of weight `λ - β` annihilated by `n⁺` form a
line and `Hom_g(M(λ - β), M(λ)) = ℂ`; off the hyperplane there is no such vector and `Hom = 0`.
The definitions (`OddSingularVector/Defs/G3.lean`: `G_2` as 14 matrices of `so(7)` written with the
matrices of `Defs/OSP.lean`, the odd-odd brackets by the moment maps of the trace forms, the
Verma module, the hyperplanes) were reviewed and frozen before the proofs were written.

## Computed, not proved

`scripts/check_statements.py` transcribes the definitions of `OddSingularVector/Defs/GL.lean` and
evaluates the statements above by exact computation in Verma modules for all `(m, n, p, q)` with
`m + n ≤ 6`, on random rational weights; it also checks that deliberately wrong variants of the
definitions make the statements fail. This is a test of the statements, not a proof.

`scripts/check_osp.py` does the same for `OddSingularVector/Defs/OSP.lean`, on the 12 algebras
`osp(2M|2N)`, `osp(2M+1|2N)` with `N + M ≤ 4`. It tests the definitions (the matrices of the
generators span a space of the dimension of `osp`, closed under the super bracket; they preserve one
even supersymmetric bilinear form; for `osp(2M|2N)` they are the root vectors printed in the paper,
with one sign corrected) and the statements (Proposition 9 including non-vanishing and uniqueness,
30 cases; Conjecture 8 for `δ_s + ε_t` at 10 random points).

The definitions of `OddSingularVector/Defs/OSPChain.lean` were transcribed literally into a script
of the project notes (outside this repository) and tested in the same way: 152 cases with
`N + M ≤ 4`, including `osp(1|2N)`, for the three kinds of roots.

## Not written in Lean

§2.3 (Kac modules: Lemma 4, Theorem 5, Remark 7), and the uniqueness claim of Corollary 3 (false as
printed: `θ_β` is unique only modulo the elements of `U(𝔟⁻)_{-β}` that annihilate `v_λ⁺` for every
`β`-atypical `λ`). Conjecture 8 for `D(2,1;α)`, `G(3)` and `F(4)` with all their Borel subalgebras with
one odd simple root, except the third one of `F(4)`, is proved, above.

Also not written in Lean: `F(4)` with its third Borel subalgebra with one odd simple root (row (iii) of
Table 3; no proof on paper), and the vector of Definition 8.6 for row (ii); for `F(4)` (i), the derivative of the vector of Definition 8.6 at the
three roots where it vanishes on a hyperplane, and Proposition 8.10(a) (the chain-sum form of that vector)
for `G(3)` and `F(4)`.

From Section 9 of the paper of this repository, also not written in Lean (short arguments on paper): the
second Borel subalgebra of `gl(m|n)` with one odd simple root, which exchanging the parities turns into the
distinguished one of `gl(n|m)`; `sl(m|n)` for `m ≠ n`, by restriction from `gl(m|n)`; and the list of the
Borel subalgebras with exactly one odd simple root. Borel subalgebras with several odd simple roots are not
treated, except `osp(2|2N)` with the `δ`'s first; neither are `sl(n|n)` and `psl(n|n)`.

## Differences from the paper

* The Verma module is defined as a quotient of `U(gl(m|n))` by a left ideal, not as an induced
  module. The two agree; with the quotient the first half of Theorem 1 needs no PBW theorem.
* The paper quotes the PBW theorem. Here the parts of it that are needed are proved: a module is
  constructed (`OddSingularVector/Model/`; the relations are not verified pair by pair but through
  brackets with the creation operators of one row and a formal Jacobi identity), and the Verma
  module is shown to be spanned by the ordered monomials (`OddSingularVector/Span.lean`). That the
  model is isomorphic to the Verma module is not stated as a theorem; only the linear independence
  of the chains is proved (`ChnV.eq_zero`), which is what uniqueness needs.
* Uniqueness: the paper compares coefficients by a descending induction on the size of the subset
  `J`. Here the same triangular structure is organized row by row, with no sums over subsets. It
  shows slightly more: the vectors of weight `λ - β` annihilated by `E_{a,a+1}` for `a ≤ q - 2`
  already form a space of dimension at most one, for every `λ`.
* Indices are positions `0, …, m + n - 1`; the dictionary is in `OddSingularVector/Defs/GL.lean`.
* `osp`: the paper gives the root vectors of `osp(2m|2n)` as matrices. The definition here uses
  these matrices, with the sign of `e_{δ_i - δ_j}` corrected (with the printed sign they do not span
  a Lie superalgebra), and takes the enveloping algebra of their span; no structure constant is typed
  in. The root vectors of `osp(2m+1|2n)`, which the paper does not print, are the ones that preserve
  the same bilinear form. The paper's proof of Proposition 9 is one sentence ("the same proof as for
  Theorem 1"); here it is reduced to Theorem 1 through the subalgebra `gl(N|M)`, which needs the
  embedding of `osp` in `gl(V)` for non-vanishing and a spanning statement for uniqueness.
