# Exceptional Lie superalgebras: singular vectors of all odd positive roots (computed)

D(2,1;α), G(3) and F(4) with the Borel subalgebras of Table 3 of the paper (`paper/main.tex`, Section 8),
the two other Borel subalgebras of D(2,1;α), and the third Borel subalgebra (iii) of F(4).
For every odd positive root β, with λ symbolic, there are two sides:

- **Direct solution.** Solve for the singular vectors of weight λ − β.
- **Formula.** Compute the product of shifted Casimir elements of Definition 8.6 and the chain sum of
  Proposition 8.10(a), and compare them with the direct solution.

Everything here is **computed** (exact arithmetic over ℚ, or ℚ(α) for D(2,1;α) with α an indeterminate). It
tests the statements of the paper; it proves nothing, and none of it is a Lean statement. The chain sum is the
classical lowering-operator formula of g₀, applied to g₋₁.

本目录是**算出来的**结果（精确运算），不是证明：对上述每个代数、每个 Borel、每个奇正根，直接求解与公式（Casimir 乘积、链和）两侧对比。

## Layout

| File | Content |
| --- | --- |
| `scengine.py` | Lie superalgebras from a bracket table over a field K: weights, simple roots and positivity, the super Jacobi check, the invariant form, ρ, PBW words of U(n⁻), Verma modules with symbolic λ, the systems `x · w = 0` and their solution with constant pivots |
| `algebras.py` | The bracket tables of D(2,1;α), G(3), F(4), transcribed from `lean/OddSingularVector/Defs/{D21,G3,F4}.lean` (G(3) and F(4) use the so(7) matrices of `Defs/OSP.lean`); the Borel subalgebras; names of weights |
| `run.py` | Everything for every odd positive root (see "Method"); writes `results/<case>.json` |
| `f4iii_locus.py` | F(4) (iii), the two roots of degree 3: the dimension of Sing at every λ, from minors and Gröbner bases; writes `results/F4-iii-locus.json` |
| `worked.py` | Site data `site/`: five worked displays "W = ∏ (Ωᵢ − cᵢ) f_β v = Σ chains = PBW form = c·v", an experiment record for all roots, an index |
| `results/` | One JSON per case (200 KB in all) |
| `site/` | For the website, in the format of `content/worked/` (128 KB) |

Cases: `D21` (simple roots ε₁−ε₂−ε₃, 2ε₂, 2ε₃), `D21-b2` (−ε₁+ε₂−ε₃, 2ε₃, 2ε₁), `D21-b3` (−ε₁−ε₂+ε₃, 2ε₁, 2ε₂),
`G3` (δ+ε₃, ε₁, ε₂−ε₁), `F4-i` (½(δ−ε₁−ε₂−ε₃), ε₁−ε₂, ε₂−ε₃, ε₃), `F4-ii` (½(ε₁−ε₂−ε₃−δ), δ, ε₂−ε₃, ε₃),
`F4-iii` (½(−ε₁+ε₂+ε₃−δ), δ, ε₁−ε₂, ε₂−ε₃). In each list the first root is the odd simple root α_*.

## Reproduce

SageMath as a library (passagemath 10.8.14), Python 3.12. Run from this directory:

```bash
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python passagemath-singular==10.8.14 passagemath-repl==10.8.14
.venv/bin/python run.py
.venv/bin/python f4iii_locus.py
.venv/bin/python worked.py
```

Do not install `passagemath-symbolics` into the same environment: with it, some multivariate computations in
libsingular crashed on this machine.

Measured on macOS arm64 (2026-11-19): `run.py` 5.5 s for all 7 cases and 43 roots, `f4iii_locus.py` 7.8 s,
`worked.py` 4.9 s, each with at most 200 MB of memory. The largest system has 42 unknowns (F(4) (i),
β = ½(δ+ε₁+ε₂+ε₃)). Nothing is large, so no system of equations is exported for later: every one is solved
here.

## The algebras: same basis as the Lean definitions

The basis, its names and the Cartan basis are those of the Lean files: D(2,1;α) `E i, F i, H i, V s`; G(3)
`G (L a b | S b a | K j), E, F, H, V p d`; F(4) `G (T a b | P a b | Q a b | Rp a | Rm a), E, F, H, V s d`.
The weight coordinates are the same as well: `lam[i]` here is `lam i` there (λ(H i); λ(K 0), λ(K 1), λ(H);
λ(T a a), λ(H)). The brackets are computed as the Lean relations state them: commutators of matrices written in
the basis, the actions on the odd part, and the odd–odd brackets by the moment maps solved from their trace
conditions. No structure constant is typed in. The code reads no Lean file; it is a transcription. Checked here:

- **Super Jacobi identity** on all triples of basis elements, with 0 failures in every case. Changing one
  structure constant gives 85 failures, so the check is not vacuous.
- **Invariant form:** the even supersymmetric invariant forms form a line, and the induced form on weights is
  proportional to `formD`/`formG`/`formF`.
- **ρ:** equals `rhoD`/`rhoG`/`rhoF`.
- **Positivity:** the positive roots computed from the simple roots are those of `IsPosD`/`IsPosG`/`IsPosF`.
- **Grading:** (G1) holds in every case; (G2) holds in every case except F(4) (iii), whose grading has degrees up to ±4 (its odd roots have degree at most 3).

## Method, for each odd positive root β

1. **Direct, Inv.** Compute the PBW basis of U(n⁻)_{−β}, with even letters first, then by height, then by
   weight, so the letters of g₋₁ come last. Write the equations "eᵢ · w = 0" for the simple root vectors of g₀,
   with λ symbolic. Two checks:
   - **Symbol criterion.** The degree-preserving blocks are injective below the top degree, and the top
     degree has one word m₀. So dim Inv_β(λ) ≤ 1 for every λ.
   - **The family w(λ).** Eliminate from the top degree down with constant pivots, giving w(λ) with
     polynomial coefficients and [w : m₀] = 1, for all of ℚ[λ].
2. **Direct, Sing.** Compute e_* · w = h(λ) · u(λ), with h = 2(λ+ρ,β) − (β,β) and u having a non-zero
   constant coordinate. Since n⁺ is generated by the simple root vectors, this gives, for every λ,
   Sing_β(λ) = ℂ w(λ) on H_β = {h = 0} and Sing_β(λ) = 0 off it (`every_lambda_statement`). Also:
   - the same system with all simple root vectors, on the hyperplane ring; its solution equals w on H;
   - one integral weight on H (kernel of the rational matrix: dimension 1) and one off H (dimension 0).
3. **Formula.** Find the simple ideals 𝔰ᵢ of [g₀, g₀] (connected components of the roots of degree 0). Let Ωᵢ
   be their Casimir elements for the trace form on g₋₁, cᵢ(μ) the eigenvalue of Ωᵢ on a highest weight vector,
   and Uᵢ(−β) the weights μ of g₋₁ with μ + β a sum of positive roots of 𝔰ᵢ.
   - **W.** W = ∏ᵢ ∏_{μ ∈ Uᵢ(−β), μ ≠ −β} (Ωᵢ − cᵢ(λ+μ)) f_β v_λ, computed in M(λ) (Definition 8.6).
   - **Chain sum.** The sum over 𝔰ᵢ-chains −β = μ₀, …, μ_a (over pairs of chains when there are two ideals)
     of 2^a N ∏_{μ skipped} (cᵢ(λ−β) − cᵢ(λ+μ)) · e_{−α₁} ⋯ e_{−α_a} f_{μ_a} v_λ (Proposition 8.10(a)). Here
     e_{−α} is dual to the basis vector e_α for the trace form, and [e_α, f_μ] = N_{α,μ} f_{μ+α}.
   - **Checks.** W equals the chain sum as polynomials, and W = c·w with c = [W : m₀]. Then c is checked
     against Proposition 8.10(b), (c).
   - **F(4) (i), the three roots of 8.10(c).** Check c = K (λ + ρ_so(7), β̄) for the form (εᵢ, εⱼ) = δᵢⱼ, that W
     vanishes on c = 0, and that ∂_β W = K (β̄, β̄) w there.
4. **F(4) (iii).** Steps 1–2 only, since there is no formula. For the two roots of degree 3 there is no word m₀
   (α_* would occur three times) and Inv is 7-dimensional, so `f4iii_locus.py` decides directly:
   - **On H.** Some (n−1)-minors of D(λ) generate the unit ideal, so the rank is n − 1 at every λ ∈ H.
   - **Off H.** Every full n-minor used is h·q. Minors are added, with rows chosen at points of the remaining
     common zeros, until the q's generate the unit ideal. So D(λ) has full rank off H.

**Normalisations.** Ωᵢ is the Casimir element for the trace form on g₋₁, not for the invariant form of g;
the root vectors are the Lean basis vectors. So the values of c and K below are those of this
normalisation and differ from the paper's by non-zero constant factors. The statements tested (c constant
and non-zero; c a multiple of (λ + ρ_so(7), β̄); ∂_β W = K (β̄, β̄) v) do not depend on the normalisation.

**D(2,1;α).** The computation is over ℚ(α), but the coefficients of w and W are polynomials in α, the symbol
blocks do not involve α (α enters only through the odd–odd brackets), and the constant coordinate of u is
α + 1 (for the invariant form normalised as computed). So the conclusions hold for every α ≠ −1. The integral
test point uses α = 2.

## Results

Notation: the "every λ" column is the statement of step 2. The "point / off H" column gives the kernel
dimension at one integral weight on H and one off it. Coordinates of λ: D(2,1;α): `l_i = λ(H_i)`; G(3):
`l_0, l_1, l_2 = λ(K_0), λ(K_1), λ(H)`; F(4): `l_a = λ(T a a)`, `l_3 = λ(H)`.

**D(2,1;α), all three Borel subalgebras** (`D21`, `D21-b2`, `D21-b3`; 4 roots each). Jacobi 0 failures; one
invariant form. For `D21` the positive roots equal `IsPosD` and the form is ∝ `formD`; ρ = (−1, 1, 1),
(1, −1, 1), (1, 1, −1) respectively. In all 12 cases:

- the weight spaces have dimensions 1, 2, 2, 4 and there are 1, 2, 2, 4 chains;
- the symbol criterion holds and the family w is found;
- every λ: true, with kernel 1 on H and 0 off H;
- Casimir product = chain sum, and W = c·w with **c = 1**.

**G(3)** (`G3`; positive roots = `IsPosG`, form ∝ `formG`, ρ = (1, 1, −5/2)):

| β | dim | chains | every λ | point / off H | Casimir = chains | c | W = c·w |
| --- | --- | --- | --- | --- | --- | --- | --- |
| δ+ε₃ | 1 | 1 | ✓ | 1 / 0 | ✓ | 1 | ✓ |
| δ−ε₂ | 2 | 2 | ✓ | 1 / 0 | ✓ | 2/3 | ✓ |
| δ−ε₁ | 4 | 4 | ✓ | 1 / 0 | ✓ | 2/3 | ✓ |
| δ (not isotropic) | 7 | 8 | ✓ | 1 / 0 | ✓ | −4/9 | ✓ |
| δ+ε₁ | 10 | 12 | ✓ | 1 / 0 | ✓ | −8/27 | ✓ |
| δ+ε₂ | 18 | 26 | ✓ | 1 / 0 | ✓ | 8/27 | ✓ |
| δ−ε₃ | 27 | 53 | ✓ | 1 / 0 | ✓ | −16/81 | ✓ |

**F(4) (i)** (`F4-i`; positive roots = `IsPosF`, form ∝ `formF`, ρ = (5/2, 3/2, 1/2, −3)):

| β | dim | chains | every λ | point / off H | Casimir = chains | c | W = c·w |
| --- | --- | --- | --- | --- | --- | --- | --- |
| ½(δ−ε₁−ε₂−ε₃) | 1 | 1 | ✓ | 1 / 0 | ✓ | 1 | ✓ |
| ½(δ−ε₁−ε₂+ε₃) | 2 | 2 | ✓ | 1 / 0 | ✓ | −1 | ✓ |
| ½(δ−ε₁+ε₂−ε₃) | 4 | 4 | ✓ | 1 / 0 | ✓ | −1 | ✓ |
| ½(δ−ε₁+ε₂+ε₃) | 7 | 8 | ✓ | 1 / 0 | ✓ | 1 | ✓ |
| ½(δ+ε₁−ε₂−ε₃) | 8 | 8 | ✓ | 1 / 0 | ✓ | −1 | ✓ |
| ½(δ+ε₁−ε₂+ε₃) | 14 | 20 | ✓ | 1 / 0 | ✓ | −(l₀ − l₁ + l₂ + 3/2) = −2 (λ+ρ_so(7), β̄) | ✓ |
| ½(δ+ε₁+ε₂−ε₃) | 26 | 42 | ✓ | 1 / 0 | ✓ | −(l₀ + l₁ − l₂ + 7/2) = −2 (λ+ρ_so(7), β̄) | ✓ |
| ½(δ+ε₁+ε₂+ε₃) | 42 | 85 | ✓ | 1 / 0 | ✓ | l₀ + l₁ + l₂ + 9/2 = 2 (λ+ρ_so(7), β̄) | ✓ |

For the last three rows (K = −2, −2, 2): W vanishes on c = 0, and there ∂_β W = K (β̄, β̄) w with
(β̄, β̄) = 3/4. This is Proposition 8.10(c).

**F(4) (ii)** (`F4-ii`; [g₀, g₀] = sl(2) ⊕ so(5), ρ = (1/2, 3/2, 1/2, 1)): the dimensions are 1, 2, 2, 4, 4, 8,
7, 14 and the chain counts (pairs) 1, 2, 2, 4, 4, 8, 8, 16. Every λ: ✓, point 1 / off H 0, Casimir = chains, and
W = c·w with c = 1, 1/2, −1, −1/2, −1, −1/2, 1, 1/2: all non-zero constants.

**F(4) (iii)** (`F4-iii`; G2 fails: degrees up to ±4, odd roots up to degree 3; no formula):

- **The six roots of degree 1** (dimensions 1, 2, 2, 4, 4, 8): the symbol criterion holds, the family w is
  found, and every λ: ✓ (point 1 / off H 0).
- **The two roots of degree 3**, ½(−δ+ε₁+ε₂+ε₃) and ½(δ+ε₁+ε₂+ε₃), with 16 and 31 words: the generic nullity on
  H is 1. The (n−1)-minors generate the unit ideal, so dim Sing = 1 at every λ ∈ H. Off H the full minors vanish
  only on H, so Sing = 0 there (`results/F4-iii-locus.json`).

So in every case tested the conclusion of Theorem 8.1 holds for every λ, including F(4) (iii), for which the
paper has no proof.

**Comparison with the paper:** no disagreement was found.

- The dimensions agree with the estimates from the Kostant partition function. For F(4) (i) they are
  1, 2, 4, 7, 8, 14, 26, 42.
- Proposition 8.10(a) holds exactly in every case: the Casimir product equals the chain sum.
- (b): c is a non-zero constant for D(2,1;α), G(3), F(4) (ii) and the five roots of F(4) (i) listed there.
- (c): the three roots of F(4) (i) have c = K (λ+ρ_so(7), β̄), and the derivative statement holds.

## Not done

- Lemma 8.4 (vectors of g₋₁ killed by the centraliser of Y) and Remark 8.11 (one Casimir element of g₀) are not tested here.
- Other Borel subalgebras of G(3) and F(4) are not tested.
- The test points are one weight on H and one off H per root. The "every λ" statements come from the
  symbolic computation, not from the points.
