# Paper

*Odd singular vectors of Verma modules over the orthosymplectic Lie superalgebras.*

A self-contained paper for mathematicians (arXiv math.RT, cross-list cs.LO) about the odd singular
vectors of `osp(ℓ|2n)`, of the exceptional Lie superalgebras `D(2,1;α)`, `G(3)`, `F(4)` (Section 8),
and the Lean formalization in [`../lean`](../lean). It is separate from the website. Sections 1–8
are ordinary mathematics; everything about Lean is in Section 9 and Appendix A.

Status: **draft.** `main.pdf` (36 pages) is compiled from `main.tex` with Tectonic 0.17.0; the
build has no overfull boxes, no undefined references and no BibTeX warnings. The author list,
addresses and acknowledgements are left empty (see the comments in `main.tex`).

## Files

| File | Content |
| --- | --- |
| `main.tex` | the paper (`amsart`) |
| `refs.bib` | bibliography (BibTeX, style `amsplain`) |
| `main.pdf` | the compiled paper |

## Building

Any LaTeX engine with BibTeX works; the source uses only standard packages.

Packages: `amsart` and `amsplain.bst` (from `amscls`), `amsmath`, `amssymb` (`amsfonts`),
`amsthm`, `mathtools`, `enumitem`, `booktabs`, `longtable` and `array` (from `tools`),
`geometry`, `hyperref` (with `url`), `iftex`; under pdfLaTeX also `fontenc`, `inputenc`,
`lmodern`.

**Tectonic** (the build used for `main.pdf`; a single executable which downloads the packages it
needs on first run and runs BibTeX itself). From this directory:

```bash
~/.local/bin/tectonic main.tex
```

It writes `main.pdf` and nothing else (add `--keep-logs` for `main.log`, `main.blg`; do not
commit those).

**TinyTeX / TeX Live** (pdfLaTeX + BibTeX):

```bash
tlmgr install amscls mathtools enumitem booktabs geometry hyperref
```

```bash
latexmk -pdf main.tex
```

or, without `latexmk`: `pdflatex main`, `bibtex main`, `pdflatex main`, `pdflatex main`.

## What the paper claims, and what it does not

- Main theorem: for `osp(ℓ|2n)` with the Borel subalgebra of Liu–Luo–Wang (the `δ`'s first, any
  `ℓ`) or, for `ℓ` even, the one with the `ε`'s first, and for every odd positive root `β` and every
  weight `λ`: the singular vectors of weight `λ - β` form a line if `2(λ+ρ,β) = (β,β)` and are zero
  otherwise. So Conjecture 8 of Liu–Luo–Wang holds for these Borel subalgebras of `osp`. It does
  **not** claim the conjecture in general (other Borel subalgebras, `osp(2m+1|2n)` with the `ε`'s
  first are not treated; for the exceptional Lie superalgebras see below).
- Status of each statement (Table 1 of the paper): for the Liu–Luo–Wang Borel subalgebra (I), the
  conjecture for `δ_s ± ε_t`, `Hom = ℂ` for `δ_s` (every odd `ℓ`, `osp(1|2n)` included), the weight, `n⁺`-annihilation
  on the hyperplane, exact zero set and spanning property of the chain-sum vector, and, on the
  hyperplane `l_t = 0` where it vanishes, the same for its derivative along `β` (Proposition 6.4),
  and the vanishing off the hyperplane for all three kinds of roots (Corollary 3.4, the classical
  central-character argument; `δ_s` for every `ℓ` odd) are checked in Lean. For the Borel
  subalgebra (II) of `osp(2m|2n)` (the `ε`'s first) and `β = ε_p ± δ_q`: the weight of the
  chain-sum vector, `n⁺`-annihilation on the hyperplane, that it never vanishes, that it spans,
  `Hom = ℂ` on the hyperplane and `Hom = 0` off it are checked (`osp-eps`, 14 statements). For
  `D(2,1;α)`, `G(3)` and `F(4)` see the next item. In all 80 statements, 20 comparator configurations. So for both Borel subalgebras and all odd roots the
  statement "a line on the hyperplane, zero off it" is checked, with a checked explicit spanning
  vector at every atypical weight for the isotropic roots. Proved in the paper only: "`W/c₀` is a
  polynomial family" as stated (for (II), the value `c₀ = ±1`), and `n₀⁺`-annihilation off the
  hyperplane, which is a theorem of the development but not a checked statement. For (I) the formal
  existence proof of the conjecture uses a limit argument, not the formula; for (II) it uses the
  formula.
- Exceptional types (Section 8, proved in the paper): the same statement for
  `D(2,1;α)` (`α ≠ 0, −1`), `G(3)` and `F(4)` with the Borel subalgebras of Table 3 (the distinguished
  ones, the two other ones of `D(2,1;α)` with one odd simple root, and a second one of `F(4)`),
  including the non-isotropic root `δ` of `G(3)`; formula: one shifted Casimir product per simple
  ideal of `g_0`. Checked in Lean (`d21`, 7 statements): `D(2,1;α)` with the distinguished Borel
  subalgebra (first row of Table 3), Theorem 8.1 (zero off the hyperplane, a line on it, `Hom`), the
  weight of `W`, `W` singular on the hyperplane, `W ≠ 0` for every `λ`, `W` spans; stated for every
  `α` (for `α = 0, −1` the algebra is not simple, a side case that Section 8 does not consider); the
  Lean `W` uses trace-form Casimirs and is a non-zero multiple of the paper's for `α ≠ 0, −1`. The
  formal proof is a direct computation (weight spaces of dimension ≤ 4, a model in `gl(9|8)`), not
  the argument of Section 8. Checked in Lean (`g3`, 4 statements): `G(3)` with the distinguished
  Borel subalgebra (second row of Table 3), Theorem 8.1 for all seven odd positive roots, the
  non-isotropic `δ` included (a line on the hyperplane and `Hom = ℂ`, zero and `Hom = 0` off it);
  for `δ` this answers Sale's question on `dim Hom`. Also a direct computation (bracket table from
  the relations, a model in `gl(17|14)`, PBW in `δ`-degrees 0 and −1, per-root certificates checked
  by Lean on weight spaces of dimension 10, 18, 1, 4, 2, 27, 7), not the argument of Section 8; the
  `W` of Definition 8.6 and Proposition 8.10 are not formalized for `G(3)`. Checked in Lean (`f4`,
  4 statements): `F(4)` with the distinguished Borel subalgebra (row (i) of Table 3), Theorem 8.1
  for all eight odd positive roots `½(δ ± ε₁ ± ε₂ ± ε₃)`. The same kind of direct computation (a
  model in `gl(24|16)`, weight spaces of dimension 1, 2, 4, 7, 8, 14, 26, 42); the certificate
  vector has `m₀`-coefficient 1, so it vanishes nowhere, also for the three roots where `W`
  vanishes on a hyperplane (Proposition 8.10(c)); it is not compared with `W`. For `F(4)` too,
  `W` and Proposition 8.10 are not formalized. Not in Lean: `F(4)` with the Borel subalgebra (ii),
  the general framework (Lemmas 8.3, 8.4 included), and the two other `D(2,1;α)` Borel subalgebras (an isomorphism `D(2,1;α) ≅ D(2,1;α')` carries them to the
  checked case; that transfer is on paper only). One of the three `F(4)` Borel subalgebras with
  one odd simple root (grading of depth 4) is **not** covered, nor are Borel subalgebras with several
  odd simple roots. Computational checks (exact arithmetic) cover all rows of Table 3 (the second
  `F(4)` Borel subalgebra with a run an order of magnitude smaller than the others). Literature: `D(2|1;ζ)` is Cheng–Wang (as stated in LLW); for
  `G(3)`, Cheng–Wang (2018, §1.5) call the odd-reflection formulas unknown, and Sale constructs the
  singular vector for the non-isotropic root `δ` (and for `δ_s` of `osp(2m+1|2n)`), leaving the
  dimension of `Hom` open; for `F(4)` a brief arXiv search found nothing. No priority is claimed.
- Table 2 of the paper (Section 1.3) gives the status by type of Kac's classification (basic types;
  `P(n)`, `Q(n)` and Cartan type are outside the conjecture). The classification facts were checked
  against Frappat–Sciarrino–Sorba (arXiv:hep-th/9607161, Sections 8–9, through a helper), not
  against Kac's paper or the Cheng–Wang book.
- The formula is **not** claimed to be new: its part inside `g_0` is the classical
  lowering-operator formula of Mickelsson–Zhelobenko algebras (Molev's survey, (2.16)–(2.17),
  (3.8); Mudrov–Stukopin), and the product-of-Casimirs form is the characteristic-identity
  projection. The existence of the homomorphisms is Musson's. The paper claims only that, in a
  limited search, it did not find the reduction (Proposition 3.3), the uniqueness theorem for all
  odd roots and all weights (Theorem 4.2), the resulting formula for `δ_s + ε_t`, and the
  normalisation `W = c₀ v`.
- Su–Zhang (arXiv:0911.0735v2): their vector for `osp(2m+1|2)`, `δ + ε_1`, was implemented with
  their root vectors; with the printed recursion (both readings of the undefined `λ_q`, `q < 0`)
  it is not annihilated by `n⁺` in `osp(3|2)`, `osp(5|2)`, `osp(7|2)`. The paper cites them for the
  shape of the vector only and says it could not reproduce the coefficients; it does not claim an
  error. Scripts: `projects/11-17-odd-singular-vector-formalization/playground/paper/su_zhang_*.py`
  in the workspace (outside this repository).
- The trusted definitions for (II) (`Defs/OSPEps.lean`, not in Liu–Luo–Wang) were reviewed against
  Sections 2 and 5 of the paper by a separate model instance before the proofs were written, and
  tested by exact computation (`osp(2m|2n)`, `m, n ≥ 1`, `n + m ≤ 5`). The same for `D(2,1;α)`
  (`Defs/D21.lean`), `G(3)` (`Defs/G3.lean`, reviewed against Section 8, also transcribed
  independently by the reviewer; tests: super Jacobi on 29791 triples, agreement with the structure
  constants of Section 8.4, 1645 (root, weight) pairs) and `F(4)` (`Defs/F4.lean`, likewise; tests:
  Clifford relation and spin representation, super Jacobi on 64000 triples, agreement with the
  structure constants of Section 8.4, 1080 (root, weight) pairs).
- The unformalized arguments have been checked by a model reviewer and by exact computation, not by
  a human referee (Section 9.6). Section 8 was reviewed twice by separate model instances; the
  second review, given only the paper, found no ERROR and 3 GAP / 14 MINOR points, all addressed
  (it also recomputed Lemma 8.4 and Proposition 8.10 for `F(4)` (i) in exact arithmetic).

## Open items before submission

Mathematics:

1. A human check of Sections 3–6. The parts that differ from the reviewed theory note are:
   Lemma 4.1 (elementary proof of the Jordan type of regular nilpotents of `so(2m)`) and Steps 3–5
   of Theorem 4.2 (now infinitesimal, without the unipotent group); Proposition 5.6 and
   Theorem 5.9 (the parameter-`γ` proof and the Cayley–Hamilton argument, which replace a
   genericity argument; both are formalized, for the Borel subalgebras (I) and (II)).
2. Section 7.1: the termwise translation between formula (7) of Liu–Luo–Wang and `W` is not done.
3. Sections 7.2, 7.4 and 8.4 rest on computations whose scripts live outside the repository
   (workspace project `projects/11-17-odd-singular-vector-formalization/`: `scripts/exceptional/`,
   `playground/referee2/`, `playground/paper/`); decide whether to add them, together with the
   script that tests `Defs/OSPChain.lean` (152 cases), to the repository. The second, independent
   implementation of Section 8.4 (SageMath, λ symbolic, all 43 odd positive roots of the seven
   Borel subalgebras) is already in the repository, in `computations/exceptional/`.
4. Section 8: a human check (two model reviews so far, no errors found; Theorem 8.1 for `D(2,1;α)`,
   `G(3)` and `F(4)` with their distinguished Borel subalgebras is now also checked in Lean by
   another argument), in particular Lemma 8.4 (the `so(7)` spin case through `G_2`, which
   uses Kostant's theorem that regular nilpotent elements are conjugate), Theorem 8.8 (the
   Cayley–Hamilton argument) and Proposition 8.10(c) (the two chains have equal constants because
   `e_{ε1−ε2}` and `e_{ε3}` commute; the computations had found the resulting hyperplanes). The
   first implementation tested the second `F(4)` Borel subalgebra on 2923 (root, weight) pairs
   only; the second implementation computes it, like every other row, with λ symbolic (Theorem 8.1
   for every λ, `W` equal to the chain sum, `c` a non-zero constant). These are computations, not
   proofs.

Literature:

5. Su–Zhang, J. Algebra 357 (2012), 94–115: the journal version was not consulted and may differ
   from arXiv v2; check it, and consider writing to the authors before posting.
6. Not read: Khoroshkin (2004), Zhelobenko (1983), Tolstoy (1986, reduction superalgebras for
   `osp(m|2n)`), Algethami–Mudrov (2023), Mudrov (2016), the original papers on lowering operators
   (Nagel–Moshinsky, Pang–Hecht, Wong, Mickelsson, Bincer, Asherova–Smirnov–Tolstoy,
   Bracken–Green, Gould); Hartwig (arXiv:2608.30245) only in part. The papers citing Liu–Luo–Wang
   were not listed; MathSciNet and zbMATH were not searched. Repeat the search before submission.
7. That Mudrov–Stukopin's Theorem 7.3 applies to `U(osp(ℓ|2n))` was checked only informally (the
   paper does not use it).
8. Cheng–Wang (arXiv:1704.00846, `D(2|1;ζ)`) is cited only as stated in Liu–Luo–Wang; not read.
   Liu–Luo–Wang cite its Lemma 2.3, Sale cites Lemma 2.5 (probably different versions); check.
9. Section 8 literature: Cheng–Wang `G(3)` (arXiv:1804.06951v1, Kyoto J. Math. 62 (2022)) §1.5 was
   read in the arXiv version only; Sale (arXiv:1710.09966v3, "to appear in J. Algebra") was read
   through a helper, its published version was not found; Fulton–Harris Lecture 22 is cited for
   `G_2 ⊂ so(7)` without checking the page; papers on `G(3)` after 2018 and on `F(4)` were not
   searched systematically.
10. The master's thesis of Wang Zhihong (ECNU, 2022) is cited with a translated title; decide
   whether to cite it and how.

Formalization:

11. Rerun the twenty comparator configurations on Linux with the `landrun` sandbox at a tagged
   commit; Section 9.2 now says that the runs were made on macOS without the sandbox, thirteen on
   the sources of `445ee55`, `osp-conjecture` on `9b42926`, `osp-off-hyperplane` on `446aa5c`,
   `osp-chain-unique-all` on `23904b5`, `osp-eps` on `3d2f69f`, `d21` on `ecefb02`, `g3` on `8920e9d`, `f4` on `410a390`.
12. Make the Lean development public, with an archived snapshot; Section 9 gives the repository URL
   (currently private) and should also give the commit. Freeze the line counts of Section 9.5.

Policy (arXiv): generative AI tools are not listed as authors, and significant use must be
reported (arXiv moderation policy). New submitters to mathematics need an endorsement unless they
are authors of an earlier arXiv mathematics paper.

Decisions for the authors: author list and addresses; acknowledgements; review of Section 9.6
"How this work was produced" (a factual draft is in place).
