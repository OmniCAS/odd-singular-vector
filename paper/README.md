# Paper

*Odd singular vectors of Verma modules for Borel subalgebras with one odd simple root.*

A self-contained paper for mathematicians (arXiv math.RT, cross-list cs.LO) about the odd singular
vectors of Verma modules over basic Lie superalgebras whose Borel subalgebra has one odd simple root:
`gl(m|n)`, `osp(ℓ|2n)` (the main new case, Sections 2–7), `D(2,1;α)`, `G(3)`, `F(4)` (Section 8);
what lies beyond (Section 9: every Borel subalgebra of `gl(m|n)`, `sl(n|n)`, odd reflections, the failure
of the dichotomy for several odd simple roots — complete for `D(2,1;α)`, two branches, a computed
classification for `osp`, `G(3)`, `F(4)` — and Kac modules); and the Lean formalization in [`../lean`](../lean). It is separate from the website. Sections 1–9
are ordinary mathematics; everything about Lean is in Section 10 and Appendix A.

Status: **draft.** `main.pdf` (69 pages) is compiled from `main.tex` with Tectonic 0.17.0; the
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

- Main theorem (Theorem A, Section 1.2): for the pairs (P1) `gl(m|n)`, both Borel subalgebras with
  one odd simple root; (P2) `osp(ℓ|2n)` with (I) (the `δ`'s first, Liu–Luo–Wang) or, for `ℓ` even,
  (II) (the `ε`'s first); (P3) `D(2,1;α)`, `α ≠ 0, −1`, its three Borel subalgebras with one odd
  simple root; (P4) `G(3)`, distinguished; (P5) `F(4)`, rows (i) and (ii) of Table 3 — and every odd
  positive root `β` (isotropic or not) and every `λ`: the singular vectors of weight `λ − β` are zero
  off `2(λ+ρ,β) = (β,β)` and form a line on it, spanned by an explicit polynomial family that
  vanishes nowhere. These are, up to automorphisms, all Borel subalgebras with exactly one odd
  simple root of these types except the third one of `F(4)` (Proposition 9.1; εδ-sequences, the
  `gl` case checked against Cheng–Wang's lecture notes arXiv:1001.0074 §1.5, the `osp` count proved
  in the paper and enumerated for small ranks; exceptional types by the enumeration of Section 8.1),
  plus `osp(2|2n)` with (I) (two odd simple roots). Corollary B: Conjecture 8 holds for the
  distinguished Borel subalgebra of every basic type except `psl(n|n)` (type A as `gl(m|n)` and,
  Proposition 9.3, `sl(m|n)` with `m ≠ n`). The conjecture is **not** claimed in general.
- Section 9 (written while closing the project, 2026-12-06, and extended when it was reopened,
  2026-12-07; proved here, not by a human; the text of 12-06 was read once by a separate model
  instance, the additions of 12-07 were not; not formalized except Theorem 9.16, `d21-mixed` and
  `d21-mixed-all`): Theorem 9.6, the dichotomy for **every** Borel subalgebra of
  `gl(m|n)` and every positive root, with the explicit vector `w_ij` (for the distinguished one this
  is LLW's Theorem 1). The vectors are **not** new: Musson (arXiv:2203.02813) gives Šapovalov elements
  of the same shape, Theorem 2.3 (`gl(N)`), 2.6 (distinguished), 3.7 (every Borel subalgebra with the
  distinguished even part, odd roots positive for both); not compared term by term. What is added is
  uniqueness for every `λ` and the vanishing off `H_β`;
  Corollaries 9.8, 9.9 (`sl(m|n)`, `m ≠ n`, every Borel; roots with support of type A in any basic
  type); Proposition 9.10 (`sl(n|n)`, `psl(n|n)`: the root-lattice-graded statement; the weight
  statement reduces to `Sing_{β+kσ}(λ) = 0`, computed for `n = 2, 3, 4`); Proposition 9.11 (by
  central characters the possible exceptions lie on an explicit finite union of affine subspaces of
  atypical weights, codimension ≥ `n − 1`; open for `n ≥ 5`); for the four Borel subalgebras of
  `sl(2|2)`, `psl(2|2)` that are neither distinguished nor anti-distinguished the weight statement
  fails (trivial: two root vectors of the same `h'`-weight; for `psl(2|2)` this is Musson's example,
  arXiv:2607.29155, end of §4.9); Lemma 9.12, Proposition 9.13 (odd reflections: existence on all of
  `H_β` and generic uniqueness, e.g. every Borel subalgebra of `osp`); Proposition 9.14, Corollary
  9.15 (the third Borel subalgebra of `F(4)`: six of its eight odd roots; the other two computed, and
  why the methods do not reach them); Theorem 9.16 (**failure**: `D(2,1;α)` with three odd simple
  roots, `β` their sum: `dim Sing_β(λ)` is 2 at `λ ∈ {0, β}`, 1 at the other points of `H_β`, 0 off
  it, checked in Lean; the dichotomy for the simple roots is proved here; with Theorem 8.1 this
  settles `D(2,1;α)` for every Borel subalgebra; read for an arbitrary Borel subalgebra, the
  conclusion of the conjecture fails there, not "the conjecture is false"); Section 9.8 (two
  branches: Lemma 9.17(ii) and Lemma 9.18 are Hirota's, arXiv:2502.14274, Proposition 3.24 and
  Lemma 5.14, cited, with short proofs; Propositions 9.19, 9.21, Corollary 9.20, Lemma 9.22;
  Proposition 9.23, an infinite family of failures in `osp(2m|2n)`, proved here); Section 9.9
  (**computed**: all Borel subalgebras of `osp` in small rank, 41 failures in 583 pairs, Tables 4,
  5; `G(3)`: 1 of 28 pairs, `F(4)`: 6 of 48, Table 6; the form of Question 9.28 with one Borel
  subalgebra is false, Conjecture 9.24 is the form with the whole class; Lemma 9.25; Remark 9.26, even
  roots, a by-product); Section 9.10 (Kac modules, Proposition 9.27: a classical argument, no
  novelty claimed; it does not give LLW's non-vanishing (14)); Question 9.28 and the open problems.
  The examples of dimension ≥ 2 are not called the first: Musson's `psl(2|2)` example has dimension
  2; for algebras with one-dimensional root spaces none was found in the literature checked.
  Programs and logs: `../computations/borels/`, `../computations/open/`.
- Status (Table 1, by type: dichotomy and explicit vector; Table 2, the finer `osp` statements):
  checked in Lean are the dichotomy for `gl(m|n)` with its distinguished Borel subalgebra (Theorem 1
  of Liu–Luo–Wang and, since `f111a25`, the half off the hyperplane, `gl-off-hyperplane`), for both
  Borel subalgebras of `osp` and all odd roots (with the chain-sum vector, its zero set, spanning,
  and the derivative where it vanishes), for all three Borel subalgebras of `D(2,1;α)` (`d21`,
  `d21-borel` since `902c883`, by an isomorphism `U(D(2,1;α)) ≅ U(D(2,1;α'))` in Lean), `G(3)`,
  and `F(4)` rows (i) and (ii) (`f4ii` since `902c883`), together with the vector `W` of
  Definition 8.6 for `D(2,1;α)`, `G(3)` and `F(4)` (i) (weight,
  annihilation on the hyperplane, spanning where non-zero, and where it vanishes: never, except for
  three roots of `F(4)` (i), where exactly on `(λ+ρ_so(7), β̄) = 0`; `g3-formula`, `f4-formula` since
  `d06ab31`, with the Casimir element for the trace form of `g₋₁`). Since `3b08d30` also: for `osp`,
  (I), `ℓ` even, `δ_s + ε_t`, that `W/2l_t` is a polynomial family that never vanishes and equals
  `½∂_β W` on `l_t = 0` (`osp-chain-div`); Example 10 of Liu–Luo–Wang with the two monomials
  corrected (`osp-example10`: weight, never zero, singular and spanning on the hyperplane, and
  `W = −2(b₁+2)` times it); the existence half of their Corollary 3 (`glshapovalov`). Since
  `5fd302f` also: the second Borel subalgebra of `gl(m|n)` (`gl-second`: the dichotomy with its
  explicit vector, and the isomorphism `U(gl(m|n)) ≅ U(gl(n|m))` of Proposition 9.2); `sl(m|n)`,
  `m ≠ n`, distinguished Borel subalgebra, for the subalgebra `Usl` of `U(gl(m|n))` generated by
  `sl(m|n)` (`sl`); the vector `W` for `F(4)` (ii)
  (`f4ii-formula`); and for the three roots of Proposition 8.10(c), `W = (λ+ρ_so(7), β̄)·v(λ)` with
  `v` a polynomial family in `U(n⁻)`, nowhere zero, singular on the whole hyperplane (`f4-div`).
  Since `c4fe298` also: `sl(m|n)`, `m ≠ n`, second Borel subalgebra (`sl-second`), and `Usl` is
  `U(sl(m|n))`, defined as the tensor algebra of the matrices of supertrace zero modulo the
  super-commutator relations (`sl-env`: `usl_env_iso`, without PBW). Since `b4665cf` also: for
  `D(2,1;α)` with three odd simple roots, `β = ε_1+ε_2+ε_3`, `λ = 0`, two linearly independent singular
  vectors and homomorphisms (`d21-mixed`). Since `a19dc71` also: the dimension for every `λ`
  (`d21-mixed-all`, 7 statements; with `d21-mixed`, Theorem 9.16). In all 159
  statements, 36 comparator configurations. Not written in Lean (as `lean/STATUS.md`): Kac modules (Proposition 9.27),
  the uniqueness part of Corollary 3, Proposition 8.10(a), the list of Proposition 9.1, and
  Section 9 from 9.3 on except Theorem 9.16 (every Borel subalgebra of
  `gl(m|n)`, the support reduction, odd reflections, the third Borel subalgebra of `F(4)`,
  `sl(n|n)`, `psl(n|n)`, the dichotomy for the simple roots in Theorem 9.16, Sections 9.8–9.10). Proved in the paper only, the results being checked by other
  arguments: for `osp` the normalisation `[v : m₀] = 1` and the values `c₀ = ±1`; the general
  framework of Section 8 and Proposition 8.12; the derivative statements (from `f4-div` by the
  Leibniz rule); Theorem A and Corollary B as such; everything in Section 9 beyond
  Propositions 9.2, 9.3 and Theorem 9.16. Computed only: `F(4)`, third Borel subalgebra, two roots of degree 3 at the
  non-generic points of `H_β`; `sl(n|n)`, `psl(n|n)` weight statement for `n = 2, 3, 4`; the classification
  of Section 9.9 (`osp` in small rank, all Borel subalgebras of `G(3)`, `F(4)`), the evidence for
  Conjecture 9.24, Remark 9.26; the check of Proposition 9.27. Not covered: the weight statement for
  `sl(n|n)`, `n ≥ 5`, on the sets of Proposition 9.11, and `n ≥ 3` for the other Borel subalgebras;
  proofs for the Borel subalgebras of `G(3)`, `F(4)` with several odd simple roots beyond
  Proposition 9.13; the strange and Cartan types; a formal proof of LLW's non-vanishing in Kac modules. The statuses are kept in Table 1, Table 2, Section 10 and Appendix A only, so that later
  Lean results are local edits there.
- Formal proofs that differ from the paper: for (I) the existence proof of the conjecture uses a
  limit argument, not the formula (for (II) it uses the formula); `D(2,1;α)`, `G(3)`, `F(4)` are
  direct computations (models in `gl(9|8)`, `gl(17|14)`, `gl(24|16)`, per-root certificates), not the
  argument of Section 8, and their certificate vectors are not compared with `W`; `gl(m|n)` off the
  hyperplane is a Casimir argument in `U(gl(m|n))` without the model; `Usl ≅ U(sl(m|n))` uses the
  projection `A ↦ A − (str A/(m−n))·1` instead of PBW; in Theorem 9.16 the linear independence statements use odd
  reflections into the `D(2,1;α)` model and isomorphisms `U(D(2,1;α)) ≅ U(D(2,1;α'))` instead of a PBW basis. The `D(2,1;α)` statements are
  made for every `α` (for `α = 0, −1` the algebra is not simple). Literature: `D(2|1;ζ)` is
  Cheng–Wang (arXiv:1704.00846, read on ar5iv 2026-12-06: distinguished Borel subalgebra; Lemma 2.3
  gives the singular vectors, Remark 2.1 states uniqueness without proof); for `G(3)`, Cheng–Wang (2018, §1.5) call the odd-reflection
  formulas unknown, and Sale constructs the singular vector for the non-isotropic root `δ` (and for
  `δ_s` of `osp(2m+1|2n)`), leaving the dimension of `Hom` open; for `F(4)` a brief arXiv search
  found nothing. Hirota (arXiv:2502.14274v6) and Musson (arXiv:2607.29155v3) were read by the control
  session on 2026-12-07; Musson arXiv:1710.10528 §2 (that `dim Hom ≤ 1` is not known in general) and
  Sale's Remark 4.3 are cited for what a helper reported. No priority is claimed.
- Section 9.11 recalls Kac's classification (`P(n)`, `Q(n)` and Cartan type are outside the
  conjecture). The classification facts were checked against Frappat–Sciarrino–Sorba
  (arXiv:hep-th/9607161, Sections 8–9, through a helper), not against Kac's paper or the Cheng–Wang
  book.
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
  a human referee (Section 10.6). Theorem A, Corollary B, Section 8.5 and Sections 9.1–9.2 were
  written last (2026-11-23) and have not been reviewed by a separate model instance; Sections 9.3 on
  (2026-12-06) were read once by a separate model instance (no ERROR; two GAPs filled); the additions of
  2026-12-07 (Theorem 9.16 with its proof, Proposition 9.11, Sections 9.8–9.10) were not. Section 8 was reviewed twice by separate model instances; the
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
5. Theorem A, Section 8.5 and Sections 9.1–9.2 (2026-11-23): a review by a separate model instance
   and a human check; Sections 9.3 on (2026-12-06): a human check (one model review); the additions of 2026-12-07: a
   review by a separate model instance and a human check. Computational checks so far: Proposition 8.12 for `gl(m|n)`, `m, n ≤ 3` (the programs
   of `computations/exceptional/` applied to `gl(m|n)`; script and log in the workspace,
   `playground/paper/glcheck/`), and the count of Proposition 9.1 for `gl(m|n)`, `m, n ≤ 3`, and
   `osp(ℓ|2n)`, `ℓ ≤ 7`, `n ≤ 3` (`playground/paper/borels/`). The `osp` part of Proposition 9.1 was
   not compared with the Cheng–Wang book (only the `gl` parametrisation, with their lecture notes).

Literature:

6. Su–Zhang, J. Algebra 357 (2012), 94–115: the journal version was not consulted and may differ
   from arXiv v2; check it, and consider writing to the authors before posting.
7. Not read: Khoroshkin (2004), Zhelobenko (1983), Tolstoy (1986, reduction superalgebras for
   `osp(m|2n)`), Algethami–Mudrov (2023), Mudrov (2016), the original papers on lowering operators
   (Nagel–Moshinsky, Pang–Hecht, Wong, Mickelsson, Bincer, Asherova–Smirnov–Tolstoy,
   Bracken–Green, Gould); Hartwig (arXiv:2608.30245) only in part. The papers citing Liu–Luo–Wang
   were not listed; MathSciNet and zbMATH were not searched. Repeat the search before submission.
8. That Mudrov–Stukopin's Theorem 7.3 applies to `U(osp(ℓ|2n))` was checked only informally (the
   paper does not use it).
9. Cheng–Wang (arXiv:1704.00846, `D(2|1;ζ)`): Section 2 read on ar5iv (2026-12-06), the published
   version not. Liu–Luo–Wang cite its Lemma 2.3, Sale cites Lemma 2.5 (probably different versions);
   check.
10. Section 8 literature: Cheng–Wang `G(3)` (arXiv:1804.06951v1, Kyoto J. Math. 62 (2022)) §1.5 was
   read in the arXiv version only; Sale (arXiv:1710.09966v3, "to appear in J. Algebra") was read
   through a helper, its published version was not found; Fulton–Harris Lecture 22 is cited for
   `G_2 ⊂ so(7)` without checking the page; papers on `G(3)` after 2018 and on `F(4)` were not
   searched systematically.
11. The master's thesis of Wang Zhihong (ECNU, 2022) is cited with a translated title; decide
   whether to cite it and how.

Formalization:

12. Rerun the thirty-six comparator configurations on Linux with the `landrun` sandbox at a tagged
   commit; Section 10.2 now says that the runs were made without the sandbox (on macOS, and for
   `sl-second`, `sl-env`, `d21-mixed`, `d21-mixed-all` and a full run of the other thirty-four on `c4fe298` on the
   Linux build server, where `landrun` is not installed), thirteen on
   the sources of `445ee55`, `osp-conjecture` on `9b42926`, `osp-off-hyperplane` on `446aa5c`,
   `osp-chain-unique-all` on `23904b5`, `osp-eps` on `3d2f69f`, `d21` on `ecefb02`, `g3` on `8920e9d`, `f4` on `410a390`, `gl-off-hyperplane` on `f111a25`, `g3-formula` and `f4-formula` on `d06ab31`, `d21-borel` and `f4ii` on `902c883`, `glshapovalov`, `osp-example10` and `osp-chain-div` on `3b08d30`, `gl-second`, `sl`, `f4ii-formula` and `f4-div` on `5fd302f`, `sl-second` and `sl-env` on `c4fe298`, `d21-mixed` on `b4665cf` (alone, on the source tree of the 34-pair run with its files added), `d21-mixed-all` on `a19dc71` (alone, with a rerun of `d21-mixed`); the thirty-six have not been run together.
13. Make the Lean development public, with an archived snapshot; Section 10 gives the repository URL
   (currently private) and should also give the commit. Freeze the line counts of Section 10.5.

Policy (arXiv): generative AI tools are not listed as authors, and significant use must be
reported (arXiv moderation policy). New submitters to mathematics need an endorsement unless they
are authors of an earlier arXiv mathematics paper.

Decisions for the authors: author list and addresses; acknowledgements; review of Section 10.6
"How this work was produced" (a factual draft is in place).
