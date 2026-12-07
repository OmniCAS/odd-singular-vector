# The open problems of 2026-12-07 (computed)

The project was closed on 2026-12-06 and reopened on 2026-12-07 for the problems left open then. These
scripts are the computations of that phase (tasks A–F). Everything is exact (rational numbers, and
polynomials over Q with the weight `λ` as a vector of indeterminates); each verdict holds for **every**
weight, but only for the cases a script prints. These are computations, not proofs. What they show, and
which parts have a proof on paper or in Lean, is written on the site (chapter 10, “各个 Borel 子代数”, and
chapter 12, “计算核对”).

本目录是**算出来的**结果（精确运算，λ 取符号），不是证明；结论与它们的状态见站点第 10 章与第 12 章。

## Engine

All scripts import `osvlib.py`, which uses the engine of this repository: `lean/scripts/superpbw.py` (PBW
bases and Verma modules of a Lie superalgebra given by brackets) and
`computations/borels/exceptional/exc_algebras.py` (`D(2,1;α)`, `G(3)`, `F(4)`); `taskD.py` also uses
`computations/borels/all_borels_check.py`. The paths are set in `osvlib.py`, so the scripts run from any
directory. Requirements: Python 3 with sympy (the runs used sympy 1.9); `compare_1206.py` and the fallback
for non-linear factors call Singular (`Singular` on the `PATH`; scratch files go to `$OSV_SING_DIR` or
`./sing`).

`osvlib.stratify_on_hyperplane` is the main tool: Gaussian elimination on the hyperplane `H_β` over
`Q[λ]`, using a pivot only where it cannot vanish; when none is left, a linear factor of an entry splits
the computation into cases. The cases partition `H_β` and the rank is constant on each, so the result is
`dim Sing_β(λ)` for every `λ ∈ H_β` (off `H_β` the space is zero).

## Scripts

| File | What it computes |
| --- | --- |
| `osvlib.py` | Shared library: algebras from matrices (`osp`, `gl`) or tables (`D(2,1;α)`, `G(3)`, `F(4)`); all Borel subalgebras with a fixed even part (closure under odd reflections); the stratification; at rational points: `Sing_β(λ)`, the branches `U(n⁻)f_α v` and `f_α M` and their intersections. |
| `strat_all.py` | For every Borel subalgebra with the fixed even part and every odd positive root of `osp(M|2n)`, `D(2,1;α)`, `G(3)` or `F(4)`: HOLDS (dimension 1 on all of `H_β`) or FAILS, with the components of `{dim ≥ 2}` and `{dim ≥ 3}`. |
| `taskA.py` | Task A: for every component of a failure set of `osp`, at three random rational points (`random.Random(n)`): the dimension, the class of the Borel subalgebra, and the branches of every Borel subalgebra of the class. Reads the output of `strat_all.py`. |
| `taskB.py` | Task B: every two-branch set `Z⁺`, `Z⁻` (two non-orthogonal isotropic odd simple roots `α, α′`, a third root `β`) of `osp`: the dimension there and the branch data. |
| `compare_AB.py` | Tasks A and B against each other, and the check of the `osp(2m|2n)` family (letters ending with `δ ε`, `β = ε_i + δ`). |
| `n4_check.py` | The hypotheses of the two-branch criterion (coefficient 1, `β − α` a positive root with support of type A) against the data of task B. |
| `compare_1206.py` | The failure sets against the Gröbner bases of 2026-12-06 (`computations/borels/results/mixed_osp_*.log`), with Singular. |
| `taskC.py` | Task C: `G(3)` and `F(4)`, every Borel subalgebra with the fixed even part, every odd positive root; for the failing pairs, the branch data. |
| `taskD.py` | Task D: `gl(4|4)`, distinguished Borel subalgebra, `Sing_{β+kσ}(λ)` for `k = 1, 2, 3` and every odd positive root (`σ` the supertrace). |
| `taskE.py` | Task E: Kac modules of `osp(2|2n)` and `gl(m|n)`: the singular vectors of weight `λ − β` in `K(λ)`, against the claim “1 if `(λ+ρ,β) = 0` and `λ − β` is dominant, 0 otherwise”. |
| `taskF.py` | Task F (outside the subject, odd roots): even positive roots `γ` on `2(Λ,γ) = (γ,γ)` for `G(3)`, `D(2,1;α)` and the `F(4)` Borel subalgebra with three odd simple roots. |
| `report_tables.py` | Markdown tables from the JSON outputs (no computation). |
| `launch*.sh` | The background runs on the build server (`OUT` = output directory). |

## Commands

From the repository root, with `OUT` an output directory:

```bash
python3 computations/open/strat_all.py osp 6 2 --json $OUT/strat_osp_6_2.json
```

The full runs:

| Task | Commands | Result (computed) |
| --- | --- | --- |
| A | `strat_all.py osp M n --json $OUT/strat_osp_M_n.json` for `M n` = 3 1, 4 1, 5 1, 6 1, 7 1, 2 2, 3 2, 4 2, 5 2, 2 3, 3 3, 2 4 (6 2 in three parts, `--part i/3`); `taskA.py $OUT M n`; `compare_AB.py $OUT`; `compare_1206.py $OUT computations/borels/results`; `strat_all.py D21 α` | 13 algebras up to `osp(6|4)`, 583 pairs (Borel, root) with the sign variants of type D: 542 hold, 41 fail, none undecided; the 34 failure sets of 2026-12-06 agree (34 of 34); 116 components, all affine, `{Λ ⊥ 3 or 4 letters}` or the same for `κ`; dimensions 2, 3, and 5 at two points |
| B | `taskB.py $OUT M n [--part i/4]`; `n4_check.py $OUT` | 280 two-branch configurations; 35 of them have dimension 2 on `Z⁺` and on `Z⁻` (70 sets); the 22 instances of the `osp(2m|2n)` family have dimension 2 |
| C | `taskC.py G3 --json …`, `taskC.py F4 --json …` (`--list` for the Borel subalgebras) | `G(3)`: 4 Borel subalgebras, 28 pairs, 1 fails; `F(4)`: 6 Borel subalgebras, 48 pairs, 6 fail (20 lines, dimension 2); all failures in Borel subalgebras with more than one odd simple root |
| D | `taskD.py count 4`; `taskD.py sym 4 --only p:q:k,… --budget 20000` (`launchD.sh`) | `gl(4|4)`: `Sing_{β+kσ}(λ) = 0` for every `λ`, every odd positive `β`, `k = 1, 2, 3` (48 systems) |
| E | `taskE.py osp N BOX`, `taskE.py gl M N BOX` (`launchE.sh`) | `osp(2|2)`, `osp(2|4)`, `osp(2|6)`, `gl(1|1)`, `gl(2|1)`, `gl(1|2)`, `gl(2|2)`, `gl(3|1)`: 4917 pairs `(β, λ)`, no disagreement |
| F | `taskF.py f1`; `taskF.py list G3`; `taskF.py strat G3 --part i/4`; `strat D21 2`, `strat D21 5/7`; `strat F4 --borels 3 --part i/3` (`launchF.sh`) | `G(3)`: 28 pairs of even roots, 17 hold, 7 fail at isolated points, 4 are zero on the whole hyperplane (`γ = 2δ`); `D(2,1;α)`: 24 hold; `F(4)` with three odd simple roots: 7 hold, 3 fail |

The runs were made on the build server (Python 3, sympy 1.9) from copies of these scripts; the repository
copies differ only in the import paths and comments, and were checked there with
`taskE.py gl 1 1 1` and `strat_all.py D21 2` (the same results). The `osp(6|4)` runs take hours, the
others minutes or less. The logs are not in the repository.
