# Borel subalgebras beyond Theorem A (computed)

Exact computations for Section 9 of the paper (`paper/main.tex`, subsections 9.3–9.7): every Borel
subalgebra of `gl(m|n)`, `sl(n|n)`, Borel subalgebras with several odd simple roots of `D(2,1;α)` and
`osp(ℓ|2n)`. The weight `λ` is a vector of indeterminates throughout, the arithmetic is exact (sympy,
rational numbers), and the linear systems are reduced by elimination with non-zero constant pivots,
followed, where needed, by minors and Gröbner bases. So each verdict holds for **every** weight, but only
for the cases a script prints. These are computations, not proofs; the proofs are in the paper.

本目录是**算出来的**结果（精确运算，λ 取符号），不是证明；证明在论文第 9 节。

## Scripts

| File | What it checks | Paper |
| --- | --- | --- |
| `all_borels_check.py [max N]` | `gl(V)` with a basis `z_1, …, z_N` of arbitrary parities (every Borel subalgebra of `gl(m|n)` containing the diagonal matrices), the highest root `β = wt(E_{1,N})`, for every word of parities with different first and last letters (first letter even): the equations `e_a w = 0` on the weight space `λ − β` leave one unknown, and the remaining equations are multiples of `L = 2(λ+ρ,β) − (β,β)`, one with a constant quotient. Hence the dichotomy for every `λ`. | Theorem 9.6 (computed check) |
| `all_borels_formula.py [max N]` | For all `2^N` words of parities: the vector `w_{1N}` of the paper satisfies `e_a w_{1N} = 0` for `a ≤ N−2` and `e_{N−1} w_{1N} = σ_{N−1} L_{1N} w_{1,N−1}`, identically in `λ`. | Theorem 9.6(a), (b) |
| `sl_nn_locus.py [n]` | `gl(n|n)`, distinguished Borel subalgebra: `Sing_{β+kσ}(λ) = 0` for every odd positive root `β`, `1 ≤ k ≤ n−1` and every `λ` (`σ` the supertrace). | Proposition 9.10 and the computation after it |
| `mixed_borels_check.py d21 α …` | `D(2,1;α)` with the Borel subalgebra whose three simple roots are odd (brackets transcribed from the Lean definitions by `exceptional/d21_defs_check.py`): for each odd positive root, whether the dichotomy holds for every `λ`; if not, the Gröbner basis of the set of `λ` where `dim Sing_β(λ) ≥ 2`, and the dimension at rational points of it. | Proposition 9.15 and the computation after it |
| `mixed_borels_check.py osp ℓ n …` | `osp(ℓ|2n)` with every Borel subalgebra whose letters are all positive (one for each order of the `δ`'s and `ε`'s compatible with the fixed even part), every odd positive root: HOLDS, FAILS (with the Gröbner basis of the failure set) or UNDECIDED (too many minors). | Table 4 and the computation before it |

`exceptional/d21_defs_check.py` and `exceptional/exc_algebras.py` build `D(2,1;α)` from a transcription of
`lean/OddSingularVector/Defs/D21.lean`; all scripts use `lean/scripts/superpbw.py` (PBW bases and Verma
modules of a Lie superalgebra given by structure constants).

(The numbers 9.6, 9.10, 9.15 and Table 4 are those of the paper at the time of writing; the labels in
`main.tex` are `thm:gl-all`, `prop:slnn`, `prop:failure`, `tab:failures`.)

## Results

| Log | Command | Summary |
| --- | --- | --- |
| `results/all_borels_7.log` | `all_borels_check.py 7` | 63 words, `N ≤ 7`; all pass |
| `results/all_borels_formula_7.log` | `all_borels_formula.py 7` | 252 words, `N ≤ 7`; all pass |
| `results/sl_nn_2.log` | `sl_nn_locus.py 2` | `gl(2|2)`: no vector, for every `λ` |
| `results/sl_nn_3.log` | `sl_nn_locus.py 3` | `gl(3|3)`: no vector, for every `λ` (weight spaces of dimension up to 185) |
| `results/mixed_d21.log` | `mixed_borels_check.py d21 2 3 1/2 5/7 1 -3/2 -4` | for `β = ε_1+ε_2+ε_3`: `dim Sing_β(λ) ≥ 2` exactly at `λ = 0` and `λ = β` (dimension 2); the three simple roots hold |
| `results/mixed_osp_small.log` | `mixed_borels_check.py osp 3 1 4 1 5 1 6 1 2 2 3 2 4 2 2 3` | 159 pairs: 149 hold, 10 fail |
| `results/mixed_osp_7_1.log` | `mixed_borels_check.py osp 7 1` | `osp(7|2)`: 28 hold |
| `results/mixed_osp_5_2.log` | `mixed_borels_check.py osp 5 2` | `osp(5|4)`: 55 hold, 5 fail |
| `results/mixed_osp_6_2.log` | `mixed_borels_check.py osp 6 2` | `osp(6|4)`: 101 hold, 16 fail, 3 undecided |
| `results/mixed_osp_3_3.log` | `mixed_borels_check.py osp 3 3` | `osp(3|6)`: 32 hold, 3 fail, 1 undecided |
| `results/mixed_osp_2_4.log` | `mixed_borels_check.py osp 2 4` | `osp(2|8)`: 40 hold |

In all, 443 pairs `(b, β)` for `osp`: 405 hold, 34 fail, 4 undecided; every failing root is of the form
`δ_s + ε_t`. (These are the runs of 2026-12-06. On 2026-12-07 the computation was redone on the hyperplane
`H_β` for every Borel subalgebra, sign variants included: 583 pairs, 41 fail, none undecided; the four
undecided pairs above are decided there (one holds, three fail). See `computations/open/`.)

## How it was run

The logs were produced on the build server (Python 3 with sympy 1.9), not on a laptop, from copies of these
scripts; `sl_nn_2.log` was produced from this directory as it is in the repository, together with small
runs of the other scripts (`all_borels_check.py 4`, `all_borels_formula.py 4`,
`mixed_borels_check.py osp 3 1`, `mixed_borels_check.py d21 2`), which agree with the logs. From the
repository root:

```bash
python3 computations/borels/all_borels_check.py 7
```

The runs of `osp(6|4)` and `osp(3|6)` take hours; the others take minutes or less.
