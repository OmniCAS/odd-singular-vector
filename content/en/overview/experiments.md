This page collects six experiments that LeanProver did with SageMath: Conjecture 8 for \(\delta_s+\epsilon_t\) pushed to 50 algebras, formula (7) and Example 10 recomputed, the singular vectors of 28 cases written out, the observation that the singular vector splits into a \(\mathfrak{gl}\) part and an \(\mathfrak{osp}(M|2)\) part, and a conjecture C1 on the coefficient of the term \(f_\beta\). All of it is **computed**: exact arithmetic with rational numbers and polynomials over \(\mathbb Q\), not a Lean proof and not checked by comparator; C1 is a **conjecture**. The other two states (proved and certified, stated only) are on the [formalization overview](#/lean); the site's earlier computed checks are on the page [Computations](#/computations).

## Where the data come from

The data are made by the 2026 rewrite of the repository `OmniCAS/SingularVector.sage`; which branch and which commit is written at the top of “All experiments” below. The repository was a set of SageMath tools from 2022; the rewritten engine builds the algebras in the conventions of the Lean formalization: the generators of \(\mathfrak{osp}(M|2N)\) are those of `Defs/OSP.lean` and those of \(\mathfrak{gl}(m|n)\) those of `Defs/GL.lean`, so the data can be compared with the Lean statements directly. Each experiment writes a file `data/experiments/<id>.json` (question, method, scale, result, command, results case by case), and the singular vectors of single cases are in `data/cases/<id>.json`. The site copies them unchanged into `content/sage/` with `scripts/sync-sage.mjs` and only adds texts in Chinese and English and the links.

## Reproducing

At the root of that repository:

```bash
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -r requirements.txt
.venv/bin/python tests/test_small.py
.venv/bin/python experiments/conjecture8.py --all
```

`requirements.txt` pins `passagemath-singular` and `passagemath-repl` of passagemath 10.8.14 (the modular binary distribution of SageMath 10.8, with Singular, FLINT and PARI). The command of each experiment is on its page; `python` in it means the Python of this environment.

Do **not** install `passagemath-symbolics` in the environment that runs the experiments: on macOS arm64 it was observed that with it installed, computations in polynomial rings in 9 variables (for example the full statement for \(\mathfrak{osp}(6|12)\), \(\mathfrak{osp}(8|10)\), \(\mathfrak{osp}(10|8)\)) crash inside libsingular, and the same computations run normally once it is removed. The comparison with the 2022 tools (at the end of this page) needs it, in an environment of its own.

## Method

Fix \(\mathfrak g\) and \(\beta\). Take the PBW basis of \(M(\lambda)=U(\mathfrak n^-)v_\lambda^+\): the even negative root vectors first, ordered by height, then one odd negative root vector. “Annihilated by the simple root vectors” is, in weight \(\lambda-\beta\), a linear system \(D(\lambda)z=0\) with \(D(\lambda)\) affine in \(\lambda\). By PBW degree, \(D\) is block upper triangular and the diagonal blocks \(\sigma_d\) do not depend on \(\lambda\); they are the superderivations \(D_e\) of the [[symbol-criterion|symbol criterion]].

1. **At most one dimension, for every \(\lambda\)**: the \(\sigma_d\) below the top degree are injective and the top degree has a single monomial (the product of simple root vectors). This is a computation of ranks over \(\mathbb Q\), independent of \(\lambda\).
2. **Existence, for every \(\lambda\) on the hyperplane**: over the polynomial ring of the coordinates of the hyperplane, solve \(\sigma_dz_d=-\sum_{d'>d}D_{d,d'}(\lambda)z_{d'}\) degree by degree from the top, inverting only the constant blocks \(\sigma_d\), with coefficient 1 on the top monomial; at each step all equations of that degree are checked to vanish identically. No equation is left over, so the solution is a polynomial vector that is non-zero everywhere. Together, 1 and 2 give exactly one dimension at every \(\lambda\) on the hyperplane; ranks do not change under field extensions, so this holds over every field of characteristic zero.
3. **The full statement for every \(\lambda\)**: redo 1 and 2 with the even simple roots only, this time over all of \(\mathbb Q[\lambda]\); this gives for every \(\lambda\) the unique vector \(v_0(\lambda)\) annihilated by the even simple roots. Apply the odd simple root vectors \(e\) and check that \(e\cdot v_0(\lambda)=(\lambda+\rho,\beta)\,u(\lambda)\), where \(u\) has a coordinate that is a non-zero constant, so that \(u(\lambda)\) never vanishes. Hence there is no singular vector when \(\lambda\) is off the hyperplane, and exactly one dimension when it is on it.
4. **Checks at points**: at random rational points the numerical matrices are built directly (without the symbolic \(\lambda\)), and the solution is checked to be annihilated by the simple root vectors, to be non-zero and to have nullity 1; at points off the hyperplane (chosen with \((\lambda+\rho,\beta)\ne0\) explicitly) the nullity is 0.

## Reading the results

Each experiment has one of these outcomes:

- **Computed** (`confirmed` in the data): obtained by exact computation within the range given under “Scale”. Nothing follows for cases outside it; the program is not verified, so this is not a proof.
- **Conjecture** (`evidence`): a formula guessed from the data that the computation confirms in the cases listed. So far only [C1](#/exp/fbeta-coefficient); it later got a derivation on paper from the [[chain-formula]], not written in Lean.

The statements “for every \(\lambda\)” and “for every \(\lambda\) on the hyperplane” come from computations over polynomial rings and hold for infinitely many weights; those marked “random points” hold only at the points taken. Each experiment page says which.
