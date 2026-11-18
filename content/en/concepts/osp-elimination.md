## Content

Fix \(\mathfrak g=\mathfrak{osp}(M|2n)\) and an isotropic odd positive root \(\beta\). In the PBW basis, "annihilation by the simple root vectors" is a linear system \(D(\lambda)z=0\), and the matrix \(D(\lambda)\) is affine linear in \(\lambda\). Eliminate over the coordinate ring \(\mathbb Q[\lambda]\) of the atypical hyperplane, using only **non-zero constants** as pivots (when these do not suffice, take rational linear combinations of rows to produce a constant). If the elimination ends with a single column and no remaining equations, then for **every** weight on the hyperplane (over any field of characteristic zero) the solution space is exactly one-dimensional, and the solution can be taken polynomial in \(\lambda\).

## Evidence and scope

For the following 13 algebras, the elimination ends with a single column for all isotropic odd positive roots:

| Algebra | Number of isotropic odd positive roots | Largest weight space dimension (root) |
| --- | --- | --- |
| \(\mathfrak{osp}(2|2)\), \(\mathfrak{osp}(3|2)\), \(\mathfrak{osp}(4|2)\) | 2, 2, 4 | 1, 3, 4 |
| \(\mathfrak{osp}(5|2)\), \(\mathfrak{osp}(6|2)\), \(\mathfrak{osp}(7|2)\), \(\mathfrak{osp}(8|2)\) | 4, 6, 6, 8 | 11, 15, 40, 55 (\(\delta_1+\epsilon_1\)) |
| \(\mathfrak{osp}(2|4)\), \(\mathfrak{osp}(3|4)\), \(\mathfrak{osp}(4|4)\), \(\mathfrak{osp}(5|4)\), \(\mathfrak{osp}(6|4)\) | 4, 4, 8, 8, 12 | 2, 6, 8, 22, 30 (\(\delta_2+\epsilon_1\)) |
| \(\mathfrak{osp}(4|6)\) | 12 | 16 (\(\delta_3+\epsilon_1\)) |

This is 80 pairs (algebra, root), of which 40 are of type \(\delta+\epsilon\). Example 10 (\(\mathfrak{osp}(6|2)\), \(\delta_1+\epsilon_1\)) is one of them: the paper only says "direct computation shows uniqueness", while here uniqueness is obtained for all \(\lambda\) on the hyperplane. For \(\delta_1+\epsilon_1\) in \(\mathfrak{osp}(7|2)\) and \(\mathfrak{osp}(8|2)\), constant pivots alone leave 2 and 3 columns, and one needs linear combinations of rows to produce constant pivots; in the other cases constant pivots suffice.

## Common pitfalls

- For the cases in the table this is an exact symbolic computation, not sampling. But the program itself has not been verified, and it is not a Lean proof, so this site lists it as "computed".
- It covers only the algebras in the table. For general \(\mathfrak{osp}(M|2n)\) (standard Borel subalgebra), Conjecture 8 was later proved in Lean and certified ([[conjecture-8]]); these computations came before that and are now a cross-check.
- The later SageMath experiments change the method (blocks by PBW degree, inverting only the blocks that do not depend on \(\lambda\)), push \(\delta_s+\epsilon_t\) to 50 algebras and 401 cases, and give the full statement for every \(\lambda\) ([experiment](#/exp/conjecture-8), computed as well).

## Role in the paper

Before the Lean proof, it provided evidence for Conjecture 8 for type \(\mathfrak{osp}\), including roots of type \(\delta_s+\epsilon_t\), for which the paper says there is no closed formula.

## Sources

- LeanProver computation: `explore_conjecture.py` (LeanProver's research directory, not in this repository).
