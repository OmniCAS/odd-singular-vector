The results on this page are all **computed**: exact computations by a program (rational numbers, or polynomials over the rationals), not Lean proofs. They serve three purposes: to check the formulas and details of the paper (most of the grounds in the [errata](#/errata) come from here), to test the statements before the Lean statements are written, and to explore the \(\mathfrak{osp}\) types that the paper does not settle. Except for `lean/scripts/check_statements.py` in the repository, the scripts are in LeanProver's research directory (not in this repository). The table at the end of the page lists the scale and result of each computation.

## The engine

The engine is a pure Python program (`superpbw.py`, about 570 lines; a copy is in `lean/scripts/` of the repository). A Lie superalgebra is given by a set of homogeneous matrices: \(\mathfrak{gl}(m|n)\) by matrix units; \(\mathfrak{osp}(M|2n)\) by the operators \(T_{u,v}(w)=u\,B(v,w)-(-1)^{|u||v|}v\,B(u,w)\) that preserve an even supersymmetric form \(B\). The bracket is the supercommutator of matrices, decomposed in the basis, with **no hand-entered structure constants**.

- Multiplication in \(U(\mathfrak n^-)\) uses normal ordering: \(x_ax_b=(-1)^{|a||b|}x_bx_a+[x_a,x_b]\), and \(x^2=\tfrac12[x,x]\) for an odd element.
- Verma module: \(\mathfrak h\) acts by weights; elements of \(\mathfrak n^+\) act recursively by \(x\,fR\,v=\pm f\,(xR\,v)+[x,f]R\,v\).
- Self-checks: the super Jacobi identity; and \(x.(y.w)-(-1)^{|x||y|}y.(x.w)=[x,y].w\) on random words (300 samples for each of 9 algebras, no violation).

## Checking the formula

For all 126 tuples \((m,n,s,t)\) with \(m+n\le7\), at random rational atypical weights: \(S_{-\beta}v\ne0\); it is annihilated by all positive root vectors; its weight is \(\lambda-\beta\); the dimension of the weight space equals \(|\mathcal A|=2^{s+t-2}\); the solution space of the system "annihilated by the simple root vectors" is one-dimensional, spanned by \(S_{-\beta}v\); and at random non-atypical weights the solution space is zero. For \(m+n\le5\), the solution space is one-dimensional at **all** atypical weights whose coordinates from \(\bar s\) to \(t\) run over the integers in \([-2,2]\) (the degenerate weights are all included). See [[formula-checks]].

## Guessing the formula from small cases

Nothing from the paper is used. On the atypical hyperplane, with the remaining coordinates as indeterminates, solve the system over the field of rational functions, normalize the solution so that the coefficient of the longest chain is 1, and factor. All the coefficients turn out to be polynomials. For example, for \(\mathfrak{gl}(3|2)\), \(\beta=\delta_3-\epsilon_2\): the coefficients with only one of the positions \(\bar2\), \(\bar1\), \(1\) missing are \(a_3-a_2\), \(a_3-a_1+1\), \(-a_3-b_1-2\), and the coefficient with several positions missing is the product of the corresponding factors. The shape of the formula can be read off such tables:

1. After normalization the coefficients are polynomials and factor completely into linear factors;
2. The coefficients are multiplicative in the missing positions;
3. The coefficient with only position \(k\) missing is \(a_s-a_k\) or \(b_t-b_k\) plus a constant, and the constant changes in arithmetic progression with the position; that is the contribution of \(\rho\).

These three points were verified for \((s,t)\) up to \((4,3)\) and \((3,4)\) (32 unknowns, 64 equations), and the coefficients with one position missing agree with (3), (4) one by one. In shape this is the same as the classical Mickelsson–Zhelobenko lowering operator formula for \(\mathfrak{gl}_N\) (a product over the "positions not chosen"); this is only a hint and was not checked term by term.

## Numerically testing the Lean statements

The script `lean/scripts/check_statements.py` in the repository copies the definitions of `OddSingularVector/Defs/GL.lean` one by one (positions, parity, \(c_r\), \(E_J\), \(S\), atypical, shift of weights), and tests the statements of the Challenge files in Verma modules of small cases. The right-hand sides of the relations are compared with the supercommutators of matrix units in 9926 cases; the statements hold in all 140 cases with \(m+n\le6\); the three formulas of Example 2 agree with \(S\) in 88 cases; and 720 deliberately wrong variants (\(c\) off by 1, product order reversed, sign of atypical flipped, shift of weights reversed, non-atypical weights) are all rejected. The script `lean/scripts/check_osp.py` in the same directory does the same for \(\mathfrak{osp}\): it transcribes the definitions of `Defs/OSP.lean`, checks the span of the matrices, closure under brackets, the invariant bilinear form and agreement with the root vectors printed in the paper, and tests the statements of Proposition 9 and Conjecture 8 ([scale and results](#/computations?at=osp-definitions)). These scripts test that "the statement says what the paper means"; they are not proofs. Which statements are proved and certified by comparator is shown in the [formalization](#/lean).

## Kac modules and details of the paper

Details of the paper were checked one by one, and the results are the grounds of the [errata](#/errata): \(\rho\) and (2); the 72 vectors of (11) are singular; (14) holds for \(m,n\le3\); Theorem 5 holds in small boxes of weights, and in the cases computed \(\lambda-\beta\in P^+\) is necessary and sufficient ([[kac-dominance]]); "unique" in Corollary 3 is false as written; the sign in the table of root vectors of §2.4; Proposition 9; the coefficients of Example 10 and its two misprinted monomials.

## osp types: existence and uniqueness

Conjecture 8 says that the space of singular vectors of weight \(\lambda-\beta\) in \(M(\lambda)\) is exactly one-dimensional. Existence comes from Musson's Šapovalov elements. For uniqueness, after LLW no results were found apart from \(\mathfrak{gl}\), \(\delta-\epsilon\) in \(\mathfrak{osp}\), and \(D(2|1;\zeta)\) ([[conjecture-8]]). Of these, \(\mathfrak{gl}\) and \(\delta-\epsilon\) in \(\mathfrak{osp}\) have Lean proofs in this repository, certified by comparator (Theorem 1, Proposition 9); for type \(\delta+\epsilon\) the computations below are the only evidence.

The matrix \(D(\lambda)\) of the system "annihilated by the simple root vectors" in the PBW basis is affine linear in \(\lambda\). Eliminate over the coordinate ring \(\mathbb Q[\lambda]\) of the hyperplane, using only **nonzero constants** as pivots. If the elimination ends with a single column and no remaining equations, then at **every** \(\lambda\) on the hyperplane the solution space is exactly one-dimensional, and the solution can be taken polynomial in \(\lambda\). For 13 algebras (\(\mathfrak{osp}(2|2)\) to \(\mathfrak{osp}(8|2)\), \(\mathfrak{osp}(2|4)\) to \(\mathfrak{osp}(6|4)\), \(\mathfrak{osp}(4|6)\)), all isotropic odd positive roots, 80 (algebra, root) pairs in total, 40 of them of type \(\delta+\epsilon\), the elimination ended with a single column ([[osp-elimination]]). In these cases it is an exact symbolic computation, not a sample; but the program has not been verified, so it is still listed as "computed".

## The symbol criterion and Proposition U

Filter by PBW degree. The top-degree part of a singular vector is annihilated by the super derivations \(D_e\), which do not depend on \(\lambda\). If the common kernel of these derivations in weight \(-\beta\) is only the monomial of the simple root vector, then for **every** \(\lambda\) the space of singular vectors has dimension at most one. All 99 (algebra, root) pairs satisfy this criterion (\(\mathfrak{gl}(2|2)\), \(\mathfrak{gl}(3|3)\), \(\mathfrak{gl}(4|4)\), \(\mathfrak{osp}(3|2)\) to \(\mathfrak{osp}(9|2)\), \(\mathfrak{osp}(3|4)\) to \(\mathfrak{osp}(6|4)\)), and the derivations of the even simple roots alone suffice (rechecked on 75 of them). Uniqueness thus reduces to a proposition that involves only the even part, "Proposition U" proposed by LeanProver, which is not yet proved ([[symbol-criterion]]).

## Not computed yet

- \(\mathfrak{osp}(10|2)\), \(\mathfrak{osp}(8|4)\), \(\mathfrak{osp}(6|6)\) and so on: the weight spaces have hundreds to thousands of dimensions and pure Python is too slow; the symbol criterion was stopped by hand after \(\mathfrak{osp}(9|2)\). This is the first place where SageMath would help.
- When elimination with constant pivots leaves more than one column, deciding whether the ideal of remaining minors has a zero on the hyperplane needs Gröbner bases and primary decomposition.
- A general formula for the coefficients of type \(\delta+\epsilon\): the coefficients are no longer products of linear factors, and a lot of multivariate factoring is needed.
- The exceptional types \(D(2,1;\alpha)\), \(G(3)\), \(F(4)\): structure constants are needed first.
