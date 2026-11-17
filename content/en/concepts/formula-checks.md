## Content

Check formula (7) and Theorem 1 by exact computation (rational numbers or polynomials), independently of the paper's derivation, and "guess" the formula from small cases. All of this is **computed**; it is not a proof.

## Evidence and scope

- **Verification** (`check_gl.py 7`): for all 126 tuples \((m,n,s,t)\) with \(m+n\le7\), at random rational atypical weights, \(S_{-\beta}v\ne0\), it is annihilated by all positive root vectors, and it has weight \(\lambda-\beta\). The dimension of the weight space equals \(|\mathcal A|=2^{s+t-2}\). The solution space of "annihilation by the simple root vectors" is one-dimensional, spanned by \(S_{-\beta}v\). At random non-atypical weights the solution space is zero.
- **Degenerate weights**: for \(m+n\le5\), for all atypical weights whose coordinates from \(\bar s\) to \(t\) range over the integers in \([-2,2]\) (this includes weights with some \(c_k=0\)), the solution space is one-dimensional.
- **Guessing the formula** (`guess_gl.py s t`): on the atypical hyperplane, take the remaining coordinates as indeterminates, solve the equations over the field of rational functions, and normalize so that the coefficient of the longest chain is 1. For \((s,t)\) up to \((4,3)\) and \((3,4)\) (32 unknowns, 64 equations): (i) after normalization all coefficients are polynomials and factor into linear factors; (ii) the coefficients are multiplicative over the "missing positions"; (iii) the coefficient with only one missing position \(k\) equals \(c_k\) of (3)(4) in each case.

## Example

\(\mathfrak{gl}(3|2)\), \(\beta=\delta_3-\epsilon_2\), on the hyperplane \(b_2=-a_3-1\). The solved coefficients, listed by the positions missing from \(J\):

| Positions missing from \(J\) | Coefficient |
| --- | --- |
| none | \(1\) |
| \(\bar2\) | \(a_3-a_2\) |
| \(\bar1\) | \(a_3-a_1+1\) |
| \(1\) | \(-a_3-b_1-2\), that is, \(b_2-b_1-1\) |
| \(\bar1,1\) | \((a_3-a_1+1)(-a_3-b_1-2)\) |
| \(\bar2,\bar1,1\) | \((a_3-a_2)(a_3-a_1+1)(-a_3-b_1-2)\) |

The shape of the formula can be read directly from this table, and this is probably how it was found.

## Role in the paper

It confirms the main conclusion of the paper: no error was found in formulas (3)–(7).

## Sources

- LeanProver computation: `check_gl.py`, `guess_gl.py` (LeanProver's research directory, not in this repository).
