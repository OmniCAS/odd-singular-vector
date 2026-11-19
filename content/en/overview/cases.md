These are the singular vectors of 28 pairs (algebra, root), written out term by term, from the [experiment “The singular vectors written out”](#/exp/singular-vectors): 26 with \(\beta=\delta_s+\epsilon_t\), where the paper says the formula does not generalize easily ([[conjecture-8]], [[example-10]]; the [[chain-formula]], which is not in the paper, is written differently, not in PBW monomials), and 2 with \(\beta=\delta_s-\epsilon_t\) for comparison, where formula (7) already gives the answer ([[proposition-9|Proposition 9]]). All of it is **computed** (exact computation), not proved.

## Notation

- The algebra is \(\mathfrak{osp}(M|2N)\) with the generators of `Defs/OSP.lean` and the lexicographic positive system (the distinguished Borel). There are \(N\) roots \(\delta_i\) and \(\lfloor M/2\rfloor\) roots \(\epsilon_k\).
- A weight is written \(\lambda=(a_N,\dots,a_1\mid b_1,\dots,b_{\lfloor M/2\rfloor})\), with \(a_i\) for \(\delta_i\) and \(b_k\) for \(\epsilon_k\); the form has \((\delta_i,\delta_i)=-1\) and \((\epsilon_k,\epsilon_k)=1\). \(\rho\) is written the same way.
- \(f_\gamma\) is the root vector of weight \(-\gamma\), that is the corresponding generator. Monomials are written in PBW order: the even root vectors first (by height); each monomial has exactly one odd factor, written last.
- The hyperplane \((\lambda+\rho,\beta)=0\) is solved for \(a_s\); the coefficients are polynomials in the other coordinates (the “free variables”).
- Normalization: the monomial in the simple root vectors (the only monomial of top degree) has coefficient 1.
- “Symbol blocks”: the number of columns, the number of rows and the rank of the diagonal block \(\sigma_d\) of degree \(d\) ([method](#/experiments)).

## The three statements

Each case page lists three statements, all computed over polynomial rings:

- **Symbol criterion**: for every \(\lambda\), the singular vectors of weight \(\lambda-\beta\) form a space of dimension at most one.
- **Exactly one on the hyperplane**: exactly one dimension for every \(\lambda\) with \((\lambda+\rho,\beta)=0\).
- **For every \(\lambda\)**: one dimension if and only if \(\lambda\) is on the hyperplane, zero otherwise.

## Reading the coefficients

Coefficients are written factored, and the terms whose coefficient is a product of linear factors are marked. In the two comparison cases \(\delta-\epsilon\) all of them are; for \(\delta+\epsilon\) the proportion drops as \(M\) grows, for example 11/15 for \(\mathfrak{osp}(6|2)\) and 30/55 for \(\mathfrak{osp}(8|2)\). The coefficient of the term of the root vector \(f_\beta\) itself (the last term) is a product of linear factors in all 28 cases; this is the term of [conjecture C1](#/exp/fbeta-coefficient), which has a derivation on paper from the [[chain-formula]] (not written in Lean). For cases with more than 60 terms only a summary is given.
