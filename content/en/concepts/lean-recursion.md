## Content

To prove the first half of Theorem 1, the Lean proof does not regroup the sum over subsets \(J\) into sets of four as the paper does. It writes \(S_{-\beta}\) as the endpoint of a recursion. Let \(v\) be a vector of weight \(\lambda\) annihilated by \(\mathfrak n^+\), let positions \(p<q\) correspond to \(\bar s\) and \(t\), and let \(c_r\) be the scalars of (3)(4). Then

\[
h_p^x=E_{x,p}v,\qquad h_{r+1}^x=c_{r+1}h_r^x+E_{x,r+1}h_r^{r+1}\qquad(x>r+1).
\]

It follows that \(S_{-\beta}v=h_{q-1}^q\) (`S_eq_HH`; it comes from `sum_powerset_chainProd`: for any finite set and any coefficients, the sum over subsets equals the recursion along the descending list). Then three invariants (`Stage`) are proved by induction on \(r\):

1. `low`: \(E_{j,j+1}h_r^x=0\) (\(j<r\));
2. `mid`: \(E_{r,r+1}h_r^{r+1}=\kappa_rh_{r-1}^r\), and for \(x>r+1\), \(E_{r,r+1}h_r^x=\mp E_{x,r+1}h_{r-1}^r\);
3. `high`: \(E_{j,j+1}h_r^x=[x=j+1]\,h_r^j\) (\(j>r\)).

Here \(\kappa_r=c_r+\lambda_r+1\mp\lambda_{r+1}\) (with the plus sign when \(E_{r,r+1}\) is odd). Finally, annihilation by the simple root vectors gives annihilation by all of \(\mathfrak n^+\).

## Intuition

Each step uses one or two commutation relations, and the scalars enter in only two places: `kappa_step` (\(\kappa_r=\pm c_{r+1}\), used in `low`) and `kappa_last` (\(\kappa_{q-1}=0\)). At even simple roots they are linear identities among the \(c\). When an odd simple root is involved, they are exactly the atypicality condition. One small observation: by formula (3), \(c_p=-1\), so the formula for \(\kappa\) also holds at \(r=p\), and the start of the induction needs no separate treatment.

## Evidence and scope

- This is a proof that is **proved and certified by comparator**, with targets `primitive_S_smul_hwv` and `hasWeight_S_smul_hwv` (configuration `comparator/singular.json`).
- The proof holds for a vector of weight \(\lambda\) annihilated by \(\mathfrak n^+\) in any \(U(\mathfrak{gl}(m|n))\)-module over any field (`isPrimitive_S_smul`, `hasWeight_S_smul`), not only for the highest weight vector of a Verma module.
- Before writing the proof, the recursion and the three invariants were checked by computation for \(m+n\le6\), on 1764 equalities ([computation](#/computations?at=recursion)).

## Role in the paper

It replaces the paper's proof of singularity, with the same conclusion. Non-vanishing and uniqueness are outside its scope (see [[theorem-1]]).

## Sources

- LLW 2019 Theorem 1 (the proof being replaced).
- Lean: `lean/OddSingularVector/Recursion.lean`, `lean/OddSingularVector/Singular.lean`.
