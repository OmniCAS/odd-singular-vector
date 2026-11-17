## Content

Take the Kac module to be \(K(\lambda)=M(\lambda)/I_\lambda\) (Eq. (10)). For dominant integral atypical weights, compute exactly the singular vectors of weight \(\lambda-\beta\) in \(K(\lambda)\).

## Evidence and scope

For all odd positive roots of \(\mathfrak{gl}(2|1)\), \(\mathfrak{gl}(1|2)\), \(\mathfrak{gl}(2|2)\), \(\mathfrak{gl}(3|1)\), \(\mathfrak{gl}(1|3)\), \(\mathfrak{gl}(3|2)\), \(\mathfrak{gl}(2|3)\), and for all dominant integral atypical weights whose coordinates lie in a small box:

- when \(\lambda-\beta\) is dominant, the space of singular vectors is exactly one-dimensional and \(S_{-\beta}v\notin I_\lambda\), in agreement with Theorem 5;
- when \(\lambda-\beta\) is not dominant, \(S_{-\beta}v\in I_\lambda\), and \(K(\lambda)\) has **no** singular vector of this weight.

So in these cases \(\lambda-\beta\in P^+\) is necessary and sufficient. The paper's Remark 7 shows only with one example in \(\mathfrak{gl}(2|1)\) that it cannot be dropped.

## Common pitfalls

This is a computed observation; it is not proved in general. It also depends on taking \(K(\lambda)\) to be \(M(\lambda)/I_\lambda\), that is, the paper's (10).

## Role in the paper

It supplements Theorem 5 and Remark 7.

## Sources

- LeanProver computation: `check_paper_details.py` (LeanProver's research directory, not in this repository).
