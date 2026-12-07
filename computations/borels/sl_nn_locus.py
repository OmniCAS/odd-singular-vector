"""gl(n|n), distinguished Borel subalgebra: is Sing_{beta + k sigma}(lam) ever non-zero for k >= 1?
(For the remark on sl(n|n) and psl(n|n); exact, with lam a vector of indeterminates; it proves nothing
beyond the cases it prints.)

    python3 computations/borels/sl_nn_locus.py [n]            (default n = 2)

sigma = sum over s < n of wt(E_{s,n+s}) vanishes on the diagonal matrices of supertrace zero, so for
sl(n|n) the weight space of M(lam) of the h'-weight of lam - beta is the sum over k >= 0 of the weight
spaces lam - beta - k sigma of gl(n|n) (a word of weight -(beta + k sigma) has 1 + k n distinct odd
letters, so k <= n - 1), and

    Sing'_beta(lam') = sum over 0 <= k <= n - 1 of Sing_{beta + k sigma}(lam).

For each odd positive root beta and each 1 <= k <= n - 1 the equations e w = 0 (e simple root vectors) on
the weight space lam - beta - k sigma are reduced with non-zero constant pivots.  If no unknown is left,
Sing_{beta + k sigma}(lam) = 0 for EVERY lam.  Otherwise the remaining equations are printed.
"""
import sys
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / "lean" / "scripts"))  # superpbw.py of the repository
from superpbw import Verma  # noqa: E402
from all_borels_check import gl_word, eliminate  # noqa: E402


def main(n):
    N = 2 * n
    word = (0,) * n + (1,) * n
    g = gl_word(word)
    lam = sp.symbols("l0:%d" % N)
    V = Verma(g, list(lam), conv=lambda x: sp.Rational(x.numerator, x.denominator))
    sigma = [1] * n + [-1] * n
    allzero = True
    for p in range(n):
        for q in range(n, N):
            for k in range(1, n):
                gamma = [k * s for s in sigma]
                gamma[p] += 1
                gamma[q] -= 1
                words, rows = V.singular_system(gamma)
                pivots, free, resid = eliminate(rows, len(words))
                print("beta = wt(E_%d_%d), k = %d: weight space of dimension %d; after elimination %d "
                      "unknown(s) left, %d equation(s)" % (p, q, k, len(words), len(free), len(resid)),
                      flush=True)
                if free:
                    allzero = False
                    polys = set()
                    for row in resid:
                        for x in row.values():
                            polys.add(sp.factor(x))
                    for x in sorted(polys, key=str)[:40]:
                        print("     ", x)
    print("gl(%d|%d): Sing_{beta + k sigma}(lam) = 0 for every lam, every odd positive root beta and "
          "1 <= k <= %d: %s" % (n, n, n - 1, allzero))
    print("DONE")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 2)
