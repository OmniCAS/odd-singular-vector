"""gl(V) with an arbitrary order of parities: exact check of the closed formula for the singular vector
(theory note of 2026-12-06, Theorem S3).  It proves nothing beyond the cases it runs; the weight is a
vector of indeterminates.

    python3 computations/borels/all_borels_formula.py [max N]

Positions 1..N with signs sigma_i = +1 (even) or -1 (odd), simple root vectors e_a = E_{a,a+1}.  For
1 <= k <= N put

    L_k(lam) = sigma_1 lam_1 - sigma_k lam_k + sum_{1 < a < k} sigma_a
             = (lam + rho, eps_1 - eps_k) - (eps_1 - eps_k, eps_1 - eps_k) / 2,
    w_k(lam) = sum over chains k = i_0 > i_1 > ... > i_s = 1 of
               ( prod over 1 < r < k not in the chain of sigma_r L_r(lam) ) E_{i_0 i_1} ... E_{i_{s-1} i_s} v,

with w_1 = v.  Checked for every word of parities of length N <= max N (the root eps_1 - eps_N is even or
odd according to the word):

  (1) e_a w_N = 0 for a <= N - 2;
  (2) e_{N-1} w_N = sigma_{N-1} L_N(lam) w_{N-1};
  (3) the coefficient of the full chain in w_N is 1 (so w_N != 0 for every lam).
"""
import itertools
import sys
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / "lean" / "scripts"))  # superpbw.py of the repository
from superpbw import Verma  # noqa: E402
from all_borels_check import gl_word  # noqa: E402


def main(maxN):
    count = 0
    for N in range(2, maxN + 1):
        for word in itertools.product((0, 1), repeat=N):
            g = gl_word(word)
            lam = sp.symbols("l1:%d" % (N + 1))
            sig = [1 if x == 0 else -1 for x in word]
            V = Verma(g, list(lam), conv=lambda x: sp.Rational(x.numerator, x.denominator))
            E = lambda i, j: g.index["E%d_%d" % (i - 1, j - 1)]  # noqa: E731

            def L(k):
                return sig[0] * lam[0] - sig[k - 1] * lam[k - 1] + sum(sig[a - 1] for a in range(2, k))

            def w(k):
                if k == 1:
                    return V.hwv()
                out = {}
                mids = list(range(2, k))
                for s in range(len(mids) + 1):
                    for inner in itertools.combinations(mids, s):
                        chain = [k] + sorted(inner, reverse=True) + [1]
                        coef = sp.Integer(1)
                        for r in mids:
                            if r not in inner:
                                coef *= sig[r - 1] * L(r)
                        vec = V.apply_product([E(chain[t], chain[t + 1]) for t in range(len(chain) - 1)])
                        out = V.add(out, vec, coef)
                return {x: sp.expand(c) for x, c in out.items() if sp.expand(c) != 0}
            wN = w(N)
            for a in range(1, N - 1):
                r = {x: sp.expand(c) for x, c in V.act(E(a, a + 1), wN).items()}
                assert all(c == 0 for c in r.values()), (word, "e_a w != 0", a)
            lhs = {x: sp.expand(c) for x, c in V.act(E(N - 1, N), wN).items()}
            lhs = {x: c for x, c in lhs.items() if c != 0}
            rhs = {x: sp.expand(sig[N - 2] * L(N) * c) for x, c in w(N - 1).items()}
            rhs = {x: c for x, c in rhs.items() if c != 0}
            assert lhs == rhs, (word, "e_{N-1} w_N != sigma L w_{N-1}")
            full = [x for x in wN if len(x) == N - 1]
            assert len(full) == 1 and wN[full[0]] in (1, -1), (word, "full chain")
            count += 1
        print("N = %d: all %d words of parities pass" % (N, 2 ** N), flush=True)
    print("words checked:", count)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 6)
