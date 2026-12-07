"""gl(V) with an arbitrary order of parities (any Borel subalgebra of gl(m|n) containing the diagonal
matrices): exact check of the dichotomy for the odd positive roots.  It proves nothing beyond the
cases it runs; within them the conclusion holds for EVERY weight (the weight is a vector of
indeterminates and the elimination uses only non-zero constant pivots).

    python3 computations/borels/all_borels_check.py [max N] [print]

A Borel subalgebra of gl(m|n) containing the diagonal matrices is given by an order z_1 < ... < z_N of
the basis, i.e. by its word of parities (0 even, 1 odd); n+ is spanned by the E_{i,j} with i < j.
For an odd positive root beta = wt(E_{i,j}) (i < j of different parities) all vectors of weight
lam - beta lie in U(l) v, l = gl(z_i, ..., z_j) (reduction to the support), so it is enough to treat
the highest root beta = wt(E_{1,N}) for every word with different first and last letters.  Exchanging
the two parities does not change the problem, so the first letter is taken even.

For each such word of length N <= max N, with lam = (l_0, ..., l_{N-1}) indeterminates:

1. the equations e w = 0 (e the simple root vectors E_{a,a+1}) on the weight space lam - beta
   (dimension 2^(N-2)) are reduced by elimination with non-zero constant pivots; this must leave exactly
   one unknown, the coefficient of the full chain, whose remaining equations p_i(lam) x = 0 must have
   every p_i divisible by  L = 2(lam + rho, beta) - (beta, beta)  with one quotient a non-zero constant.
   Then, for every lam: Sing_beta(lam) is a line if L(lam) = 0 and is zero otherwise;
2. the number of changes of parity in the word is recorded: 1 change is the case of the theorem of
   Liu-Luo-Wang (and of its mirror image); >= 3 changes are Borel subalgebras with several odd simple
   roots in the support of beta (Theorem gl-all of paper/main.tex, Section 9, proves the dichotomy for
   all words; this script is the computational check of it);
3. with `print`, the solution (coefficient of each PBW word, full chain normalised to 1) is printed
   for N <= 5.
"""
import itertools
import sys
from fractions import Fraction as F
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / "lean" / "scripts"))  # superpbw.py of the repository
from superpbw import LieSuperalgebra, Verma  # noqa: E402


def gl_word(word):
    N = len(word)
    cartan = [("H%d" % p, {(p, p): F(1)}) for p in range(N)]
    roots = []
    for p in range(N):
        for q in range(N):
            if p != q:
                w = [0] * N
                w[p] += 1
                w[q] -= 1
                roots.append(("E%d_%d" % (p, q), {(p, q): F(1)}, (word[p] + word[q]) % 2, tuple(w)))

    def is_positive(w):
        return w.index(1) < w.index(-1)

    def neg_key(nm, w):
        return (w.index(-1), w.index(1))
    g = LieSuperalgebra("gl, parities " + "".join(map(str, word)), list(word), cartan, roots,
                        is_positive, neg_key)
    g.ht_vec = tuple(N - i for i in range(N))
    return g


def eliminate(rows, ncols):
    """Elimination with non-zero constant pivots.  Returns (pivots, free columns, residual rows)."""
    rows = [dict(r) for r in rows]
    used = [False] * len(rows)
    free = set(range(ncols))
    pivots = []
    while True:
        found = None
        for r, row in enumerate(rows):
            if used[r]:
                continue
            for c, x in row.items():
                if c in free and sp.sympify(x).is_number and x != 0:
                    found = (r, c)
                    break
            if found:
                break
        if not found:
            break
        r, c = found
        used[r] = True
        free.discard(c)
        piv = rows[r][c]
        pivots.append((r, c, dict(rows[r])))
        for i, row in enumerate(rows):
            if i == r or c not in row:
                continue
            f = row[c] / piv
            for cc, x in rows[r].items():
                y = sp.expand(row.get(cc, 0) - f * x)
                if y == 0:
                    row.pop(cc, None)
                else:
                    row[cc] = y
    resid = [row for i, row in enumerate(rows) if not used[i] and row]
    return pivots, free, resid


def changes(word):
    return sum(1 for a, b in zip(word, word[1:]) if a != b)


def main(maxN, show):
    total = {}
    for N in range(2, maxN + 1):
        for mid in itertools.product((0, 1), repeat=N - 2):
            word = (0,) + mid + (1,)
            g = gl_word(word)
            lam = sp.symbols("l0:%d" % N)
            sgn = [1 if x == 0 else -1 for x in word]

            def form(u, v):
                return sum(sgn[i] * u[i] * v[i] for i in range(N))
            rho = [sp.Integer(0)] * N
            for a in g.pos:
                h = sp.Rational(1, 2) * (1 if g.par[a] == 0 else -1)
                rho = [rho[i] + h * g.wt[a][i] for i in range(N)]
            beta = [0] * N
            beta[0] += 1
            beta[N - 1] -= 1
            assert g.is_positive(tuple(beta))
            L = sp.expand(2 * form([lam[i] + rho[i] for i in range(N)], beta) - form(beta, beta))
            V = Verma(g, list(lam), conv=lambda x: sp.Rational(x.numerator, x.denominator))
            words, rows = V.singular_system(beta)
            assert len(words) == 2 ** (N - 2), (word, len(words))
            pivots, free, resid = eliminate(rows, len(words))
            assert len(free) == 1, (word, "free unknowns", len(free))
            c0 = next(iter(free))
            assert len(words[c0]) == N - 1, (word, "the free unknown is not the full chain")
            ps = []
            for row in resid:
                assert set(row) <= {c0}, (word, "residual row with an eliminated unknown")
                ps.append(row[c0])
            assert ps, (word, "no residual equation")
            const = False
            for p in ps:
                q, r = sp.div(sp.Poly(p, *lam), sp.Poly(L, *lam))
                assert r.is_zero, (word, "residual not divisible by L", p)
                if q.as_expr().is_number and q.as_expr() != 0:
                    const = True
            assert const, (word, "no residual equal to a non-zero constant times L", ps)
            k = changes(word)
            total.setdefault((N, k), 0)
            total[(N, k)] += 1
            print("  %s  N=%d, %d change(s) of parity, weight space %d: one free unknown (the full chain); "
                  "residuals %d, all multiples of L = %s, one with a constant quotient: dichotomy for "
                  "every lam" % ("".join(map(str, word)), N, k, len(words), len(ps), L), flush=True)
            if show and N <= 5:
                sol = {c0: sp.Integer(1)}
                for r, c, row in reversed(pivots):
                    s = 0
                    for cc, x in row.items():
                        if cc != c:
                            s += x * sol.get(cc, 0)
                    sol[c] = sp.factor(sp.expand(-s / row[c]))
                for c in sorted(sol, key=lambda c: -len(words[c])):
                    nm = " ".join(g.names[g.neg[i]] for i in words[c])
                    print("        [%s] : %s" % (nm, sol[c]))
    print("words treated, by (N, number of changes of parity):", dict(sorted(total.items())))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 6, len(sys.argv) > 2)
