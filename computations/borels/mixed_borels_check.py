"""Borel subalgebras with several odd simple roots: for which odd positive roots does the dichotomy
hold?  Exact computation with the weight as a vector of indeterminates; it proves nothing beyond the
cases it prints, but within them each verdict holds for EVERY weight.

    python3 computations/borels/mixed_borels_check.py d21 [alpha ...]
    python3 computations/borels/mixed_borels_check.py osp M n [M n ...]

Dichotomy for (g, b, beta):  Sing_beta(lam) = 0  if  L(lam) != 0,  dim Sing_beta(lam) = 1  if
L(lam) = 0,  where  L = 2 (lam + rho, beta) - (beta, beta).

* d21: D(2,1;alpha) (brackets transcribed from the Lean definitions, computations/borels/exceptional/d21_defs_check.py)
  with the Borel subalgebra whose three simple roots are odd: -e1+e2+e3, e1-e2+e3, e1+e2-e3.
* osp: osp(M|2n) with every Borel subalgebra that contains the even Borel subalgebra of the paper and
  has all letters positive: one for every shuffle z_1 > ... > z_k of the letters delta_n > ... > delta_1
  and eps_1 > ... > eps_m.

Method, for every odd positive root beta: the equations e w = 0 (e the simple root vectors) on the weight
space lam - beta are reduced by elimination with non-zero constant pivots.  Let f be the number of unknowns
left and R(lam) the matrix of the remaining equations (polynomial entries, f columns); then
dim Sing_beta(lam) = f - rank R(lam).

  f = 1:  dim <= 1 for every lam, and the entries of R must be multiples of L whose quotients have no
          common zero (Groebner basis 1): HOLDS.
  f >= 2: J = ideal of the (f-1)-minors of R.  If J = (1) (Groebner basis), then dim <= 1 for every lam;
          with the f-minors all divisible by L and their quotients without common zero: HOLDS.
          If J != (1), there are (complex) weights with dim >= 2: FAILS; the Groebner basis of J is
          printed and the dimension is recomputed over Q at a rational point of its zero set.
"""
import itertools
import sys
from fractions import Fraction as F
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / "lean" / "scripts"))  # superpbw.py of the repository
sys.path.insert(0, str(HERE / "exceptional"))
from superpbw import LieSuperalgebra, Verma, rank_and_kernel, osp  # noqa: E402
from all_borels_check import eliminate  # noqa: E402

MINOR_LIMIT = 4000


def log(*a):
    print(" ".join(str(x) for x in a), flush=True)


def conv(x):
    return sp.Rational(x.numerator, x.denominator)


def gb(polys, lam):
    polys = [sp.expand(p) for p in polys]
    polys = [p for p in polys if p != 0]
    if not polys:
        return False, []
    if any(p.is_number for p in polys):
        return True, [sp.Integer(1)]
    G = list(sp.groebner(polys, *lam, order="grevlex").exprs)
    return (len(G) == 1 and G[0].is_number), G


def minors(R, k):
    """all k-minors of the matrix R (list of rows)"""
    out = []
    ncols = len(R[0])
    for rows in itertools.combinations(range(len(R)), k):
        for cols in itertools.combinations(range(ncols), k):
            if k == 1:
                d = R[rows[0]][cols[0]]
            else:
                d = sp.Matrix([[R[r][c] for c in cols] for r in rows]).det(method="berkowitz")
            d = sp.expand(d)
            if d != 0:
                out.append(d)
    return out


def n_minors(r, f, k):
    return sp.binomial(r, k) * sp.binomial(f, k)


def dim_sing(g, lamv, beta):
    V = Verma(g, [F(x) for x in lamv])
    words, rows = V.singular_system(beta)
    rk, ker = rank_and_kernel(rows, len(words))
    return len(ker)


def rational_point(G, lam):
    """a rational point of the zero set of G, if sympy finds one"""
    try:
        sols = sp.solve(G, list(lam), dict=True)
    except Exception:
        return None
    vals = [sp.Rational(k + 2, 2 * k + 5) for k in range(len(lam))]
    for s in sols:
        pt = []
        sub = {x: v for x, v in zip(lam, vals) if x not in s}
        for x in lam:
            y = sp.nsimplify(s[x].subs(sub)) if x in s else sub[x]
            pt.append(y)
        if all(sp.sympify(y).is_Rational for y in pt):
            return [F(int(sp.numer(y)), int(sp.denom(y))) for y in pt]
    return None


def analyse(g, lam, beta, L, name):
    V = Verma(g, list(lam), conv=conv)
    words, rows = V.singular_system(beta)
    pivots, free, resid = eliminate(rows, len(words))
    cols = sorted(free)
    f = len(cols)
    R, seen = [], set()
    for row in resid:
        assert set(row) <= set(cols)
        vec = tuple(sp.expand(row.get(c, 0)) for c in cols)
        if any(x != 0 for x in vec) and vec not in seen:
            seen.add(vec)
            R.append(vec)
    head = "%s: weight space %d, unknowns left f = %d, equations left %d" % (name, len(words), f, len(R))
    Lp = sp.Poly(L, *lam)

    def divisible(ps):
        qs = []
        for p in ps:
            q, r = sp.div(sp.Poly(p, *lam), Lp)
            if not r.is_zero:
                return None
            qs.append(q.as_expr())
        return qs
    if f == 0:
        log(head, "-> Sing = 0 for every lam: UNEXPECTED")
        return "UNEXPECTED"
    if f >= 2:
        k = f - 1
        if n_minors(len(R), f, k) > MINOR_LIMIT:
            log(head, "-> too many minors: UNDECIDED")
            return "UNDECIDED"
        one, G = gb(minors(R, k), lam)
        if not one:
            log(head, "-> the (f-1)-minors have common zeros: FAILS (dim >= 2 there). Groebner basis:")
            for p in G:
                log("       ", sp.factor(p))
            pt = rational_point(G, lam)
            if pt is not None:
                Lval = L.subs({x: sp.Rational(y.numerator, y.denominator) for x, y in zip(lam, pt)})
                log("        at lam = %s: L = %s, dim Sing = %d (over Q)"
                    % ([str(y) for y in pt], Lval, dim_sing(g, pt, beta)))
            return "FAILS"
    if n_minors(len(R), f, f) > MINOR_LIMIT:
        log(head, "-> dim <= 1 for every lam; too many f-minors to test the locus: PARTIAL")
        return "PARTIAL"
    top = minors(R, f)
    qs = divisible(top)
    if qs is None:
        log(head, "-> an f-minor is not divisible by L: UNEXPECTED")
        return "UNEXPECTED"
    one, G = gb(qs, lam)
    if not one:
        log(head, "-> dim <= 1, but Sing != 0 also off H_beta?? quotients:", [sp.factor(p) for p in G])
        return "UNEXPECTED"
    log(head, "-> HOLDS for every lam (L = %s)" % sp.factor(L))
    return "HOLDS"


def rho_of(g):
    rho = [sp.Integer(0)] * g.rank
    for a in g.pos:
        h = sp.Rational(1, 2) * (1 if g.par[a] == 0 else -1)
        rho = [rho[i] + h * g.wt[a][i] for i in range(g.rank)]
    return rho


def odd_positive(g):
    return [g.wt[a] for a in g.pos if g.par[a] == 1]


def simple_desc(g, names):
    out = []
    for a in g.simple_roots():
        out.append("%s%s" % (fmt(g.wt[a], names), "(odd)" if g.par[a] else ""))
    return ", ".join(out)


def fmt(w, names):
    s = ""
    for x, nm in zip(w, names):
        if x == 0:
            continue
        c = "+" if x > 0 else "-"
        s += c + ("" if abs(x) == 1 else str(abs(x))) + nm
    return s.lstrip("+") or "0"


# ------------------------------------------------------------------------------------------------
def run_d21(alphas):
    import d21_defs_check as D

    class D21Mixed(LieSuperalgebra):
        def __init__(self, alpha):
            order = [("H", i) for i in range(3)] + [b for b in D.BASIS if b[0] != "H"]
            cartan = [("H%d" % i, None) for i in range(3)]
            roots = [(str(b), None, D.gpar(b), D.weight(b)) for b in order[3:]]
            pos = {D.weight(b) for b in D.BASIS
                   if b[0] == "E" or (b[0] == "V" and sum(1 for x in b[1] if not x) <= 1)}
            super().__init__("D(2,1;%s), three odd simple roots" % alpha, None, cartan, roots,
                             lambda w: w in pos)
            self.ht_vec = (1, 1, 1)
            self.gidx = {b: j for j, b in enumerate(order)}
            for a, x in enumerate(order):
                for b, y in enumerate(order):
                    self._br[(a, b)] = {self.gidx[z]: F(c) for z, c in D.brD(alpha, x, y).items()}
    res = {}
    names = ["e1", "e2", "e3"]
    for alpha in alphas:
        g = D21Mixed(alpha)
        c = [sp.Rational(x.numerator, x.denominator) for x in D.cD(alpha)]
        lam = sp.symbols("l0:3")
        rho = rho_of(g)
        log("== %s; simple roots: %s; rho = %s" % (g.name, simple_desc(g, names), rho))
        assert len(g.simple_roots()) == 3 and all(g.par[a] for a in g.simple_roots())

        def form(u, v):
            return sum(c[i] * u[i] * v[i] for i in range(3))
        for beta in odd_positive(g):
            L = sp.expand(2 * form([lam[i] + rho[i] for i in range(3)], beta) - form(beta, beta))
            st = analyse(g, lam, beta, L, "  beta = %s" % fmt(beta, names))
            res.setdefault(st, 0)
            res[st] += 1
        log("   beta = e1+e2+e3: dim Sing at lam = 0: %d; at lam = beta: %d; at lam = (1,2,3)/7 (not on H_beta in general): %d"
            % (dim_sing(g, [0, 0, 0], (1, 1, 1)), dim_sing(g, [1, 1, 1], (1, 1, 1)),
               dim_sing(g, [F(1, 7), F(2, 7), F(3, 7)], (1, 1, 1))))
    log("D(2,1;alpha) summary:", res)


def run_osp(pairs):
    res = {}
    fails = []
    for M, n in pairs:
        g0 = osp(M, n)
        m = M // 2
        k = n + m
        names = g0.coords
        cartan = [(g0.names[a], g0.mats[a]) for a in range(g0.rank)]
        roots = [(g0.names[a], g0.mats[a], g0.par[a], g0.wt[a]) for a in range(g0.rank, g0.dim)]
        sgn = [1] * n + [-1] * m

        def form(u, v):
            return sum(sgn[i] * u[i] * v[i] for i in range(k))
        for dpos in itertools.combinations(range(k), n):
            # letters in decreasing order: position p holds a delta iff p in dpos
            val = [0] * k
            di, ei = n, 1
            word = ""
            for p in range(k):
                if p in dpos:
                    val[n - di] = k - p          # coordinate of delta_di
                    di -= 1
                    word += "d"
                else:
                    val[n + ei - 1] = k - p      # coordinate of eps_ei
                    ei += 1
                    word += "e"
            val = tuple(val)
            g = LieSuperalgebra("osp(%d|%d), letters %s" % (M, 2 * n, word), g0.parV, cartan, roots,
                                lambda w, val=val: sum(x * y for x, y in zip(w, val)) > 0)
            g.ht_vec = val
            lam = sp.symbols("l0:%d" % k)
            rho = rho_of(g)
            nodd = sum(1 for a in g.simple_roots() if g.par[a])
            log("== %s; simple roots: %s; %d odd simple root(s)" % (g.name, simple_desc(g, names), nodd))
            for beta in odd_positive(g):
                L = sp.expand(2 * form([lam[i] + rho[i] for i in range(k)], beta) - form(beta, beta))
                st = analyse(g, lam, beta, L, "  beta = %s" % fmt(beta, names))
                res.setdefault(st, 0)
                res[st] += 1
                if st != "HOLDS":
                    fails.append((g.name, fmt(beta, names), st))
    log("osp summary:", res)
    for x in fails:
        log("   not HOLDS:", x)


if __name__ == "__main__":
    if sys.argv[1] == "d21":
        al = [F(x) for x in sys.argv[2:]] or [F(2), F(3), F(1, 2), F(5, 7), F(1)]
        run_d21(al)
    else:
        a = [int(x) for x in sys.argv[2:]]
        run_osp(list(zip(a[0::2], a[1::2])))
    log("DONE")
