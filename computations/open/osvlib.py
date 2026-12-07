"""Shared library for the computations of 2026-12-07 (tasks A-F, see README.md).

Everything is exact: rational numbers (fractions.Fraction) at points, and polynomials over QQ
(sympy.polys.rings) for weights in indeterminates.  The PBW/Verma arithmetic is the engine
lean/scripts/superpbw.py of this repository, unchanged; the algebras are built from matrices (osp, gl) or from the tables of
computations/borels/exceptional/exc_algebras.py (D(2,1;alpha), G(3), F(4)).

Main tools
----------
* Algebra / Borel: an algebra with a fixed Cartan subalgebra and a full table of brackets; a Borel
  subalgebra is a set of positive roots.  `Algebra.borels(start)` lists all Borel subalgebras with the
  even part of `start` (closure under odd reflections at isotropic simple roots).
* Strat: exact rank stratification of the singular system on the hyperplane H_beta.  Gaussian
  elimination over QQ[lambda] in which a pivot is used only where it cannot vanish; when no such pivot
  is left, one entry is factored and the computation splits into the cases "factor q_1 = 0",
  "q_1 != 0, q_2 = 0", ..., "all q_i != 0" (only linear factors are split; a non-linear factor is
  reported as UNRESOLVED).  The cases partition H_beta; on each case the rank is constant.  So the
  result gives dim Sing_beta(lambda) for EVERY lambda in H_beta, and the set {dim >= 2} is the union of
  the affine subspaces of the cases with corank >= 2.
* point computations: Sing_beta at a rational weight, the spans of N_alpha = U(n^-) f_alpha v and of
  f_alpha M in the weight space lambda - beta, intersections and sums.
"""
import itertools
import sys
import time
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO / "lean" / "scripts"))  # superpbw.py
sys.path.insert(0, str(REPO / "computations" / "borels" / "exceptional"))  # exc_algebras.py
sys.path.insert(0, str(REPO / "computations" / "borels"))  # all_borels_check.py (taskD.py)
from superpbw import LieSuperalgebra, Verma, rank_and_kernel  # noqa: E402
import superpbw  # noqa: E402

from sympy.polys.domains import QQ  # noqa: E402
from sympy.polys.rings import ring  # noqa: E402


def log(*a):
    print(" ".join(str(x) for x in a), flush=True)


def fr(c):
    """QQ element -> Fraction"""
    return F(int(c.numerator), int(c.denominator))


def qq(x):
    x = F(x)
    return QQ(x.numerator, x.denominator)


# =================================================================================================
# algebras and Borel subalgebras
# =================================================================================================
class TableAlg(LieSuperalgebra):
    """brackets read from a shared full table"""

    def bracket(self, a, b):
        return self._br.get((a, b), {})


def solve_square(S, rhs):
    """exact solution of S x = rhs (S square, invertible)"""
    n = len(S)
    A = [[F(x) for x in row] + [F(rhs[i])] for i, row in enumerate(S)]
    for c in range(n):
        p = next(i for i in range(c, n) if A[i][c] != 0)
        A[c], A[p] = A[p], A[c]
        inv = 1 / A[c][c]
        A[c] = [x * inv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return [A[i][n] for i in range(n)]


class Algebra:
    """name, basis (names, parities, weights), rank, bracket table, form on weights, coordinate names"""

    def __init__(self, name, names, par, wt, rank, table, form, coords, fmt_root=None, letters=None):
        self.name = name
        self.names, self.par, self.wt = names, par, wt
        self.rank = rank
        self.dim = len(names)
        self.table = table
        self.form = form
        self.coords = coords
        self._fmt = fmt_root
        self.letters = letters          # osp: the unit vectors delta_i, eps_j and their names
        self.roots = [tuple(w) for w in wt[rank:]]
        self.rootpar = {tuple(wt[a]): par[a] for a in range(rank, self.dim)}
        self._borels = {}

    def fmt(self, w):
        if self._fmt:
            return self._fmt(w)
        return str(tuple(w))

    def isotropic(self, w):
        return self.rootpar.get(tuple(w)) == 1 and self.form(w, w) == 0

    def borel(self, posset, label=None):
        key = frozenset(posset)
        B = self._borels.get(key)
        if B is None:
            B = Borel(self, key, label)
            self._borels[key] = B
        return B

    def borels(self, start):
        """all Borel subalgebras with the even part of `start` (odd reflections, breadth first)"""
        B0 = self.borel(start)
        seen = {B0.key: B0}
        order = [B0]
        k = 0
        while k < len(order):
            B = order[k]
            k += 1
            for a in B.iso_simple:
                nb = B.reflect(a)
                if nb.key not in seen:
                    seen[nb.key] = nb
                    order.append(nb)
        return order


class Borel:
    def __init__(self, alg, posset, label=None):
        self.alg = alg
        self.key = posset
        A = alg
        cartan = [(A.names[a], None) for a in range(A.rank)]
        roots = [(A.names[a], None, A.par[a], tuple(A.wt[a])) for a in range(A.rank, A.dim)]
        g = TableAlg(A.name, None, cartan, roots, lambda w: w in posset)
        g._br = A.table
        self.g = g
        simple = g.simple_roots()
        self.simple = simple
        if len(simple) == A.rank:
            S = [[F(x) for x in g.wt[a]] for a in simple]
            # ht with ht . alpha = 1 for every simple root alpha
            St = [list(r) for r in S]
            g.ht_vec = tuple(solve_square(St, [1] * A.rank))
        else:
            raise ValueError("simple roots are not a basis")
        for a in g.pos:
            assert sum(x * y for x, y in zip(g.ht_vec, g.wt[a])) > 0
        half = F(1, 2)
        self.rho = [sum(((half if g.par[a] == 0 else -half) * g.wt[a][i] for a in g.pos), F(0))
                    for i in range(A.rank)]
        self.iso_simple = [a for a in simple if A.isotropic(g.wt[a])]
        self.odd_simple = [a for a in simple if g.par[a] == 1]
        self.fidx = {}
        for a in g.pos:
            (b,) = g.byweight[tuple(-x for x in g.wt[a])]
            self.fidx[a] = b
        self.label = label or self.describe()

    def reflect(self, a):
        w = tuple(self.g.wt[a])
        new = set(self.key)
        new.discard(w)
        new.add(tuple(-x for x in w))
        return self.alg.borel(new)

    def simple_weights(self):
        return [tuple(self.g.wt[a]) for a in self.simple]

    def describe(self):
        A = self.alg
        if A.letters:
            # osp: order the letters by |ht| (decreasing), sign of ht for eps letters
            vals = []
            for nm, vec in A.letters:
                v = sum(x * y for x, y in zip(self.g.ht_vec, vec))
                vals.append((abs(v), nm, v))
            vals.sort(key=lambda t: -t[0])
            out = []
            for _, nm, v in vals:
                out.append(("-" if v < 0 else "") + nm)
            return " ".join(out)
        return "simple: " + ", ".join(A.fmt(w) + ("*" if self.g.par[a] else "")
                                      for a, w in zip(self.simple, self.simple_weights()))

    def word(self):
        """d/e word of the letter sequence (osp), as in the 12-06 logs; a minus sign marks -eps_m"""
        return "".join(("-" if t.startswith("-") else "") + t.lstrip("-")[0] for t in self.label.split())

    def odd_positive(self):
        return [tuple(self.g.wt[a]) for a in self.g.pos if self.g.par[a] == 1]

    def idx_of(self, w):
        (a,) = self.g.byweight[tuple(w)]
        return a


# ---- osp(M|2n) ---------------------------------------------------------------------------------
def osp_algebra(M, n):
    g0 = superpbw.osp(M, n)
    m = M // 2
    k = n + m
    table = {}
    for a in range(g0.dim):
        for b in range(g0.dim):
            table[(a, b)] = g0.bracket(a, b)
    sgn = [1] * n + [-1] * m

    def form(u, v):
        return sum(sgn[i] * F(u[i]) * F(v[i]) for i in range(k))
    names = g0.coords                       # ['d2','d1','e1','e2','e3'] for n = 2, m = 3

    def fmt(w):
        s = ""
        for x, nm in zip(w, names):
            if x == 0:
                continue
            c = "+" if x > 0 else "-"
            s += c + ("" if abs(x) == 1 else str(abs(x))) + nm
        return s.lstrip("+") or "0"
    letters = []
    for c in range(k):
        vec = tuple(1 if i == c else 0 for i in range(k))
        letters.append((names[c], vec))
    A = Algebra("osp(%d|%d)" % (M, 2 * n), g0.names, g0.par, g0.wt, g0.rank, table, form, names, fmt, letters)
    A.n, A.m, A.M = n, m, M
    # distinguished positive system: lexicographic in (d_n, ..., d_1, e_1, ..., e_m)
    A.start = frozenset(w for w in A.roots if next(x for x in w if x != 0) > 0)
    return A


def osp_word_posset(A, word):
    """positive roots of the Borel with positive letters given by a d/e word (as in mixed_borels_check)"""
    n, m = A.n, A.m
    k = n + m
    val = [0] * k
    di, ei = n, 1
    for p, ch in enumerate(word):
        if ch == "d":
            val[n - di] = k - p
            di -= 1
        else:
            val[n + ei - 1] = k - p
            ei += 1
    return frozenset(w for w in A.roots if sum(x * y for x, y in zip(w, val)) > 0)


def osp_root(A, s):
    """'d2+e1' -> weight vector"""
    k = A.n + A.m
    w = [0] * k
    s = s.replace("-", "+-")
    for t in s.split("+"):
        if not t:
            continue
        sg = -1 if t.startswith("-") else 1
        t = t.lstrip("-")
        c = 1
        if t[0].isdigit():
            c = int(t[0])
            t = t[1:]
        w[A.coords.index(t)] += sg * c
    return tuple(w)


# ---- exceptional algebras ----------------------------------------------------------------------
def exc_algebra(kind, alpha=None):
    import exc_algebras as X
    quiet = lambda *a: None  # noqa: E731
    if kind == "G3":
        g = X.G3(log=quiet, pbw="default")
    elif kind == "F4":
        g = X.F4(log=quiet, pbw="default")
    elif kind == "D21":
        g = X.D21(alpha, log=quiet, pbw="default")
    else:
        raise ValueError(kind)
    table = {}
    for a in range(g.dim):
        for b in range(g.dim):
            table[(a, b)] = g.bracket(a, b)

    def form(u, v):
        return g.pair(u, v)
    coords = ["h%d" % i for i in range(g.rank)]
    A = Algebra(g.name, g.names, g.par, g.wt, g.rank, table, form, coords)
    A.start = frozenset(tuple(g.wt[a]) for a in g.pos)
    A.base = g
    return A


# =================================================================================================
# exact linear algebra over QQ (Fractions)
# =================================================================================================
def rref(rows, ncols):
    """reduced row echelon form of a list of rows (lists of length ncols); returns (rows, pivots)"""
    M = [[F(x) for x in r] for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    return M[:r], piv


def rank_of(vecs, n):
    if not vecs:
        return 0
    return len(rref(vecs, n)[1])


def kernel_cols(vecs, n):
    """vecs: list of column vectors (length n); returns a basis of {x : sum x_i vecs_i = 0}"""
    k = len(vecs)
    rows = [{i: vecs[i][j] for i in range(k) if vecs[i][j] != 0} for j in range(n)]
    return rank_and_kernel(rows, k)[1]


def intersect(A, B, n):
    """bases A, B (lists of vectors of length n) -> basis of span(A) cap span(B)"""
    if not A or not B:
        return []
    ker = kernel_cols(A + [[-x for x in b] for b in B], n)
    out = []
    for x in ker:
        v = [sum((x[i] * A[i][j] for i in range(len(A))), F(0)) for j in range(n)]
        out.append(v)
    # a basis
    if not out:
        return []
    R, _ = rref(out, n)
    return R


class Affine:
    """an affine subspace {x : E x + e = 0} of Q^r, kept in reduced row echelon form"""

    def __init__(self, eqs, r):
        # eqs: list of (coeffs[r], const)
        rows = [list(c) + [F(d)] for c, d in eqs]
        R, piv = rref(rows, r + 1)
        if r in piv:
            raise ValueError("empty affine subspace")
        self.rows = [tuple(x) for x in R]
        self.piv = piv
        self.r = r
        self.dim = r - len(piv)

    def key(self):
        return tuple(self.rows)

    def param(self):
        """(point, directions)"""
        r = self.r
        free = [c for c in range(r) if c not in self.piv]
        p = [F(0)] * r
        for row, c in zip(self.rows, self.piv):
            p[c] = -row[r]
        dirs = []
        for f in free:
            d = [F(0)] * r
            d[f] = F(1)
            for row, c in zip(self.rows, self.piv):
                d[c] = -row[f]
            dirs.append(d)
        return p, dirs

    def contains_point(self, x):
        return all(sum(row[i] * x[i] for i in range(self.r)) + row[self.r] == 0 for row in self.rows)

    def contains(self, other):
        p, dirs = other.param()
        if not self.contains_point(p):
            return False
        for d in dirs:
            if any(sum(row[i] * d[i] for i in range(self.r)) != 0 for row in self.rows):
                return False
        return True

    def random_point(self, rng):
        p, dirs = self.param()
        x = list(p)
        for d in dirs:
            t = F(rng.randint(-10 ** 6, 10 ** 6), rng.randint(1, 10 ** 4))
            x = [a + t * b for a, b in zip(x, d)]
        return x

    def shifted(self, s):
        """{x + s : x in self}"""
        eqs = []
        for row in self.rows:
            c = row[:self.r]
            d = row[self.r] - sum(ci * si for ci, si in zip(c, s))
            eqs.append((c, d))
        return Affine(eqs, self.r)


# =================================================================================================
# rank stratification over QQ[lambda]
# =================================================================================================
def lkey(q):
    return tuple(sorted(q.monic().terms()))


def totdeg(p):
    return max(sum(m) for m, _ in p.terms())


def pkey(p):
    return tuple(sorted(p.terms()))


class Strat:
    """exact rank stratification of a matrix over QQ[x] (see the module docstring)"""

    def __init__(self, R, deadline=None, max_nodes=10 ** 7):
        self.R = R
        self.deadline = deadline
        self.branches = []
        self.unresolved = []
        self.nodes = 0
        self.max_nodes = max_nodes
        self._fac = {}

    def factors(self, p):
        k = pkey(p)
        r = self._fac.get(k)
        if r is None:
            c, fl = p.factor_list()
            r = [f.monic() for f, _ in fl]
            self._fac[k] = r
        return r

    def run(self, rows):
        rows = [dict(r) for r in rows]
        rows = [r for r in rows if r]
        self._rec(rows, 0, [], [])
        return self

    def _check(self):
        self.nodes += 1
        if self.deadline is not None and time.time() > self.deadline:
            raise TimeoutError
        if self.nodes > self.max_nodes:
            raise TimeoutError

    def _const_pivot(self, rows):
        best = None
        for i, row in enumerate(rows):
            if best is not None and len(row) >= best[0]:
                continue
            for c, x in row.items():
                if x.is_ground:
                    best = (len(row), i, c)
                    break
        return None if best is None else (best[1], best[2])

    def _unit_pivot(self, rows, ckeys):
        best = None
        for i, row in enumerate(rows):
            for c, x in row.items():
                if all(lkey(f) in ckeys for f in self.factors(x)):
                    sc = (len(row), len(x))
                    if best is None or sc < best[0]:
                        best = (sc, i, c)
        return None if best is None else (best[1], best[2])

    def _normalize(self, row, ckeys):
        R = self.R
        it = iter(row.values())
        g = next(it)
        for x in it:
            if g.is_ground:
                break
            g = g.gcd(x)
        if g.is_ground:
            return row
        d = R.one
        for f in self.factors(g):
            if lkey(f) in ckeys:
                # full power of f dividing g
                h = g
                while not h.rem(f):
                    d = d * f
                    h = h.exquo(f)
        if d == R.one:
            return row
        return {c: x.exquo(d) for c, x in row.items()}

    def _elim(self, rows, i, c, ckeys):
        R = self.R
        prow = rows[i]
        p = prow[c]
        out = []
        if p.is_ground:
            inv = 1 / p.LC
            for j, row in enumerate(rows):
                if j == i:
                    continue
                a = row.get(c)
                if a is None:
                    out.append(row)
                    continue
                f = a * inv
                nr = dict(row)
                del nr[c]
                for cc, x in prow.items():
                    if cc == c:
                        continue
                    y = nr.get(cc, R.zero) - f * x
                    if y:
                        nr[cc] = y
                    else:
                        nr.pop(cc, None)
                if nr:
                    out.append(nr)
        else:
            for j, row in enumerate(rows):
                if j == i:
                    continue
                a = row.get(c)
                if a is None:
                    out.append(row)
                    continue
                nr = {}
                for cc in set(row) | set(prow):
                    if cc == c:
                        continue
                    y = p * row.get(cc, R.zero) - a * prow.get(cc, R.zero)
                    if y:
                        nr[cc] = y
                if nr:
                    out.append(self._normalize(nr, ckeys))
        return out

    def _branch_entry(self, rows, ckeys):
        best = None
        for row in rows:
            for c, x in row.items():
                nu = [f for f in self.factors(x) if lkey(f) not in ckeys]
                if not nu or any(totdeg(f) > 1 for f in nu):
                    continue
                sc = (len(nu), sum(len(f) for f in nu))
                if best is None or sc < best[0]:
                    best = (sc, nu)
        return None if best is None else best[1]

    def _sub(self, q):
        R = self.R
        terms = dict(q.terms())
        for j in reversed(range(R.ngens)):
            mon = tuple(1 if i == j else 0 for i in range(R.ngens))
            if mon in terms:
                cj = terms[mon]
                gen = R.gens[j]
                return gen, gen - q * (1 / cj)
        raise ValueError("not a linear form")

    def _rec(self, rows, rank, eqs, conds):
        ckeys = {lkey(q) for q in conds}
        while True:
            self._check()
            rows = [r for r in rows if r]
            if not rows:
                self.branches.append((eqs, conds, rank))
                return
            piv = self._const_pivot(rows)
            if piv is None:
                piv = self._unit_pivot(rows, ckeys)
            if piv is not None:
                rows = self._elim(rows, piv[0], piv[1], ckeys)
                rank += 1
                continue
            qs = self._branch_entry(rows, ckeys)
            if qs is None:
                self.unresolved.append((eqs, conds, rank, rows))
                return
            for k, q in enumerate(qs):
                gen, expr = self._sub(q)
                nconds = []
                ok = True
                for c0 in conds + qs[:k]:
                    c1 = c0.compose(gen, expr)
                    if not c1:
                        ok = False
                        break
                    if not c1.is_ground:
                        nconds.append(c1.monic())
                if not ok:
                    continue
                nrows = []
                for row in rows:
                    nr = {}
                    for cc, x in row.items():
                        y = x.compose(gen, expr)
                        if y:
                            nr[cc] = y
                    if nr:
                        nrows.append(nr)
                self._rec(nrows, rank, eqs + [q], nconds)
            conds = conds + qs
            ckeys = {lkey(q) for q in conds}


def linform_vec(q, r):
    """linear PolyElement -> (coeffs[r], const) as Fractions"""
    c = [F(0)] * r
    d = F(0)
    for mon, x in q.terms():
        s = sum(mon)
        if s == 0:
            d = fr(x)
        elif s == 1:
            c[mon.index(1)] = fr(x)
        else:
            raise ValueError("not linear")
    return c, d


def stratify_on_hyperplane(B, beta, deadline=None, max_nodes=10 ** 7):
    """dim Sing_beta(lambda) for every lambda in H_beta, for the Borel B.

    Returns a dict: ncols, strata [(Affine, corank)], unresolved count, the H_beta equation, time."""
    A = B.alg
    g = B.g
    r = A.rank
    t0 = time.time()
    R, *xs = ring(",".join("l%d" % i for i in range(r)), QQ)
    # H_beta : 2 (lam + rho, beta) - (beta, beta) = 0
    coef = [2 * A.form([1 if i == j else 0 for i in range(r)], beta) for j in range(r)]
    const = 2 * A.form(B.rho, beta) - A.form(beta, beta)
    kk = max(j for j in range(r) if coef[j] != 0)
    lam = list(xs)
    expr = R(qq(-const / coef[kk]))
    for j in range(r):
        if j != kk:
            expr = expr - xs[j] * qq(coef[j] / coef[kk])
    lam[kk] = expr
    V = Verma(g, lam, conv=lambda x: R(qq(x)))
    words, rows = V.singular_system(beta)
    ncols = len(words)
    S = Strat(R, deadline=deadline, max_nodes=max_nodes)
    S.run(rows)
    Heq = (coef, const)
    strata = []
    for eqs, conds, rank in S.branches:
        E = [Heq] + [linform_vec(q, r) for q in eqs]
        strata.append((Affine(E, r), ncols - rank, len(conds)))
    # stuck cases (a non-linear factor): components of {corank >= c}, c = 2, 3, from Singular
    extra = []
    nonlinear = []
    stuck_ok = True
    for ui, (eqs, conds, rank, urows) in enumerate(S.unresolved):
        node = Affine([Heq] + [linform_vec(q, r) for q in eqs], r)
        pr1 = singular_components(R, urows, ncols - rank - 1, conds, tag="u%d_c1" % ui)
        if pr1 is None or not any(len(P) == 0 for P in pr1):
            stuck_ok = False             # corank 0 somewhere on this case: contradicts S4(a)
        for c in (2, 3):
            kmax = ncols - rank - c          # rank of the residual <= kmax  <=>  corank >= c
            primes = singular_components(R, urows, kmax, conds, tag="u%d_c%d" % (ui, c))
            if primes is None:
                continue
            for P in primes:
                if any(totdeg(p) > 1 for p in P):
                    nonlinear.append((c, [str(p.as_expr()) for p in P]))
                    continue
                E = [Heq] + [linform_vec(q, r) for q in eqs] + [linform_vec(p, r) for p in P]
                extra.append((Affine(E, r), c))
    return {"ncols": ncols, "nrows": len(rows), "strata": strata, "unresolved": S.unresolved,
            "extra": extra, "nonlinear": nonlinear, "stuck_ok": stuck_ok, "Heq": Heq, "time": time.time() - t0, "nodes": S.nodes}


def maximal(affs):
    """maximal elements (under inclusion) of a list of Affine, without repetitions"""
    uniq = {}
    for a in affs:
        uniq.setdefault(a.key(), a)
    L = list(uniq.values())
    out = []
    for a in L:
        if not any(b is not a and b.contains(a) and b.key() != a.key() for b in L):
            out.append(a)
    return out


def summarize(res, B=None, beta=None):
    """verdict and the components of {dim >= 2}, {dim >= 3}; generic dims.

    For the stuck cases (`extra`, from Singular) the generic dimension on a component is computed at
    two random rational points of it (exact), if B and beta are given."""
    import random
    st = res["strata"]
    extra = res.get("extra", [])
    if res.get("nonlinear"):
        verdict = "UNRESOLVED(non-linear component)"
    elif any(c == 0 for _, c, _ in st) or not res.get("stuck_ok", True):
        verdict = "UNEXPECTED(corank 0 on H_beta)"
    elif all(c == 1 for _, c, _ in st) and not any(c >= 2 for _, c in extra):
        verdict = "HOLDS"
    else:
        verdict = "FAILS"
    if res["unresolved"] and verdict == "HOLDS":
        # stuck cases exist: corank 1 must hold there too (c = 1 gives the closure of the case itself)
        verdict = "HOLDS"
    comp2 = maximal([a for a, c, _ in st if c >= 2] + [a for a, c in extra if c >= 2])
    comp3 = maximal([a for a, c, _ in st if c >= 3] + [a for a, c in extra if c >= 3])
    gen = {}
    for a, c, _ in st:
        gen[a.key()] = c
    for Z in comp2 + comp3:
        if Z.key() not in gen and B is not None:
            ds = []
            for i in range(2):
                lam = Z.random_point(random.Random(7 + i))
                ds.append(len(PointData(B, lam, beta).sing))
            gen[Z.key()] = min(ds)
    return verdict, comp2, comp3, gen


# =================================================================================================
# computations at a rational weight
# =================================================================================================
class PointData:
    """Sing_beta(lam) for the Borel B at a rational lam, with the weight space basis"""

    def __init__(self, B, lam, beta):
        self.B = B
        self.g = B.g
        self.lam = [F(x) for x in lam]
        self.beta = tuple(beta)
        self.V = Verma(B.g, self.lam)
        self.words, rows = self.V.singular_system(self.beta)
        self.n = len(self.words)
        self.col = {w: i for i, w in enumerate(self.words)}
        rk, ker = rank_and_kernel(rows, self.n)
        self.sing = ker

    def coords(self, v):
        x = [F(0)] * self.n
        for w, c in v.items():
            x[self.col[w]] += c
        return x

    def N_span(self, a):
        """span of m f_alpha v (m PBW monomials of weight -(beta - alpha)); a = index of alpha"""
        g = self.g
        f = self.B.fidx[a]
        fv = self.V.act(f, self.V.hwv())
        target = tuple(-(b - x) for b, x in zip(self.beta, g.wt[a]))
        out = []
        for m in g.words_of_weight(target):
            v = self.V.apply_product([g.neg[i] for i in m], vec=fv)
            out.append(self.coords(v))
        return out

    def fM_span(self, a):
        """span of f_alpha m v (m PBW monomials of weight -(beta - alpha))"""
        g = self.g
        f = self.B.fidx[a]
        target = tuple(-(b - x) for b, x in zip(self.beta, g.wt[a]))
        out = []
        for m in g.words_of_weight(target):
            v = self.V.act(f, {m: F(1)})
            out.append(self.coords(v))
        return out

    def cap(self, span):
        return intersect(self.sing, span, self.n)


def sum_dim(spaces, n):
    vecs = [v for s in spaces for v in s]
    return rank_of(vecs, n)


# =================================================================================================
# formatting in the coordinates (Lambda, letter) / (kappa, letter)
# =================================================================================================
def ref_vectors(A):
    """the vectors x for which the components are written with (Lambda, x): the letters for osp, the
    simple roots of the starting (distinguished) Borel subalgebra otherwise"""
    if getattr(A, "refs", None):
        return A.refs
    if A.letters:
        return [nm for nm, _ in A.letters], [vec for _, vec in A.letters]
    B0 = A.borel(A.start)
    ws = B0.simple_weights()
    return ["a%d" % (i + 1) for i in range(len(ws))], ws


def aff_in_pairings(A, B, aff, shift=None):
    """the affine subspace `aff` of lambda-space for the Borel B, written as equations in the numbers
    P_x = (Lambda, x) (shift=None) or (kappa, x) = (Lambda - shift, x) (shift = beta)."""
    names, refs = ref_vectors(A)
    r = A.rank
    # P = M Lambda with M[i][j] = (ref_i, e_j)
    M = [[A.form(refs[i], [1 if k == j else 0 for k in range(r)]) for j in range(r)] for i in range(r)]
    # Lambda = M^{-1} P ; Minv[k] = M^{-1} e_k is column k of M^{-1}, so (M^{-1})_{ik} = Minv[k][i]
    Minv = []
    for k in range(r):
        e = [1 if q == k else 0 for q in range(r)]
        Minv.append(solve_square([list(row) for row in M], e))
    eqs = []
    for row in aff.rows:
        c = row[:r]
        d = row[r]
        # c . lambda + d = 0, lambda = Lambda - rho
        d2 = d - sum(ci * F(x) for ci, x in zip(c, B.rho))
        # c . Lambda = sum_i c_i sum_k Minv[k][i] P_k
        cp = [sum(c[i] * Minv[k][i] for i in range(r)) for k in range(r)]
        if shift is not None:
            # P_k = Q_k + (shift, ref_k)
            d2 = d2 + sum(cp[k] * A.form(shift, refs[k]) for k in range(r))
        eqs.append(cp + [d2])
    R, piv = rref(eqs, r + 1)
    sym = "L" if shift is None else "K"
    out = []
    for row in R:
        terms = []
        for k in range(r):
            if row[k] != 0:
                cf = row[k]
                s = ("+" if cf > 0 else "-")
                a = abs(cf)
                terms.append("%s%s(%s,%s)" % (s, "" if a == 1 else str(a) + "*", sym, names[k]))
        lhs = "".join(terms).lstrip("+")
        out.append("%s=%s" % (lhs, -row[r]))
    return out, all(row[r] == 0 for row in R)


def ortho_roots(A, B, Lam, beta):
    """isotropic odd positive roots (of B) orthogonal to Lambda, and those orthogonal to kappa"""
    kap = [x - y for x, y in zip(Lam, beta)]
    oL, oK = [], []
    for w in B.odd_positive():
        if not A.isotropic(w):
            continue
        if A.form(Lam, w) == 0:
            oL.append(w)
        if A.form(kap, w) == 0:
            oK.append(w)
    return oL, oK


def borel_class(A, B, Lam, beta):
    """Borel subalgebras reached from B by odd reflections at isotropic simple roots gamma with
    (Lambda, gamma) != 0 != (kappa, gamma)"""
    kap = [x - y for x, y in zip(Lam, beta)]
    seen = {B.key: B}
    order = [B]
    k = 0
    while k < len(order):
        C = order[k]
        k += 1
        for a in C.iso_simple:
            w = C.g.wt[a]
            if A.form(Lam, w) == 0 or A.form(kap, w) == 0:
                continue
            D = C.reflect(a)
            if D.key not in seen:
                seen[D.key] = D
                order.append(D)
    return order


def branch_data(A, C, Lam, beta):
    """for the Borel C and Lambda: dim Sing, and for each isotropic simple alpha with (Lambda, alpha) = 0
    dim(Sing cap N_alpha), dim S+; with (kappa, alpha) = 0: dim(Sing cap f_alpha M), dim S-."""
    lam = [x - y for x, y in zip(Lam, C.rho)]
    P = PointData(C, lam, beta)
    kap = [x - y for x, y in zip(Lam, beta)]
    plus, minus = [], []
    capsP, capsM = [], []
    for a in C.iso_simple:
        w = C.g.wt[a]
        if tuple(w) == tuple(beta):
            continue
        if A.form(Lam, w) == 0:
            cp = P.cap(P.N_span(a))
            plus.append((A.fmt(w), len(cp)))
            capsP.append(cp)
        if A.form(kap, w) == 0:
            cm = P.cap(P.fM_span(a))
            minus.append((A.fmt(w), len(cm)))
            capsM.append(cm)
    return {"dim": len(P.sing), "plus": plus, "Splus": sum_dim(capsP, P.n), "minus": minus,
            "Sminus": sum_dim(capsM, P.n), "wsdim": P.n}


# =================================================================================================
# fallback for the cases with a non-linear factor: minors of the small residual matrix, Singular
# =================================================================================================
SING_DIR = None


def _sing_poly(p):
    """a PolyElement in Singular syntax, with every coefficient in parentheses"""
    names = [str(g) for g in p.ring.gens]
    out = []
    for mon, c in p.terms():
        c = fr(c)
        cs = "(%d)" % c.numerator if c.denominator == 1 else "(%d/%d)" % (c.numerator, c.denominator)
        ms = [names[i] + ("^%d" % e if e > 1 else "") for i, e in enumerate(mon) if e > 0]
        out.append("*".join([cs] + ms))
    return "+".join(out) if out else "0"


def singular_components(R, rows, k, conds, tag="x"):
    """closure of {x : rank(rows(x)) <= k, all conds(x) != 0}: list of prime ideals (lists of
    PolyElements, Groebner bases) from Singular's minAssGTZ of the (k+1)-minors; the primes containing
    one of the conds are dropped.  None if a minor ideal is the unit ideal (no point)."""
    import subprocess
    import os
    cols = sorted({c for r in rows for c in r})
    nr, nc = len(rows), len(cols)
    names = [str(g) for g in R.gens]
    d = SING_DIR or os.environ.get("OSV_SING_DIR") or os.path.join(os.getcwd(), "sing")
    os.makedirs(d, exist_ok=True)
    fn = os.path.join(d, "%s_%d.sing" % (tag, os.getpid()))
    lines = ['LIB "primdec.lib";', "ring r = 0, (%s), dp;" % ",".join(names), "option(redSB);"]
    ent = []
    for row in rows:
        for c in cols:
            ent.append(_sing_poly(row[c]) if c in row else "0")
    lines.append("matrix M[%d][%d] = %s;" % (nr, nc, ",".join(ent)))
    if k + 1 > min(nr, nc):
        lines.append("ideal I = 0;")
    elif k < 0:
        lines.append("ideal I = 1;")
    else:
        lines.append("ideal I = minor(M, %d);" % (k + 1))
    cp = "1"
    for q in conds:
        cp += "*(" + _sing_poly(q) + ")"
    lines.append("poly cp = %s;" % cp)
    lines += ["I = std(I);",
              'if (size(I) == 1 and deg(I[1]) == 0) { print("UNIT"); quit; }',
              "list L = minAssGTZ(I);",
              "int i; int j;",
              "for (i = 1; i <= size(L); i++) {",
              "  ideal G = std(L[i]);",
              "  if (reduce(cp, G) != 0) {",
              '    print("PRIME");',
              "    for (j = 1; j <= size(G); j++) { print(G[j]); }",
              "  }",
              "  kill G;",
              "}",
              'print("END");', "quit;"]
    open(fn, "w").write("\n".join(lines) + "\n")
    out = subprocess.run(["Singular", "-q", fn], capture_output=True, text=True, timeout=36000).stdout
    os.remove(fn)
    if "UNIT" in out:
        return None
    assert "END" in out, out[-2000:]
    primes = []
    cur = None
    from sympy import sympify
    for line in out.splitlines():
        line = line.strip()
        if line == "PRIME":
            cur = []
            primes.append(cur)
        elif line == "END":
            break
        elif line and cur is not None:
            if line == "0":
                continue
            cur.append(R(sympify(line.replace("^", "**"), locals={n: s for n, s in zip(names, [__import__("sympy").Symbol(x) for x in names])})))
    return primes


# =================================================================================================
# transport of singular vectors along the class (Lemma S4): branch vectors of all Borel subalgebras of
# the class, inside the one module M_b(lambda)
# =================================================================================================
def borel_class_tree(A, B, Lam, beta):
    """as borel_class, with the reflection path from B: {key: [(Borel, alpha index in it), ...]}"""
    kap = [x - y for x, y in zip(Lam, beta)]
    paths = {B.key: []}
    order = [B]
    k = 0
    while k < len(order):
        C = order[k]
        k += 1
        for a in C.iso_simple:
            w = C.g.wt[a]
            if A.form(Lam, w) == 0 or A.form(kap, w) == 0:
                continue
            D = C.reflect(a)
            if D.key not in paths:
                paths[D.key] = paths[C.key] + [(C, a)]
                order.append(D)
    return order, paths


def transport_back(A, path, D, Lam, vecs):
    """vectors (dicts word -> coefficient) of M_D(Lambda - rho_D) that are D-singular of weight
    lambda_D - beta  ->  b-singular vectors of M_b(Lambda - rho_b) of weight lambda_b - beta, b = path start:
    y -> e_alpha theta(y), theta(m v') = m f_alpha v (Lemma S4), step by step back along the path."""
    cur = D
    for C, a in reversed(path):
        lam = [x - y for x, y in zip(Lam, C.rho)]
        V = Verma(C.g, lam)
        fv = V.act(C.fidx[a], V.hwv())
        new = []
        for y in vecs:
            out = {}
            for m, c in y.items():
                z = V.apply_product([cur.g.neg[j] for j in m], vec=fv)
                for w, x in z.items():
                    out[w] = out.get(w, 0) + c * x
            out = {w: x for w, x in out.items() if x != 0}
            new.append(V.act(a, out))
        vecs = new
        cur = C
    return vecs


def class_branch_spaces(A, B, Lam, beta):
    """inside Sing^b_beta(lambda) (b = B): the sum over the class of the transported spaces
    Sing cap N_alpha and Sing cap f_alpha M.

    Isotropic simple roots alpha: N_alpha if (Lambda, alpha) = 0, f_alpha M if (kappa, alpha) = 0 (Question Q).
    Extended (all other simple roots, odd non-isotropic and even): N_alpha if f_alpha v is singular, i.e.
    (lambda_D, alpha) = 0; f_alpha M if f_alpha y is singular for singular y of weight lambda_D - beta + alpha,
    i.e. (lambda_D - beta + alpha, alpha) = 0.
    Returns dims (Sing, S+class, S-class, S class, and with the extended roots) and the contributions."""
    order, paths = borel_class_tree(A, B, Lam, beta)
    kap = [x - y for x, y in zip(Lam, beta)]
    P0 = PointData(B, [x - y for x, y in zip(Lam, B.rho)], beta)
    plus, minus, plusX, minusX = [], [], [], []
    for D in order:
        lamD = [x - y for x, y in zip(Lam, D.rho)]
        P = PointData(D, lamD, beta)
        for a in D.simple:
            w = D.g.wt[a]
            if tuple(w) == tuple(beta):
                continue
            iso = A.isotropic(w)
            if iso:
                cP, cM = A.form(Lam, w) == 0, A.form(kap, w) == 0
            else:
                cP = A.form(lamD, w) == 0
                cM = A.form([x - y + z for x, y, z in zip(lamD, beta, w)], w) == 0
            for side, ok, span in (("+", cP, P.N_span), ("-", cM, P.fM_span)):
                if not ok:
                    continue
                cap = P.cap(span(a))
                vecs = [{P.words[i]: x for i, x in enumerate(v) if x != 0} for v in cap]
                tv = transport_back(A, paths[D.key], D, Lam, vecs)
                cv = [P0.coords(v) for v in tv]
                assert rank_of(P0.sing + cv, P0.n) == len(P0.sing), "transported vector not singular"
                tgt = (plus if side == "+" else minus) if iso else (plusX if side == "+" else minusX)
                kind = "" if iso else ("odd-noniso" if D.g.par[a] else "even")
                tgt.append((D.label, A.fmt(w) + ("" if iso else "[" + kind + "]"), cv))
    n = P0.n
    rk = lambda L: rank_of([v for _, _, cv in L for v in cv], n)  # noqa: E731
    return {"dim": len(P0.sing), "SplusClass": rk(plus), "SminusClass": rk(minus), "Sclass": rk(plus + minus),
            "SallClass": rk(plus + minus + plusX + minusX), "nclass": len(order),
            "plus": [(l, w, rank_of(cv, n)) for l, w, cv in plus],
            "minus": [(l, w, rank_of(cv, n)) for l, w, cv in minus],
            "plusX": [(l, w, rank_of(cv, n)) for l, w, cv in plusX],
            "minusX": [(l, w, rank_of(cv, n)) for l, w, cv in minusX]}
