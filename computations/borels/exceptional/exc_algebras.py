"""Exact constructions of the exceptional basic Lie superalgebras D(2,1;alpha), G(3), F(4).

Everything is over Q (fractions.Fraction).  Nothing about roots, structure constants, the invariant
form or rho is entered by hand: it is computed from the matrices below and then verified.

Uniform construction
--------------------
The even part is  a + sl_2  acting on the odd part  U = W (x) C^2 :

    D(2,1;alpha):  a = sl_2 + sl_2   on  W = C^2 (x) C^2
    G(3)        :  a = G_2           on  W = C^7      (stabiliser of a generic 3-vector, solved)
    F(4)        :  a = so(7)         on  W = spin, 8-dimensional (Clifford algebra on Lambda(C^3))

* omega : the a+sl_2-invariant bilinear form on U.  It is SOLVED from the invariance equations
  (the solution space is checked to be a line) and is checked to be skew.
* For every simple factor s of the even part, mu_s : U x U -> factor s is the moment map
      tr_U(mu_s(u, v) Z) = omega(Z u, v)      for Z in the factor s
  (dual bases for the trace form of U, computed by inverting the Gram matrix).
* The odd-odd bracket is  [u, v] = sum_s c_s mu_s(u, v).  Only the Jacobi identity for three odd
  elements constrains the c_s; that linear system is SOLVED (it is not guessed):
  a line for G(3) and F(4), the plane c_1 + c_2 + c_3 = 0 for D(2,1;alpha).
* Invariant form:  (X, Y) = tr_U(X Y) / c_s on the factor s,  (u, v) = omega(u, v) on U.

The triangular decomposition is the distinguished one: a root is positive when
N * (its sl_2 coordinate) + (a height functional of a) > 0 with N large; the degree (coefficient of
the odd simple root) is the eigenvalue of the Cartan element of the sl_2 factor.

The resulting object is a subclass of `superpbw.LieSuperalgebra` whose brackets are read from the
table of structure constants, so that `superpbw.Verma` can be used unchanged.
"""
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "lean" / "scripts"))
from superpbw import LieSuperalgebra, mat_mul, mat_add, solve_in_span, rank_and_kernel  # noqa: E402


# ------------------------------------------------------------------------------------------------
# small exact linear algebra
# ------------------------------------------------------------------------------------------------
def inverse(M):
    n = len(M)
    A = [[F(x) for x in row] + [F(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next((i for i in range(c, n) if A[i][c] != 0), None)
        if p is None:
            raise ValueError("singular matrix")
        A[c], A[p] = A[p], A[c]
        inv = 1 / A[c][c]
        A[c] = [x * inv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return [row[n:] for row in A]


def nullspace(rows, ncols):
    """Kernel basis of a system given as a list of sparse rows {column: value}."""
    return rank_and_kernel(rows, ncols)[1]


def rank(rows, ncols):
    return rank_and_kernel(rows, ncols)[0]


def ident(n):
    return {(i, i): F(1) for i in range(n)}


def kron(A, B, dB):
    return {(i * dB + k, j * dB + l): a * b for (i, j), a in A.items() for (k, l), b in B.items()}


def comm(A, B):
    return mat_add(mat_mul(A, B), mat_mul(B, A), -1)


def trace_prod(A, B):
    return sum((a * B.get((j, i), 0) for (i, j), a in A.items()), F(0))


E2 = {(0, 1): F(1)}
F2 = {(1, 0): F(1)}
H2 = {(0, 0): F(1), (1, 1): F(-1)}


# ------------------------------------------------------------------------------------------------
# the even algebras a acting on W
# ------------------------------------------------------------------------------------------------
def a_sl2sl2():
    """sl_2 + sl_2 on C^2 (x) C^2.  Returns (dW, cartan, roots, number of simple factors, ht, info)."""
    I2 = ident(2)
    cart = [("h2", kron(H2, I2, 2), 0), ("h3", kron(I2, H2, 2), 1)]
    roots = [("e2", kron(E2, I2, 2), 0), ("f2", kron(F2, I2, 2), 0),
             ("e3", kron(I2, E2, 2), 1), ("f3", kron(I2, F2, 2), 1)]
    return 4, cart, roots, 2, (1, 1), {}


def a_g2(a=1, b=1):
    """G_2 on C^7 as the stabiliser in gl_7 of the 3-vector
        phi = e_0 ^ (e_1 ^ e_-1 + e_2 ^ e_-2 + e_3 ^ e_-3) + a e_1 ^ e_2 ^ e_3 + b e_-1 ^ e_-2 ^ e_-3.
    Basis positions: 0,1,2 = e_1,e_2,e_3; 3,4,5 = e_-1,e_-2,e_-3; 6 = e_0.
    The stabiliser is solved weight by weight for the torus diag(t1,t2,t3,-t1,-t2,-t3,0), t1+t2+t3=0.
    """
    phi = {}

    def add(i, j, k, c):
        idx = [i, j, k]
        sign = 1
        for x in range(3):                      # bubble sort, tracking the sign
            for y in range(2 - x):
                if idx[y] > idx[y + 1]:
                    idx[y], idx[y + 1] = idx[y + 1], idx[y]
                    sign = -sign
        if len(set(idx)) < 3:
            return
        t = tuple(idx)
        phi[t] = phi.get(t, 0) + sign * F(c)
        if phi[t] == 0:
            del phi[t]
    for i in range(3):
        add(6, i, i + 3, 1)
    add(0, 1, 2, a)
    add(3, 4, 5, b)
    H1 = {(i, i): F(x) for i, x in enumerate([1, -1, 0, -1, 1, 0, 0]) if x}
    Hb = {(i, i): F(x) for i, x in enumerate([0, 1, -1, 0, -1, 1, 0]) if x}
    wts = [(1, 0), (-1, 1), (0, -1), (-1, 0), (1, -1), (0, 1), (0, 0)]

    def act_unit(p, q):
        """E_pq . phi  as {sorted triple: value};  E_pq sends e_q to e_p."""
        out = {}
        for t, c in phi.items():
            for pos in range(3):
                if t[pos] == q:
                    idx = list(t)
                    idx[pos] = p
                    if len(set(idx)) < 3:
                        continue
                    sign = 1
                    for x in range(3):
                        for y in range(2 - x):
                            if idx[y] > idx[y + 1]:
                                idx[y], idx[y + 1] = idx[y + 1], idx[y]
                                sign = -sign
                    tt = tuple(idx)
                    out[tt] = out.get(tt, 0) + sign * c
        return {k: v for k, v in out.items() if v != 0}

    byw = {}
    for p in range(7):
        for q in range(7):
            w = tuple(x - y for x, y in zip(wts[p], wts[q]))
            byw.setdefault(w, []).append((p, q))
    roots = []
    total = 0
    dims = {}
    for w in sorted(byw):
        units = byw[w]
        eqs = {}
        for col, (p, q) in enumerate(units):
            for t, c in act_unit(p, q).items():
                eqs.setdefault(t, {})[col] = c
        ker = nullspace(list(eqs.values()), len(units))
        dims[w] = len(ker)
        total += len(ker)
        if w == (0, 0):
            # the weight-zero part of the stabiliser must be the torus spanned by H1, Hb
            assert len(ker) == 2, "torus of the stabiliser is not 2-dimensional"
            for H in (H1, Hb):
                v = [H.get(u, F(0)) for u in units]
                rows = [{c: x for c, x in enumerate(k) if x != 0} for k in ker]
                rows.append({c: x for c, x in enumerate(v) if x != 0})
                assert rank_and_kernel(rows, len(units))[0] == 2
            continue
        assert len(ker) <= 1, "root space of dimension > 1"
        if ker:
            v = ker[0]
            lead = next(x for x in v if x != 0)
            mat = {units[c]: x / lead for c, x in enumerate(v) if x != 0}
            roots.append(("g2%s" % (w,), mat, 0))
    info = {"3-vector": dict(phi), "stabiliser dimension": total}
    assert total == 14, "the stabiliser of the 3-vector has dimension %d, not 14" % total
    cart = [("H1", H1, 0), ("H2", Hb, 0)]
    return 7, cart, roots, 1, (3, 5), info


def a_so7():
    """so(7) on the spin module Lambda(C^3) (basis: subsets of {1,2,3} as bitmasks 0..7).

    gamma(e_i) = e_i ^ . ,  gamma(e_-i) = contraction with e_i,  gamma(e_0) = (-1)^degree, so that
    gamma(u) gamma(v) + gamma(v) gamma(u) = B(u, v) with B(e_i, e_-i) = 1, B(e_0, e_0) = 2.
    so(7) is spanned by the commutators [gamma(u), gamma(v)].
    """
    def pc(x):
        return bin(x).count("1")

    def create(i):
        return {(I | (1 << i), I): F((-1) ** pc(I & ((1 << i) - 1))) for I in range(8) if not I >> i & 1}

    def annih(i):
        return {(I & ~(1 << i), I): F((-1) ** pc(I & ((1 << i) - 1))) for I in range(8) if I >> i & 1}
    gam = {}
    for i in range(3):
        gam[i + 1] = create(i)
        gam[-(i + 1)] = annih(i)
    gam[0] = {(I, I): F((-1) ** pc(I)) for I in range(8)}

    def Bf(u, v):
        if u == 0 and v == 0:
            return 2
        return 1 if (u == -v and u != 0) else 0
    I8 = ident(8)
    for u in gam:
        for v in gam:
            anti = mat_add(mat_mul(gam[u], gam[v]), mat_mul(gam[v], gam[u]))
            expect = {k: x * Bf(u, v) for k, x in I8.items()} if Bf(u, v) else {}
            assert anti == expect, "Clifford relation fails"
    cart = [("H%d" % i, comm(gam[i], gam[-i]), 0) for i in (1, 2, 3)]
    labels = [1, 2, 3, -1, -2, -3, 0]
    roots = []
    for x in range(7):
        for y in range(x + 1, 7):
            u, v = labels[x], labels[y]
            if u == -v:
                continue
            roots.append(("so7[%d,%d]" % (u, v), mat_mul(gam[u], gam[v]), 0))
    assert len(roots) == 18
    return 8, cart, roots, 1, (3, 2, 1), {}


# ------------------------------------------------------------------------------------------------
# the superalgebra
# ------------------------------------------------------------------------------------------------
class SCAlgebra(LieSuperalgebra):
    """A LieSuperalgebra whose brackets come from a table of structure constants."""

    def bracket(self, a, b):
        return self._br[(a, b)]

    def simple_coords(self, w):
        """Coordinates of a weight of the root lattice in the basis of simple roots."""
        r = self.rank
        return [sum((F(w[j]) * self.Sinv[j][i] for j in range(r)), F(0)) for i in range(r)]

    def _feasible(self, w):
        # w should be minus a sum of positive roots
        return all(c <= 0 for c in self.simple_coords(w))

    def pair(self, u, v):
        """The form on weights (dual of the invariant form on the Cartan subalgebra)."""
        r = self.rank
        return sum((F(u[i]) * self.Ginv[i][j] * F(v[j]) for i in range(r) for j in range(r)), F(0))

    def form(self, a, b):
        """The invariant form on basis elements."""
        return self._form.get((a, b), F(0))


def build_super(name, adata, cvec=None, log=print, pbw="odd-first", ht_override=None):
    dW, a_cart, a_roots, nfa, ht_a, info = adata
    dU = 2 * dW
    IW, I2 = ident(dW), ident(2)
    cart = [(nm, kron(M, I2, 2), fac) for nm, M, fac in a_cart] + [("hd", kron(IW, H2, 2), nfa)]
    evr = ([(nm, kron(M, I2, 2), fac) for nm, M, fac in a_roots]
           + [("Ed", kron(IW, E2, 2), nfa), ("Fd", kron(IW, F2, 2), nfa)])
    r = len(cart)
    nf = nfa + 1
    for nm, M, _ in cart:
        assert all(i == j for (i, j) in M), "Cartan element %s is not diagonal" % nm

    def as_int(x):
        x = F(x)
        assert x.denominator == 1
        return int(x)
    uwt = [tuple(as_int(M.get((i, i), 0)) for _, M, _ in cart) for i in range(dU)]
    assert len(set(uwt)) == dU, "a weight of U has multiplicity > 1"
    ewt = []
    for nm, M, _ in evr:
        w = []
        for _, H, _ in cart:
            ev = {H.get((i, i), 0) - H.get((j, j), 0) for (i, j) in M}
            assert len(ev) == 1, "%s is not a weight vector" % nm
            w.append(as_int(ev.pop()))
        ewt.append(tuple(w))
    assert len(set(ewt)) == len(ewt) and all(any(w) for w in ewt), "even root spaces are not lines"
    zero = (0,) * r
    emat = [M for _, M, _ in cart] + [M for _, M, _ in evr]
    efac = [f for _, _, f in cart] + [f for _, _, f in evr]
    ewts = [zero] * r + ewt
    ne = len(emat)
    br = {}
    # ---- even-even: matrix commutators on U, decomposed in the basis --------------------------
    byw = {}
    for a in range(ne):
        byw.setdefault(ewts[a], []).append(a)
    for a in range(ne):
        for b in range(ne):
            C = comm(emat[a], emat[b])
            if not C:
                br[(a, b)] = {}
                continue
            w = tuple(x + y for x, y in zip(ewts[a], ewts[b]))
            cands = byw.get(w)
            assert cands, "the even part is not closed under the bracket"
            xs = solve_in_span(C, [emat[c] for c in cands])      # raises if not in the span
            br[(a, b)] = {c: x for c, x in zip(cands, xs) if x != 0}
    # ---- even-odd: the module structure ---------------------------------------------------------
    cols = []
    for a in range(ne):
        bc = {}
        for (m, i), x in emat[a].items():
            bc.setdefault(i, []).append((m, x))
        cols.append(bc)
    for a in range(ne):
        for j in range(dU):
            d = {ne + m: x for m, x in cols[a].get(j, ())}
            br[(a, ne + j)] = d
            br[(ne + j, a)] = {k: -x for k, x in d.items()}
    # ---- omega: solve the invariance equations -------------------------------------------------
    pairs = [(i, j) for i in range(dU) for j in range(dU)
             if all(x + y == 0 for x, y in zip(uwt[i], uwt[j]))]
    col = {p: k for k, p in enumerate(pairs)}
    rows = set()
    for a in range(r, ne):
        for i in range(dU):
            for j in range(dU):
                row = {}
                for m, x in cols[a].get(i, ()):
                    if (m, j) in col:
                        row[col[(m, j)]] = row.get(col[(m, j)], 0) + x
                for m, x in cols[a].get(j, ()):
                    if (i, m) in col:
                        row[col[(i, m)]] = row.get(col[(i, m)], 0) + x
                row = tuple(sorted((c, x) for c, x in row.items() if x != 0))
                if row:
                    rows.add(row)
    ker = nullspace([dict(rw) for rw in sorted(rows)], len(pairs))
    assert len(ker) == 1, "the space of invariant bilinear forms on U has dimension %d" % len(ker)
    lead = next(x for x in ker[0] if x != 0)
    omega = {p: ker[0][k] / lead for p, k in col.items() if ker[0][k] != 0}
    assert all(omega.get((j, i), 0) == -x for (i, j), x in omega.items()), "omega is not skew"
    assert len(omega) == dU, "omega is degenerate"
    # ---- moment maps -----------------------------------------------------------------------------
    fac_idx = [[a for a in range(ne) if efac[a] == s] for s in range(nf)]
    Tinv = []
    for s in range(nf):
        idx = fac_idx[s]
        T = [[trace_prod(emat[a], emat[b]) for b in idx] for a in idx]
        Tinv.append(inverse(T))                                   # raises if degenerate

    def mu(s, i, j):
        idx = fac_idx[s]
        coef = [sum((x * omega.get((m, j), 0) for m, x in cols[a].get(i, ())), F(0)) for a in idx]
        out = {}
        for k, ck in enumerate(coef):
            if ck == 0:
                continue
            for l, t in enumerate(Tinv[s][k]):
                if t != 0:
                    out[idx[l]] = out.get(idx[l], 0) + ck * t
        return {a: x for a, x in out.items() if x != 0}
    MU = [[[mu(s, i, j) for j in range(dU)] for i in range(dU)] for s in range(nf)]
    for s in range(nf):
        for i in range(dU):
            for j in range(dU):
                assert MU[s][i][j] == MU[s][j][i], "moment map is not symmetric"

    def act_on(elt, k):
        """(sum_a elt[a] X_a) . u_k as {m: value}."""
        out = {}
        for a, x in elt.items():
            for m, y in cols[a].get(k, ()):
                out[m] = out.get(m, 0) + x * y
        return out
    # ---- the Jacobi identity for three odd elements: a linear system in the c_s ------------------
    jrows = set()
    for i in range(dU):
        for j in range(i, dU):
            for k in range(j, dU):
                comp = {}
                for s in range(nf):
                    tot = {}
                    for (x, y, z) in ((i, j, k), (j, k, i), (k, i, j)):
                        for m, v in act_on(MU[s][x][y], z).items():
                            tot[m] = tot.get(m, 0) + v
                    for m, v in tot.items():
                        if v != 0:
                            comp.setdefault(m, {})[s] = v
                for m, row in comp.items():
                    jrows.add(tuple(sorted(row.items())))
    cker = nullspace([dict(rw) for rw in sorted(jrows)], nf)
    if cvec is None:
        assert len(cker) == 1, "Jacobi leaves a %d-dimensional space of constants" % len(cker)
        c = [x / cker[0][0] for x in cker[0]]
    else:
        c = [F(x) for x in cvec]
        for rw in jrows:
            assert sum(c[s] * v for s, v in rw) == 0, "the given constants violate the Jacobi identity"
    assert all(x != 0 for x in c), "a constant c_s vanishes"
    # ---- odd-odd bracket ---------------------------------------------------------------------------
    for i in range(dU):
        for j in range(dU):
            d = {}
            for s in range(nf):
                for a, x in MU[s][i][j].items():
                    d[a] = d.get(a, 0) + c[s] * x
            br[(ne + i, ne + j)] = {a: x for a, x in d.items() if x != 0}
    # ---- the triangular decomposition ---------------------------------------------------------------
    allw = ewt + uwt
    N = 1 + max(abs(sum(h * x for h, x in zip(ht_a, w[:-1]))) for w in allw)
    ht_vec = tuple(ht_a) + (N,)
    if ht_override is not None:
        # another positive system (same algebra): the caller must then use pbw="default" and
        # recompute the grading data (g0pos, rho0, deg), which below assume the grading by w[-1]
        assert pbw != "odd-first"
        ht_vec = tuple(ht_override)

    def is_positive(w):
        v = sum(h * x for h, x in zip(ht_vec, w))
        assert v != 0, "the height functional vanishes on a root"
        return v > 0

    def neg_key(nm, w):
        # PBW order: g_{-1} (odd) first, then g_{-2}, then the negative root vectors of g_0
        block = {-1: 0, -2: 1, 0: 2}[w[-1]]
        return (block, -sum(h * x for h, x in zip(ht_vec, w)), w)
    roots = ([(nm, M, 0, w) for (nm, M, _), w in zip(evr, ewt)]
             + [("u%s" % (uwt[i],), None, 1, uwt[i]) for i in range(dU)])
    # pbw = "default": the order of superpbw (by sum of |coordinates|), used as a robustness check
    g = SCAlgebra(name, None, [(nm, M) for nm, M, _ in cart], roots, is_positive,
                  neg_key if pbw == "odd-first" else None)
    g._br = br
    g.ht_vec = ht_vec
    g.ne, g.dU, g.nf, g.c = ne, dU, nf, c
    g.c_solution_space = cker
    g.efac = efac
    g.omega = omega
    g.info = info
    g.emat = emat
    # ---- invariant form ---------------------------------------------------------------------------
    form = {}
    for a in range(ne):
        for b in range(ne):
            if efac[a] == efac[b]:
                t = trace_prod(emat[a], emat[b])
                if t != 0:
                    form[(a, b)] = t / c[efac[a]]
    for (i, j), x in omega.items():
        form[(ne + i, ne + j)] = x
    g._form = form
    # ---- simple roots, coordinates, form on weights, rho ---------------------------------------------
    simple = g.simple_roots()
    simple.sort(key=lambda a: (1 - g.par[a], sum(h * x for h, x in zip(ht_vec, g.wt[a]))))
    g.simple = simple
    assert len(simple) == r, "the number of simple roots is not the rank"
    S = [[F(x) for x in g.wt[a]] for a in simple]
    g.Sinv = inverse(S)
    G = [[g.form(i, j) for j in range(r)] for i in range(r)]
    g.Gram_h = G
    g.Ginv = inverse(G)
    g.minus = {}
    for a in range(r, g.dim):
        (b,) = g.byweight[tuple(-x for x in g.wt[a])]
        g.minus[a] = b
    g.deg = lambda w: w[-1]
    half = F(1, 2)
    g.rho = [sum(((half if g.par[a] == 0 else -half) * g.wt[a][i] for a in g.pos), F(0)) for i in range(r)]
    g.g0pos = [a for a in g.pos if g.wt[a][-1] == 0]
    g.g0neg = [g.minus[a] for a in g.g0pos]
    g.rho0 = [sum((half * g.wt[a][i] for a in g.g0pos), F(0)) for i in range(r)]
    g.simple_even = [a for a in simple if g.par[a] == 0]
    g.simple_odd = [a for a in simple if g.par[a] == 1]
    g.odd_pos = [a for a in g.pos if g.par[a] == 1]
    return g


# ------------------------------------------------------------------------------------------------
# verification of an algebra (independent of how it was built: only the table is used)
# ------------------------------------------------------------------------------------------------
def br_vec(g, a, v):
    out = {}
    for b, cb in v.items():
        for c, cc in g.bracket(a, b).items():
            out[c] = out.get(c, 0) + cb * cc
    return {k: x for k, x in out.items() if x != 0}


def vec_br(g, v, b):
    out = {}
    for a, ca in v.items():
        for c, cc in g.bracket(a, b).items():
            out[c] = out.get(c, 0) + ca * cc
    return {k: x for k, x in out.items() if x != 0}


def check_super_antisymmetry(g):
    bad = 0
    for a in range(g.dim):
        for b in range(g.dim):
            s = -1 if (g.par[a] and g.par[b]) else 1
            ab, ba = g.bracket(a, b), g.bracket(b, a)
            if {k: -s * x for k, x in ba.items()} != ab:
                bad += 1
            for cidx in ab:                                   # parity and weight of the bracket
                if g.par[cidx] != (g.par[a] + g.par[b]) % 2:
                    bad += 1
                if g.wt[cidx] != tuple(x + y for x, y in zip(g.wt[a], g.wt[b])):
                    bad += 1
    return bad


def check_jacobi_cyclic(g):
    """(-1)^{|a||c|}[a,[b,c]] + (-1)^{|b||a|}[b,[c,a]] + (-1)^{|c||b|}[c,[a,b]] = 0 on all basis triples.
    Returns the number of failing triples."""
    bad = 0
    p = g.par
    n = g.dim
    for a in range(n):
        for b in range(n):
            for c in range(n):
                tot = {}
                for (x, y, z) in ((a, b, c), (b, c, a), (c, a, b)):
                    s = -1 if (p[x] and p[z]) else 1
                    for k, v in br_vec(g, x, g.bracket(y, z)).items():
                        tot[k] = tot.get(k, 0) + s * v
                if any(v != 0 for v in tot.values()):
                    bad += 1
    return bad


def check_form(g):
    """Returns a dict of defects of the invariant form (all zero / full rank expected)."""
    n = g.dim
    res = {"not supersymmetric": 0, "not even": 0, "not invariant": 0}
    for a in range(n):
        for b in range(n):
            s = -1 if (g.par[a] and g.par[b]) else 1
            if g.form(a, b) != s * g.form(b, a):
                res["not supersymmetric"] += 1
            if g.form(a, b) != 0 and g.par[a] != g.par[b]:
                res["not even"] += 1
    for a in range(n):
        for b in range(n):
            ab = g.bracket(a, b)
            for c in range(n):
                lhs = sum((x * g.form(k, c) for k, x in ab.items()), F(0))
                rhs = sum((x * g.form(a, k) for k, x in g.bracket(b, c).items()), F(0))
                if lhs != rhs:
                    res["not invariant"] += 1
    rows = [{b: g.form(a, b) for b in range(n) if g.form(a, b) != 0} for a in range(n)]
    res["rank of the Gram matrix"] = rank(rows, n)
    return res


def ideal_dim(g, a):
    """Dimension of the ideal generated by the basis element a."""
    n = g.dim
    span = []          # reduced rows (lists), with pivots

    def reduce(v):
        v = list(v)
        for piv, row in span:
            if v[piv] != 0:
                f = v[piv]
                v = [x - f * y for x, y in zip(v, row)]
        return v

    def add(v):
        v = reduce(v)
        piv = next((i for i, x in enumerate(v) if x != 0), None)
        if piv is None:
            return False
        inv = 1 / v[piv]
        v = [x * inv for x in v]
        span.append((piv, v))
        return True
    start = [F(0)] * n
    start[a] = F(1)
    queue = [start]
    add(start)
    while queue:
        v = queue.pop()
        vd = {i: x for i, x in enumerate(v) if x != 0}
        for b in range(n):
            w = br_vec(g, b, vd)
            if not w:
                continue
            wl = [w.get(i, F(0)) for i in range(n)]
            if add(wl):
                queue.append(wl)
    return len(span)


def cartan_matrix(g):
    """a_ij = alpha_j(h_i), h_i = [e_i, f_i] rescaled: a_ii = 2 if non-zero, else the first non-zero
    entry of the row is 1."""
    r = g.rank
    A = []
    for a in g.simple:
        h = g.bracket(a, g.minus[a])
        assert all(k < r for k in h) and h, "[e_i, f_i] is not a non-zero Cartan element"
        row = [sum((x * g.wt[b][k] for k, x in h.items()), F(0)) for b in g.simple]
        i = g.simple.index(a)
        if row[i] != 0:
            row = [2 * x / row[i] for x in row]
        else:
            lead = next(x for x in row if x != 0)
            row = [x / lead for x in row]
        A.append(row)
    return A


def describe(g, log=print):
    r = g.rank
    log("  dimension %d = %d even + %d odd; rank %d" % (g.dim, sum(1 for p in g.par if p == 0), sum(g.par), r))
    log("  constants c_s (odd-odd bracket = sum_s c_s mu_s): %s" % [str(x) for x in g.c])
    log("  solution space of the odd Jacobi system: dimension %d, basis %s"
        % (len(g.c_solution_space), [[str(x) for x in v] for v in g.c_solution_space]))
    log("  height functional (positive roots are the roots where it is > 0): %s" % (g.ht_vec,))
    log("  simple roots (odd first), as eigenvalues of the Cartan basis:")
    for a in g.simple:
        log("     %-6s %s  parity %d  (alpha, alpha) = %s" % (g.names[a], g.wt[a], g.par[a], g.pair(g.wt[a], g.wt[a])))
    log("  number of odd simple roots: %d" % len(g.simple_odd))
    for row in cartan_matrix(g):
        log("     Cartan matrix row: %s" % [str(x) for x in row])
    dims = {}
    for a in range(r, g.dim):
        d = g.simple_coords(g.wt[a])[0]
        assert d == g.wt[a][-1], "degree is not the sl_2 coordinate"
        dims[int(d)] = dims.get(int(d), 0) + 1
    dims[0] += r
    log("  grading by the coefficient of the odd simple root: dimensions %s" % dict(sorted(dims.items())))
    par_by_deg = {}
    for a in range(r, g.dim):
        par_by_deg.setdefault(g.wt[a][-1], set()).add(g.par[a])
    log("  parities by degree: %s" % {k: sorted(v) for k, v in sorted(par_by_deg.items())})
    log("  rho  = %s" % [str(x) for x in g.rho])
    log("  rho0 = %s" % [str(x) for x in g.rho0])
    log("  form on weights (inverse Gram matrix of the Cartan basis): %s" % [[str(x) for x in row] for row in g.Ginv])
    log("  odd positive roots (coordinates in simple roots; (beta,beta); 2(rho,beta)):")
    for a in g.odd_pos:
        w = g.wt[a]
        log("     %s = %s   (b,b) = %s   2(rho,b) = %s   2b a root: %s"
            % (w, [str(x) for x in g.simple_coords(w)], g.pair(w, w), 2 * g.pair(g.rho, w),
               tuple(2 * x for x in w) in g.byweight))
    return dims


def D21(alpha, log=print, pbw="odd-first"):
    """D(2,1;alpha): c = (1, alpha, -(1+alpha)) on (sl_2 of eps_2, sl_2 of eps_3, sl_2 of eps_1)."""
    alpha = F(alpha)
    g = build_super("D(2,1;%s)" % alpha, a_sl2sl2(), cvec=(1, alpha, -(1 + alpha)), log=log, pbw=pbw)
    g.alpha = alpha
    return g


def G3(log=print, pbw="odd-first"):
    return build_super("G(3)", a_g2(), log=log, pbw=pbw)


def F4(log=print, pbw="odd-first", ht_override=None):
    return build_super("F(4)", a_so7(), log=log, pbw=pbw, ht_override=ht_override)
