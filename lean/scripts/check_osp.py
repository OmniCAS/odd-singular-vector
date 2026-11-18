#!/usr/bin/env python3
"""Numerical test of `OddSingularVector/Defs/OSP.lean` and of the statements about osp.  NOT a proof.

The definitions of `Defs/OSP.lean` are transcribed one by one (same names, same conventions) for
osp(2M|2N) (`odd = False`) and osp(2M+1|2N) (`odd = True`):

  * the matrices `mat` of the generators T, P, Q, Rp, Rm and their parities `gpar`;
  * the positive generators `IsPos`, the weight coordinates (the generators T a a);
  * the element `SO` of Proposition 9 and the atypicality conditions.

Part A tests the definitions themselves: the span of the matrices has the dimension of osp, it is
closed under the super bracket, every matrix preserves one even supersymmetric bilinear form (so the
span is osp of that form), and for osp(2M|2N) the matrices are the root vectors printed in
Section 2.4 of the paper (with the sign of e_{delta_i - delta_j} corrected).

Part B evaluates the statements of `Challenge/Osp.lean`, `OspExistence.lean`, `OspUnique.lean` and
`OspConjecture.lean` by exact computation in Verma modules (`superpbw.py`).

    python3 scripts/check_osp.py [max N+M]

Expected: every statement holds, every control (a deliberately wrong variant) fails.
"""
import random
import sys
from fractions import Fraction as F
from itertools import combinations

from superpbw import Verma, from_matrices, mat_add, mat_mul, rank_and_kernel

RNG = random.Random(190304683)


# ---- transcription of Defs/OSP.lean -----------------------------------------------------------
# Positions 0..N+M-1 as for gl(N|M): a < N is delta_{N-a}, a >= N is eps_{a-N+1}.
# Index set of the matrices: u(a) = `some (false, a)`, v(a) = `some (true, a)`, z = `none`.
def sigT(N, a, b):
    return 1 if (a < N and b >= N) else -1


def tauP(N, a, b):
    return -1 if (a >= N and b >= N) else 1


def tauQ(N, a, b):
    return 1 if (a < N and b < N) else -1


def rhoP(N, a):
    return 1 if a < N else -1


def rhoM(N, a):
    return -1


def single(i, j, c=1):
    return {(i, j): F(c)} if c != 0 else {}


def generators(odd, N, M):
    r = N + M
    out = [("T", a, b) for a in range(r) for b in range(r)]
    out += [("P", a, b) for a in range(r) for b in range(r)]
    out += [("Q", a, b) for a in range(r) for b in range(r)]
    out += [("Rp", a) for a in range(r)] + [("Rm", a) for a in range(r)]
    return out


def mat(odd, N, M, g, sig=sigT):
    """`mat`: the matrix of a generator (zero for Rp, Rm when `odd` is false)."""
    r = N + M
    u = lambda a: a
    v = lambda a: r + a
    z = 2 * r
    if g[0] == "T":
        _, a, b = g
        return mat_add(single(u(a), u(b)), single(v(b), v(a)), sig(N, a, b))
    if g[0] == "P":
        _, a, b = g
        return mat_add(single(u(a), v(b)), single(u(b), v(a)), tauP(N, a, b))
    if g[0] == "Q":
        _, a, b = g
        return mat_add(single(v(a), u(b)), single(v(b), u(a)), tauQ(N, a, b))
    if not odd:
        return {}
    _, a = g
    if g[0] == "Rp":
        return mat_add(single(u(a), z), single(z, v(a)), rhoP(N, a))
    return mat_add(single(v(a), z), single(z, u(a)), rhoM(N, a))


def gpar(N, g):
    """`gpar`: the parity of a generator."""
    if g[0] in ("T", "P", "Q"):
        return int((g[1] < N) != (g[2] < N))
    return int(g[1] < N)


def IsPos(g):
    return (g[0] == "T" and g[1] < g[2]) or g[0] in ("P", "Rp")


def Atypical(lam, N, p, q):
    """`Atypical lam p q` of Defs/GL.lean with (m, n) = (N, M): beta = delta_s - eps_t."""
    return lam[p] + lam[q] + (N - p) - (q - N + 1) == 0


def AtypicalPlus(odd, lam, N, M, p, q):
    """beta = delta_s + eps_t: a_s - b_t + s + t - dim V_0 = 0, dim V_0 = 2M or 2M + 1."""
    return lam[p] - lam[q] + (N - p) + (q - N + 1) - (2 * M + (1 if odd else 0)) == 0


def cCoeff(lam, N, p, q, r):
    if r < N:
        return lam[p] - lam[r] + (r - p - 1)
    return lam[q] - lam[r] - (q - r)


def dJ(lam, N, p, q, J):
    d = F(1)
    for r in range(p + 1, q):
        if r not in J:
            d *= cCoeff(lam, N, p, q, r)
    return d


# ---- part A: the definitions --------------------------------------------------------------------
def parV(odd, N, M):
    """Parities of the basis vectors of V: the delta-vectors are odd, the others even."""
    r = N + M
    one = [1 if a < N else 0 for a in range(r)]
    return one + one + ([0] if odd else [])


def bracket(N, x, X, y, Y):
    s = -1 if (gpar(N, x) and gpar(N, y)) else 1
    return mat_add(mat_mul(X, Y), mat_mul(Y, X), -s)


def span_basis(mats, size):
    """Row-reduced basis of the span of the matrices; returns (rows, pivots)."""
    rows, piv = [], []
    for A in mats:
        vec = [F(0)] * (size * size)
        for (i, j), c in A.items():
            vec[i * size + j] = c
        for row, p in zip(rows, piv):
            if vec[p] != 0:
                c = vec[p]
                vec = [x - c * y for x, y in zip(vec, row)]
        p = next((k for k, x in enumerate(vec) if x != 0), None)
        if p is not None:
            c = vec[p]
            rows.append([x / c for x in vec])
            piv.append(p)
    return rows, piv


def in_span(A, rows, piv, size):
    vec = [F(0)] * (size * size)
    for (i, j), c in A.items():
        vec[i * size + j] = c
    for row, p in zip(rows, piv):
        if vec[p] != 0:
            c = vec[p]
            vec = [x - c * y for x, y in zip(vec, row)]
    return all(x == 0 for x in vec)


def form(odd, N, M):
    """The bilinear form preserved by the generators: B(u a, v a) = nu_a, B(v a, u a) = (-1)^{|a|} nu_a
    with nu = -1 on the delta-vectors and 1 on the eps-vectors, and B(z, z) = 1."""
    r = N + M
    B = {}
    for a in range(r):
        nu = -1 if a < N else 1
        B[(a, r + a)] = F(nu)
        B[(r + a, a)] = F(nu * (-1 if a < N else 1))
    if odd:
        B[(2 * r, 2 * r)] = F(1)
    return B


def preserves_form(X, parity, B, pv):
    """B(X u, w) + (-1)^{|X||u|} B(u, X w) = 0 for all basis vectors u, w."""
    size = len(pv)
    for u in range(size):
        for w in range(size):
            total = F(0)
            for (i, j), c in X.items():
                if j == u:
                    total += c * B.get((i, w), 0)
                if j == w:
                    total += (-1 if (parity and pv[u]) else 1) * c * B.get((u, i), 0)
            if total != 0:
                return False
    return True


def paper_table(N, M):
    """Section 2.4 for osp(2m|2n), m = M, n = N, with e_{delta_i-delta_j} = E - E (corrected):
    {name: (matrix, the generator of Defs/OSP.lean, scalar)} with matrix = scalar * mat(generator).
    Indices: i-bar -> u(N - i), (i+n)-bar -> v(N - i), k -> u(N + k - 1), k + m -> v(N + k - 1)."""
    r = N + M
    B = lambda i: (N - i) if i <= N else r + (N - (i - N))
    U = lambda k: (N + k - 1) if k <= M else r + (N + (k - M) - 1)
    d = lambda i: N - i
    e = lambda k: N + k - 1

    def lin(*terms):
        out = {}
        for c, row, col in terms:
            out[(row, col)] = out.get((row, col), 0) + F(c)
        return {k: x for k, x in out.items() if x != 0}
    n, m = N, M
    t = {}
    for i in range(1, n + 1):
        t["2d%d" % i] = (lin((1, B(i), B(i + n))), ("P", d(i), d(i)), F(1, 2))
        t["-2d%d" % i] = (lin((1, B(i + n), B(i))), ("Q", d(i), d(i)), F(1, 2))
        for j in range(1, n + 1):
            if i != j:
                t["d%d+d%d" % (i, j)] = (lin((1, B(i), B(j + n)), (1, B(j), B(i + n))), ("P", d(i), d(j)), 1)
                t["-d%d-d%d" % (i, j)] = (lin((1, B(j + n), B(i)), (1, B(i + n), B(j))), ("Q", d(j), d(i)), 1)
                t["d%d-d%d" % (i, j)] = (lin((1, B(i), B(j)), (-1, B(j + n), B(i + n))), ("T", d(i), d(j)), 1)
    for k in range(1, m + 1):
        for l in range(1, m + 1):
            if k != l:
                t["e%d-e%d" % (k, l)] = (lin((1, U(k), U(l)), (-1, U(l + m), U(k + m))), ("T", e(k), e(l)), 1)
            if k < l:
                t["e%d+e%d" % (k, l)] = (lin((1, U(k), U(l + m)), (-1, U(l), U(k + m))), ("P", e(k), e(l)), 1)
                t["-e%d-e%d" % (k, l)] = (lin((1, U(l + m), U(k)), (-1, U(k + m), U(l))), ("Q", e(l), e(k)), 1)
    for i in range(1, n + 1):
        for k in range(1, m + 1):
            t["d%d+e%d" % (i, k)] = (lin((1, U(k), B(i + n)), (1, B(i), U(k + m))), ("P", e(k), d(i)), 1)
            t["-d%d-e%d" % (i, k)] = (lin((1, U(k + m), B(i)), (-1, B(i + n), U(k))), ("Q", e(k), d(i)), 1)
            t["d%d-e%d" % (i, k)] = (lin((1, U(k + m), B(i + n)), (1, B(i), U(k))), ("T", d(i), e(k)), 1)
            t["-d%d+e%d" % (i, k)] = (lin((1, U(k), B(i)), (-1, B(i + n), U(k + m))), ("T", e(k), d(i)), 1)
    return t


def check_definitions(odd, N, M, stats):
    r = N + M
    size = 2 * r + (1 if odd else 0)
    pv = parV(odd, N, M)
    gens = generators(odd, N, M)
    mats = {g: mat(odd, N, M, g) for g in gens}
    # parity of the matrices
    for g, X in mats.items():
        assert all((pv[i] + pv[j]) % 2 == gpar(N, g) for (i, j) in X), g
    # dimension
    rows, piv = span_basis(mats.values(), size)
    dim_even = 2 * M + (1 if odd else 0)
    expect = dim_even * (dim_even - 1) // 2 + N * (2 * N + 1) + 2 * N * dim_even
    assert len(rows) == expect, (odd, N, M, len(rows), expect)
    # closure under the super bracket
    for x in gens:
        for y in gens:
            assert in_span(bracket(N, x, mats[x], y, mats[y]), rows, piv, size), (x, y)
            stats["brackets"] += 1
    # the invariant form
    B = form(odd, N, M)
    for g, X in mats.items():
        assert preserves_form(X, gpar(N, g), B, pv), g
    # the printed root vectors
    if not odd:
        for name, (X, g, c) in paper_table(N, M).items():
            assert X == {k: c * x for k, x in mats[g].items()}, (name, g)
            stats["table"] += 1
    # the positive generators have positive weights (lexicographic, delta_N first), the others not
    for g, X in mats.items():
        if not X or (g[0] == "T" and g[1] == g[2]):
            continue
        (i, j), _ = next(iter(X.items()))
        wt = [0] * r
        for idx, sgn in ((i, 1), (j, -1)):
            if idx < r:
                wt[idx] += sgn
            elif idx < 2 * r:
                wt[idx - r] -= sgn
        assert (next(x for x in wt if x != 0) > 0) == IsPos(g), (g, wt)
    # control: the printed sign of e_{delta_i - delta_j} does not give a Lie superalgebra
    if N >= 2:
        wrong = lambda N_, a, b: 1 if (a < N_ and b < N_ and a != b) else sigT(N_, a, b)
        wmats = {g: mat(odd, N, M, g, wrong) for g in gens}
        wrows, wpiv = span_basis(wmats.values(), size)
        assert any(not in_span(bracket(N, x, wmats[x], y, wmats[y]), wrows, wpiv, size)
                   for x in gens for y in gens)
        stats["controls"] += 1


# ---- part B: the statements -----------------------------------------------------------------------
def algebra(odd, N, M):
    """The Lie superalgebra spanned by the generators, for the computations in Verma modules."""
    r = N + M
    pv = parV(odd, N, M)
    cartan = [("H%d" % a, mat(odd, N, M, ("T", a, a))) for a in range(r)]
    named, seen = [], []
    for g in generators(odd, N, M):
        X = mat(odd, N, M, g)
        if not X or (g[0] == "T" and g[1] == g[2]):
            continue
        if g[0] in ("P", "Q") and g[1] > g[2]:
            continue                      # P b a = tauP * P a b, Q b a = tauQ * Q a b
        named.append((repr(g), X))
    is_positive = lambda w: next(x for x in w if x != 0) > 0
    alg = from_matrices("osp", pv, cartan, named, is_positive, tuple(3 ** (r - i) for i in range(r)))
    alg.gen = lambda g: alg.index[repr(g)]
    return alg


def act_gen(V, odd, N, M, g, vec):
    """`gen g • vec` for any generator of Defs/OSP.lean."""
    alg = V.g
    X = mat(odd, N, M, g)
    if not X:
        return {}
    if g[0] == "T" and g[1] == g[2]:
        return V.act(g[1], vec)
    if g[0] in ("P", "Q") and g[1] > g[2]:
        c = tauP(N, g[2], g[1]) if g[0] == "P" else tauQ(N, g[2], g[1])
        return V.scale(V.act(alg.gen((g[0], g[2], g[1])), vec), F(c))
    return V.act(alg.gen(g), vec)


def SO_vector(V, odd, N, M, p, q, c=cCoeff):
    """`SO lam p q • hwvO lam`: the sum over J of dJ times the chain of generators T."""
    out = {}
    inner = range(p + 1, q)
    for k in range(len(inner) + 1):
        for J in combinations(inner, k):
            d = F(1)
            for r in inner:
                if r not in J:
                    d *= c(V.lam, N, p, q, r)
            if d == 0:
                continue
            lst = [q] + sorted(J, reverse=True) + [p]
            vec = V.hwv()
            for i in reversed(range(len(lst) - 1)):
                vec = act_gen(V, odd, N, M, ("T", lst[i], lst[i + 1]), vec)
            out = V.add(out, V.scale(vec, d))
    return out


def IsPrimitiveO(V, odd, N, M, vec):
    return all(not act_gen(V, odd, N, M, g, vec) for g in generators(odd, N, M) if IsPos(g))


def HasWeightO(V, odd, N, M, mu, vec):
    return all(act_gen(V, odd, N, M, ("T", a, a), vec) == V.scale(vec, mu[a]) for a in range(N + M))


def rho(alg, N, M):
    """Half the sum of the even positive roots minus half the sum of the odd positive roots."""
    r = N + M
    out = [F(0)] * r
    for a in alg.pos:
        for i in range(r):
            out[i] += F(alg.wt[a][i], 2) * (-1 if alg.par[a] else 1)
    return out


def pairing(N, x, y):
    """(delta_i, delta_j) = -d_ij, (eps_k, eps_l) = d_kl."""
    return sum(a * b * (-1 if i < N else 1) for i, (a, b) in enumerate(zip(x, y)))


def rnd():
    return F(RNG.randint(-9, 9), RNG.randint(1, 4))


def check_statements(odd, N, M, stats, plus_limit):
    r = N + M
    alg = algebra(odd, N, M)
    rh = rho(alg, N, M)
    for p in range(N):
        for q in range(N, r):
            beta = [0] * r
            beta[p], beta[q] = 1, -1                              # delta_s - eps_t
            lam = [rnd() for _ in range(r)]
            lam[p] = -lam[q] - (N - p) + (q - N + 1)
            assert Atypical(lam, N, p, q)
            assert pairing(N, [x + y for x, y in zip(lam, rh)], beta) == 0   # (lam + rho, beta) = 0
            V = Verma(alg, lam)
            Sv = SO_vector(V, odd, N, M, p, q)
            mu = [x - (1 if i == p else 0) + (1 if i == q else 0) for i, x in enumerate(lam)]
            assert IsPrimitiveO(V, odd, N, M, Sv)                 # prop_9_primitive
            assert HasWeightO(V, odd, N, M, mu, Sv)               # prop_9_weight
            assert V.hwv() and Sv                                 # hwvO_ne_zero, prop_9_singular
            words, rows = V.singular_system(tuple(beta))
            rk, ker = rank_and_kernel(rows, len(words))
            assert len(ker) == 1                                  # prop_9_unique, prop_9_hom
            vec = [Sv.get(w, 0) for w in words]
            piv = next(i for i, x in enumerate(vec) if x != 0)
            assert all(ker[0][i] * vec[piv] == vec[i] * ker[0][piv] for i in range(len(words)))
            stats["prop9"] += 1
            # controls
            lam2 = [rnd() for _ in range(r)]
            if not Atypical(lam2, N, p, q):
                V2 = Verma(alg, lam2)
                assert not IsPrimitiveO(V2, odd, N, M, SO_vector(V2, odd, N, M, p, q))
                stats["controls"] += 1
            if q - p >= 2:
                c_off = lambda lam_, N_, p_, q_, r_: cCoeff(lam_, N_, p_, q_, r_) + 1
                assert not IsPrimitiveO(V, odd, N, M, SO_vector(V, odd, N, M, p, q, c=c_off))
                stats["controls"] += 1
            # beta = delta_s + eps_t (Conjecture 8): exactly one singular vector, at a random point
            if r <= plus_limit:
                betap = [0] * r
                betap[p], betap[q] = 1, 1
                lam3 = [rnd() for _ in range(r)]
                lam3[p] = lam3[q] - (N - p) - (q - N + 1) + (2 * M + (1 if odd else 0))
                assert AtypicalPlus(odd, lam3, N, M, p, q)
                assert pairing(N, [x + y for x, y in zip(lam3, rh)], betap) == 0
                V3 = Verma(alg, lam3)
                words, rows = V3.singular_system(tuple(betap))
                rk, ker = rank_and_kernel(rows, len(words))
                assert len(ker) == 1, (odd, N, M, p, q, len(ker))  # conjecture_8_plus
                stats["conj8"] += 1
                lam4 = [rnd() for _ in range(r)]
                if not AtypicalPlus(odd, lam4, N, M, p, q):
                    V4 = Verma(alg, lam4)
                    words, rows = V4.singular_system(tuple(betap))
                    rk, ker = rank_and_kernel(rows, len(words))
                    assert len(ker) == 0
                    stats["controls"] += 1


def main(maxsize):
    stats = {"brackets": 0, "table": 0, "controls": 0, "prop9": 0, "conj8": 0, "algebras": 0}
    for odd in (False, True):
        for N in range(1, maxsize):
            for M in range(1, maxsize - N + 1):
                check_definitions(odd, N, M, stats)
                check_statements(odd, N, M, stats, plus_limit=3)
                stats["algebras"] += 1
    print("osp(2M|2N) and osp(2M+1|2N) with N + M <= %d: %d algebras" % (maxsize, stats["algebras"]))
    print("definitions: dimension, parity, invariant form; %d brackets stay in the span" % stats["brackets"])
    print("root vectors printed in Section 2.4 (sign corrected) agree with the generators: %d" % stats["table"])
    print("Proposition 9 (primitive, weight, non-zero, unique) holds in %d cases" % stats["prop9"])
    print("Conjecture 8 for delta_s + eps_t: exactly one singular vector in %d cases (random points)" % stats["conj8"])
    print("controls (wrong variants) rejected: %d" % stats["controls"])
    print("OK")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
