#!/usr/bin/env python3
"""Numerical test of the statements of `Challenge/` on small gl(m|n).  NOT a proof.

The definitions of `OddSingularVector/Defs/GL.lean` are transcribed one by one (same names, same
conventions: positions 0..m+n-1, the positions < m are even), and the statements are evaluated by
exact computation in Verma modules (`superpbw.py`: super PBW normal ordering; the brackets come from
matrix supercommutators, not from the formula transcribed here).

A statement that is written wrongly does not raise an error in Lean, so run this after any change of
the trusted definitions, and keep the two in sync:

    python3 scripts/check_statements.py [max m+n]

Expected: every statement holds, every control (a deliberately wrong variant) fails.
"""
import random
import sys
from fractions import Fraction as F
from itertools import combinations

from superpbw import Verma, gl, rank_and_kernel

RNG = random.Random(190304683)


# ---- transcription of Defs/GL.lean -----------------------------------------------------------
def sgn(m, i, j, k, l):
    """`sgn`: -1 when E_{i,j} and E_{k,l} are both odd."""
    return -1 if ((i < m) != (j < m)) and ((k < m) != (l < m)) else 1


def rel_rhs(m, i, j, k, l):
    """Right-hand side of `Rel.bracket` as {(row, col): coefficient}."""
    out = {}
    if j == k:
        out[(i, l)] = out.get((i, l), 0) + 1
    if l == i:
        out[(k, j)] = out.get((k, j), 0) - sgn(m, i, j, k, l)
    return {key: x for key, x in out.items() if x != 0}


def Atypical(lam, m, p, q):
    return lam[p] + lam[q] + (m - p) - (q - m + 1) == 0


def shift(lam, p, q):
    return [x - (1 if i == p else 0) + (1 if i == q else 0) for i, x in enumerate(lam)]


def cCoeff(lam, m, p, q, r):
    if r < m:
        return lam[p] - lam[r] + (r - p - 1)
    return lam[q] - lam[r] - (q - r)


def chain(p, q, J):
    """The list along which `EJ` multiplies: q, J sorted decreasingly, p."""
    return [q] + sorted(J, reverse=True) + [p]


def EJ_vector(V, p, q, J, descending=True):
    """`EJ K p q J • hwv`: chainProd [i0, i1, ...] = E i0 i1 * E i1 i2 * ...
    (`descending=False` is a control: the same factors multiplied in the opposite order.)"""
    g = V.g
    lst = chain(p, q, J)
    factors = [g.E(lst[k], lst[k + 1]) for k in range(len(lst) - 1)]
    return V.apply_product(factors if descending else factors[::-1])


def dJ(lam, m, p, q, J, c=cCoeff):
    d = F(1)
    for r in range(p + 1, q):
        if r not in J:
            d *= c(lam, m, p, q, r)
    return d


def S_vector(V, m, p, q, c=cCoeff, descending=True):
    out = {}
    inner = range(p + 1, q)
    for k in range(len(inner) + 1):
        for J in combinations(inner, k):
            d = dJ(V.lam, m, p, q, J, c)
            if d != 0:
                out = V.add(out, V.scale(EJ_vector(V, p, q, J, descending), d))
    return out


def IsPrimitive(V, v):
    N = V.g.N
    return all(not V.act(V.g.E(i, j), v) for i in range(N) for j in range(i + 1, N))


def HasWeight(V, mu, v):
    return all(V.act(V.g.E(i, i), v) == V.scale(v, mu[i]) for i in range(V.g.N))


# ---- the paper's notation, for comparison -----------------------------------------------------
def paper_S_coefficients(lam, m, n, s, t):
    """(3), (4), (6) in the paper's notation: {J as a set of paper indices: d_J}.
    Paper index ('bar', i) or ('plain', j)."""
    a = lambda i: lam[m - i]
    b = lambda j: lam[m + j - 1]
    c = {}
    for k in range(1, s):
        c[("bar", s - k)] = a(s) - a(s - k) + k - 1
    for k in range(1, t):
        c[("plain", t - k)] = b(t) - b(t - k) - k
    keys = list(c)
    out = {}
    for r in range(len(keys) + 1):
        for J in combinations(keys, r):
            d = F(1)
            for key in keys:
                if key not in J:
                    d *= c[key]
            out[frozenset(J)] = d
    return out


def position(m, idx):
    kind, i = idx
    return m - i if kind == "bar" else m + i - 1


def example_2_vector(V, m, s, t, wrong=False):
    """Example 2 of the paper, in the paper's notation, applied to the highest weight vector:
    the explicit formula for `S_{-beta}`, `beta = delta_s - epsilon_t`, for (s, t) = (2, 1), (3, 1),
    (2, 2); `None` for the other roots.  (`wrong=True` is a control: one coefficient is changed.)"""
    lam = V.lam
    a = lambda i: lam[m - i]
    b = lambda j: lam[m + j - 1]
    bar = lambda i: ("bar", i)
    plain = lambda j: ("plain", j)
    off = 1 if wrong else 0

    def term(coefficient, *indices):
        pos = [position(m, idx) for idx in indices]
        factors = [V.g.E(pos[k], pos[k + 1]) for k in range(len(pos) - 1)]
        return V.scale(V.apply_product(factors), F(coefficient))

    if (s, t) == (2, 1):
        terms = [term(1, plain(1), bar(1), bar(2)),
                 term(a(2) - a(1) + off, plain(1), bar(2))]
    elif (s, t) == (3, 1):
        terms = [term(1, plain(1), bar(1), bar(2), bar(3)),
                 term(a(3) - a(2), plain(1), bar(1), bar(3)),
                 term(a(3) - a(1) + 1 + off, plain(1), bar(2), bar(3)),
                 term((a(3) - a(1) + 1) * (a(3) - a(2)), plain(1), bar(3))]
    elif (s, t) == (2, 2):
        terms = [term(1, plain(2), plain(1), bar(1), bar(2)),
                 term(a(2) - a(1), plain(2), plain(1), bar(2)),
                 term(b(2) - b(1) - 1 + off, plain(2), bar(1), bar(2)),
                 term((a(2) - a(1)) * (b(2) - b(1) - 1), plain(2), bar(2))]
    else:
        return None
    out = {}
    for x in terms:
        out = V.add(out, x)
    return out


# ---- checks -----------------------------------------------------------------------------------
def rnd():
    return F(RNG.randint(-9, 9), RNG.randint(1, 4))


def atypical_weight(m, n, p, q):
    lam = [rnd() for _ in range(m + n)]
    lam[p] = -lam[q] - (m - p) + (q - m + 1)
    assert Atypical(lam, m, p, q)
    return lam


def main(maxsize):
    stats = {"relations": 0, "cases": 0, "controls": 0, "examples": 0}
    for m in range(1, maxsize):
        for n in range(1, maxsize - m + 1):
            g = gl(m, n)
            N = m + n
            # the relations `Rel` against the matrix supercommutators
            for i in range(N):
                for j in range(N):
                    for k in range(N):
                        for l in range(N):
                            x, y = g.E(i, j), g.E(k, l)
                            assert sgn(m, i, j, k, l) == (-1 if (g.par[x] and g.par[y]) else 1)
                            want = {}
                            for (r, c), cf in rel_rhs(m, i, j, k, l).items():
                                want[g.E(r, c)] = want.get(g.E(r, c), 0) + cf
                            want = {key: v for key, v in want.items() if v != 0}
                            assert g.bracket(x, y) == want, (m, n, i, j, k, l)
                            stats["relations"] += 1
            for p in range(m):
                for q in range(m, N):
                    s, t = m - p, q - m + 1
                    for trial in range(2):
                        lam = atypical_weight(m, n, p, q)
                        V = Verma(g, lam)
                        Sv = S_vector(V, m, p, q)
                        # agreement with the paper's notation, coefficient by coefficient
                        for J, d in paper_S_coefficients(lam, m, n, s, t).items():
                            Jpos = tuple(sorted(position(m, idx) for idx in J))
                            assert d == dJ(lam, m, p, q, Jpos)
                        assert (lam[m - s] + lam[m + t - 1] + s - t == 0)
                        # Challenge/Singular.lean
                        assert IsPrimitive(V, Sv)                                # primitive_S_smul_hwv
                        mu = shift(lam, p, q)
                        assert HasWeight(V, mu, Sv)                              # hasWeight_S_smul_hwv
                        # Challenge/Existence.lean
                        assert V.hwv()                                           # hwv_ne_zero
                        assert Sv                                                # theorem_1_singular
                        # Challenge/Main.lean
                        beta = tuple((1 if i == p else 0) - (1 if i == q else 0) for i in range(N))
                        words, rows = V.singular_system(beta)
                        rk, ker = rank_and_kernel(rows, len(words))
                        assert len(ker) == 1                                     # theorem_1_unique, theorem_1_hom
                        vec = [Sv.get(w, 0) for w in words]
                        piv = next(i for i, x in enumerate(vec) if x != 0)
                        assert all(ker[0][i] * vec[piv] == vec[i] * ker[0][piv] for i in range(len(words)))
                        # the weight is also satisfied for a weight that is not atypical
                        lam2 = [rnd() for _ in range(N)]
                        V2 = Verma(g, lam2)
                        Sv2 = S_vector(V2, m, p, q)
                        assert HasWeight(V2, shift(lam2, p, q), Sv2)
                        stats["cases"] += 1
                        # Challenge/Examples.lean: example_2_1, example_2_2, example_2_3
                        for W, SW in ((V, Sv), (V2, Sv2)):
                            ex = example_2_vector(W, m, s, t)
                            if ex is not None:
                                assert ex == SW, (m, n, s, t)
                                stats["examples"] += 1
                                assert example_2_vector(W, m, s, t, wrong=True) != SW
                                stats["controls"] += 1
                        # ---- controls: wrong variants must fail (when the interval is long enough) ----
                        if q - p >= 2:
                            def c_off(lam_, m_, p_, q_, r_):
                                return cCoeff(lam_, m_, p_, q_, r_) + 1
                            assert not IsPrimitive(V, S_vector(V, m, p, q, c=c_off))
                            assert not IsPrimitive(V, S_vector(V, m, p, q, descending=False))
                            stats["controls"] += 2
                        if not Atypical(lam2, m, p, q):
                            assert not IsPrimitive(V2, Sv2)                      # atypicality is needed
                            stats["controls"] += 1
                        wrong = list(lam)
                        wrong[p] = lam[q] + (m - p) - (q - m + 1)                # sign of lam q flipped
                        if not Atypical(wrong, m, p, q):
                            Vw = Verma(g, wrong)
                            assert not IsPrimitive(Vw, S_vector(Vw, m, p, q))
                            stats["controls"] += 1
                        if lam != mu:
                            bad = [2 * x - y for x, y in zip(lam, mu)]           # lam + beta instead of lam - beta
                            assert not HasWeight(V, bad, Sv)
                            stats["controls"] += 1
    print("relations of U(gl(m|n)) checked against matrices: %d" % stats["relations"])
    print("statements of Challenge/Singular.lean, Existence.lean and Main.lean hold in %d cases (m + n <= %d)"
          % (stats["cases"], maxsize))
    print("formulas of Example 2 (Challenge/Examples.lean) agree with S in %d cases" % stats["examples"])
    print("controls (wrong variants) rejected: %d" % stats["controls"])
    print("OK")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 6)
