"""Check of the trusted Lean definitions for D(2,1;alpha) (`Defs/D21.lean`) and of the statements
of `Challenge/D21.lean`, by exact computation.  It proves nothing.

The definitions are transcribed by hand from the Lean file:

* the basis `GenD`: E i, F i, H i (i = 0, 1, 2, the copy sl(2) of eps_{i+1}) and V s, s a triple of
  signs (True = +), the vector v_{s0} (x) v_{s1} (x) v_{s2} of weight sum_i +-eps_{i+1};
* the bracket `brD` (sl(2) relations, the action of the i-th sl(2) on the i-th factor of
  C^2 (x) C^2 (x) C^2, and [V s, V t] = sum_i c_i (prod_{j != i} psi(s_j, t_j)) mom_i(s_i, t_i));
* `cD alpha = (-(1+alpha), 1, alpha)`, `rhoD = (-1, 1, 1)`, `sgnD`, `psiD`, `momD`;
* `IsPosD`, `HasWeightD`, `shiftD`, `AtypicalD`, the Casimir `casD` and the element `WD`.

Checks:
 1. super antisymmetry and the super Jacobi identity of `brD` (sympy, alpha an indeterminate:
    an identity of polynomials in alpha), and that Jacobi forces c_0 + c_1 + c_2 = 0;
 2. the even supersymmetric invariant forms (solved from the invariance equations): a line for
    alpha != 0, -1, non-degenerate, with (eps_1,eps_1):(eps_2,eps_2):(eps_3,eps_3) = -(1+alpha):1:alpha;
 3. the roots, the positive roots of `IsPosD`, the simple roots eps_1-eps_2-eps_3, 2eps_2, 2eps_3,
    rho = half sum of even positive roots - half sum of odd positive roots = rhoD, and
    2(lam+rho,beta) - (beta,beta) = (const != 0) * (the left side of AtypicalD);
 4. comparison with the independent construction `exc_algebras.D21(alpha)` (moment maps and solved
    constants): an explicit diagonal change of basis is an isomorphism of brackets;
 5. Verma modules (superpbw.Verma, the implementation used for osp): for several rational alpha,
    the four odd positive roots and many weights lam (on and off the hyperplane, integral ones
    included), the primitive vectors of weight lam - beta (annihilated by ALL positive generators of
    `IsPosD`) form a space of dimension 1 on the hyperplane and 0 off it; the vector WD . v has
    weight lam - beta, is non-zero for every lam, is primitive on the hyperplane and spans the
    primitive vectors there;
 6. controls: a wrong rho, constants with c_0 + c_1 + c_2 != 0, and a wrong eigenvalue in `facD`
    are detected.

Run: python3 computations/borels/exceptional/d21_defs_check.py (about 10 seconds).
"""
import random
import sys
from fractions import Fraction as F
from itertools import product as iproduct
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[2] / "lean" / "scripts"))
import exc_algebras as X  # noqa: E402
from superpbw import LieSuperalgebra, Verma, rank_and_kernel  # noqa: E402

LOG = []


def log(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    LOG.append(s)


# ------------------------------------------------------------------------------------------------
# transcription of Defs/D21.lean
# ------------------------------------------------------------------------------------------------
SIGNS = list(iproduct([True, False], repeat=3))
BASIS = ([("E", i) for i in range(3)] + [("F", i) for i in range(3)] + [("H", i) for i in range(3)]
         + [("V", s) for s in SIGNS])
IDX = {b: k for k, b in enumerate(BASIS)}


def gpar(x):
    return 1 if x[0] == "V" else 0


def sgD(x, y):
    return -1 if gpar(x) and gpar(y) else 1


def sgnD(b):
    return 1 if b else -1


def psiD(a, b):
    if a and not b:
        return 1
    if (not a) and b:
        return -1
    return 0


def cD(alpha):
    return [-(1 + alpha), 1, alpha]


RHO = [-1, 1, 1]


def upd(s, i, b):
    t = list(s)
    t[i] = b
    return tuple(t)


def momD(i, a, b):
    """the moment map mom_i(a, b) in the factor i (an element of the i-th sl(2))"""
    if a and b:
        return {("E", i): 2}
    if (not a) and (not b):
        return {("F", i): -2}
    return {("H", i): -1}


def add_into(out, d, c=1):
    for k, v in d.items():
        out[k] = out.get(k, 0) + c * v
    return out


def clean(d):
    return {k: v for k, v in d.items() if v != 0}


def brD(alpha, x, y):
    """[x, y] as a dict {basis element: coefficient}, transcribed from `brD`."""
    kx, ky = x[0], y[0]
    if kx in "EFH" and ky in "EFH":
        i, j = x[1], y[1]
        if i != j:
            return {}
        table = {("H", "E"): {("E", i): 2}, ("H", "F"): {("F", i): -2},
                 ("E", "H"): {("E", i): -2}, ("F", "H"): {("F", i): 2},
                 ("E", "F"): {("H", i): 1}, ("F", "E"): {("H", i): -1}}
        return dict(table.get((kx, ky), {}))
    if kx in "EFH" and ky == "V":
        i, s = x[1], y[1]
        if kx == "H":
            return {("V", s): sgnD(s[i])}
        if kx == "E":
            return {} if s[i] else {("V", upd(s, i, True)): 1}
        return {("V", upd(s, i, False)): 1} if s[i] else {}
    if kx == "V" and ky in "EFH":
        return {k: -v for k, v in brD(alpha, y, x).items()}
    s, t = x[1], y[1]
    c = cD(alpha)
    out = {}
    for i in range(3):
        p = 1
        for j in range(3):
            if j != i:
                p *= psiD(s[j], t[j])
        add_into(out, momD(i, s[i], t[i]), c[i] * p)
    return clean(out)


def weight(x):
    if x[0] == "E":
        return tuple(2 if k == x[1] else 0 for k in range(3))
    if x[0] == "F":
        return tuple(-2 if k == x[1] else 0 for k in range(3))
    if x[0] == "H":
        return (0, 0, 0)
    return tuple(sgnD(b) for b in x[1])


def IsPosD(x):
    if x[0] == "E":
        return True
    if x[0] == "V":
        return x[1][0]
    return False


def shiftD(lam, s):
    return [lam[i] - sgnD(s[i]) for i in range(3)]


def atypD(alpha, lam, s):
    """the left side of AtypicalD"""
    c = cD(alpha)
    return sum(c[i] * (lam[i] + RHO[i]) * sgnD(s[i]) for i in range(3))


# ------------------------------------------------------------------------------------------------
# 1. super antisymmetry and super Jacobi (alpha an indeterminate)
# ------------------------------------------------------------------------------------------------
def check_jacobi_symbolic():
    a = sp.Symbol("alpha")
    br = {(x, y): brD(a, x, y) for x in BASIS for y in BASIS}
    for x in BASIS:
        for y in BASIS:
            d = dict(br[(x, y)])
            add_into(d, br[(y, x)], sgD(x, y))
            assert all(sp.expand(v) == 0 for v in d.values()), ("antisymmetry", x, y)

    def br_vec(x, v):
        out = {}
        for z, c in v.items():
            add_into(out, br[(x, z)], c)
        return out

    def vec_br(v, y):
        out = {}
        for z, c in v.items():
            add_into(out, br[(z, y)], c)
        return out

    n = 0
    for x in BASIS:
        for y in BASIS:
            for z in BASIS:
                # [x,[y,z]] = [[x,y],z] + (-1)^{|x||y|} [y,[x,z]]
                tot = br_vec(x, br[(y, z)])
                add_into(tot, vec_br(br[(x, y)], z), -1)
                add_into(tot, br_vec(y, br[(x, z)]), -sgD(x, y))
                assert all(sp.expand(v) == 0 for v in tot.values()), ("jacobi", x, y, z)
                n += 1
    log(f"[1] super antisymmetry on {len(BASIS)**2} pairs and super Jacobi on {n} triples: "
        "identities of polynomials in alpha (sympy)")

    # Jacobi with general constants c_0, c_1, c_2: the odd-odd-odd identities force c0+c1+c2 = 0
    c = sp.symbols("c0 c1 c2")
    global cD
    saved = cD
    cD = lambda _alpha: list(c)  # noqa: E731
    try:
        br2 = {(x, y): brD(None, x, y) for x in BASIS for y in BASIS}
        eqs = set()
        odd = [x for x in BASIS if gpar(x)]
        for x in odd:
            for y in odd:
                for z in odd:
                    tot = {}
                    for w, cw in br2[(y, z)].items():
                        add_into(tot, br2[(x, w)], cw)
                    for w, cw in br2[(x, y)].items():
                        add_into(tot, br2[(w, z)], -cw)
                    for w, cw in br2[(x, z)].items():
                        add_into(tot, br2[(y, w)], cw)   # -(-1) for odd x, y
                    for v in tot.values():
                        e = sp.expand(v)
                        if e != 0:
                            eqs.add(e)
        sol = sp.solve(list(eqs), list(c), dict=True)
        log(f"[1] odd-odd-odd Jacobi with free constants: {len(eqs)} distinct non-zero equations, "
            f"solution {sol}")
    finally:
        cD = saved


# ------------------------------------------------------------------------------------------------
# 2. invariant forms
# ------------------------------------------------------------------------------------------------
def invariant_forms(alpha):
    """All bilinear forms B, even and supersymmetric, with B([x,y],z) = B(x,[y,z])."""
    n = len(BASIS)
    var = {}
    for p in range(n):
        for q in range(p, n):
            if gpar(BASIS[p]) == gpar(BASIS[q]):
                var[(p, q)] = len(var)

    def B(p, q):
        """B(x_p, x_q) as {var: coeff}"""
        if gpar(BASIS[p]) != gpar(BASIS[q]):
            return {}
        if p <= q:
            return {var[(p, q)]: F(1)}
        return {var[(q, p)]: F(sgD(BASIS[p], BASIS[q]))}

    rows = []
    for p in range(n):
        for q in range(n):
            for r in range(n):
                row = {}
                for z, c in brD(alpha, BASIS[p], BASIS[q]).items():
                    add_into(row, B(IDX[z], r), F(c))
                for z, c in brD(alpha, BASIS[q], BASIS[r]).items():
                    add_into(row, B(p, IDX[z]), -F(c))
                row = clean(row)
                if row:
                    rows.append(row)
    rk, ker = rank_and_kernel(rows, len(var))
    forms = []
    for k in ker:
        Bm = [[F(0)] * n for _ in range(n)]
        for p in range(n):
            for q in range(n):
                Bm[p][q] = sum((c * k[v] for v, c in B(p, q).items()), F(0))
        forms.append(Bm)
    return forms


def det(M):
    M = [row[:] for row in M]
    n = len(M)
    d = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f:
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d


def check_forms(alpha):
    forms = invariant_forms(alpha)
    out = {"dim": len(forms)}
    if len(forms) == 1:
        Bm = forms[0]
        out["det"] = det(Bm)
        if out["det"] == 0:
            return out
        # the form on h* : (eps_i, eps_j) = G^{-1}_{ij}, G the Gram matrix on H_0, H_1, H_2
        hs = [IDX[("H", i)] for i in range(3)]
        G = [[Bm[p][q] for q in hs] for p in hs]
        assert all(G[i][j] == 0 for i in range(3) for j in range(3) if i != j)
        e = [1 / G[i][i] for i in range(3)]          # (eps_i, eps_i), eps_i(H_j) = delta_ij
        out["ratio"] = [x / e[1] for x in e]
        out["eps"] = e
    return out


# ------------------------------------------------------------------------------------------------
# 3. roots, positive roots, rho, the hyperplanes
# ------------------------------------------------------------------------------------------------
def check_roots(alpha):
    roots = {weight(x): gpar(x) for x in BASIS if x[0] != "H"}
    even = sorted(w for w, p in roots.items() if p == 0)
    odd = sorted(w for w, p in roots.items() if p == 1)
    exp_even = sorted(tuple(2 * sg if k == i else 0 for k in range(3)) for i in range(3)
                      for sg in (1, -1))
    exp_odd = sorted(iproduct([1, -1], repeat=3))
    assert even == exp_even and odd == exp_odd
    pos = [x for x in BASIS if IsPosD(x)]
    posw = {weight(x) for x in pos}
    assert all((tuple(-a for a in w) not in posw) for w in posw) and len(posw) == 7
    simple = [w for w in posw if not any(tuple(a - b for a, b in zip(w, u)) in posw for u in posw)]
    assert sorted(simple) == sorted([(1, -1, -1), (0, 2, 0), (0, 0, 2)]), simple
    # positivity is the coefficient sign in simple roots: each positive root is a non-negative
    # integral combination of the simple roots
    S = sp.Matrix([[1, 0, 0], [-1, 2, 0], [-1, 0, 2]])   # columns: simple roots
    for w in posw:
        co = S.solve(sp.Matrix(w))
        assert all(x >= 0 and x == int(x) for x in co), (w, co)
    # rho
    rho = [F(0)] * 3
    for x in pos:
        sgn = F(1, 2) if gpar(x) == 0 else F(-1, 2)
        for i in range(3):
            rho[i] += sgn * weight(x)[i]
    assert rho == [F(r) for r in RHO], rho
    # the hyperplanes: 2(lam+rho,beta) - (beta,beta) against AtypicalD (lam a symbol)
    info = check_forms(alpha)
    e = info["eps"]
    l = sp.symbols("l0 l1 l2")
    ratios = []
    for s in SIGNS:
        if not s[0]:
            continue
        beta = [sgnD(b) for b in s]
        lhs = 2 * sum(sp.Rational(e[i].numerator, e[i].denominator) * (l[i] + rho[i]) * beta[i]
                      for i in range(3))
        lhs -= sum(sp.Rational(e[i].numerator, e[i].denominator) * beta[i] ** 2 for i in range(3))
        rhs = atypD(sp.Rational(alpha.numerator, alpha.denominator), l, s)
        q = sp.simplify(lhs / rhs)
        assert q.is_number and q != 0, (s, lhs, rhs)
        ratios.append(q)
    return info, ratios


# ------------------------------------------------------------------------------------------------
# 4. comparison with exc_algebras.D21
# ------------------------------------------------------------------------------------------------
def compare_with_exc(alpha):
    g = X.D21(alpha, log=lambda *a: None)
    nm = {n: k for k, n in enumerate(g.names)}
    # their factors: (sl2 of eps_2, sl2 of eps_3, sl2 'd' of eps_1); u(a, b, c) has weight
    # a eps_2 + b eps_3 + c eps_1
    fac = {1: "2", 2: "3"}
    phi = {}
    for i in range(3):
        if i == 0:
            phi[("H", 0)] = {nm["hd"]: F(1)}
            phi[("E", 0)] = {nm["Ed"]: F(1)}
        else:
            phi[("H", i)] = {nm["h" + fac[i]]: F(1)}
            phi[("E", i)] = {nm["e" + fac[i]]: F(1)}

    def gbr(u, v):
        out = {}
        for a, ca in u.items():
            for b, cb in v.items():
                add_into(out, g.bracket(a, b), ca * cb)
        return clean(out)

    # F i: fixed by [E i, F i] = H i
    for i in range(3):
        fname = "Fd" if i == 0 else "f" + fac[i]
        b = gbr(phi[("E", i)], {nm[fname]: F(1)})
        k = b[next(iter(phi[("H", i)]))]
        phi[("F", i)] = {nm[fname]: 1 / k}
    # V s: fixed by phi(V(-,-,-)) = u(-1,-1,-1) and the E-actions
    def uname(s):
        sg = tuple(sgnD(b) for b in s)
        return f"u({sg[1]}, {sg[2]}, {sg[0]})"
    phi[("V", (False, False, False))] = {nm[uname((False, False, False))]: F(1)}
    order = sorted([s for s in SIGNS], key=lambda s: sum(s))
    for s in order:
        if ("V", s) in phi:
            continue
        i = next(i for i in range(3) if s[i])
        t = upd(s, i, False)
        # [E i, V t] = V s
        phi[("V", s)] = gbr(phi[("E", i)], phi[("V", t)])
        assert len(phi[("V", s)]) == 1 and next(iter(phi[("V", s)])) == nm[uname(s)]

    def phi_vec(d):
        out = {}
        for z, c in d.items():
            add_into(out, phi[z], c)
        return clean(out)

    # every bracket except odd-odd must agree exactly; odd-odd brackets agree up to one constant
    r = None
    for x in BASIS:
        for y in BASIS:
            lhs = phi_vec(brD(alpha, x, y))
            rhs = gbr(phi[x], phi[y])
            if gpar(x) and gpar(y):
                for k in set(lhs) | set(rhs):
                    a, b = lhs.get(k, 0), rhs.get(k, 0)
                    if a == 0 and b == 0:
                        continue
                    assert a != 0 and b != 0, (x, y)
                    q = b / a
                    assert r is None or q == r, (x, y, q, r)
                    r = q
            else:
                assert lhs == rhs, (x, y, lhs, rhs)
    # with the odd basis scaled by t, t^2 = r, the map is an isomorphism; r is a rational square?
    rt = sp.sqrt(sp.Rational(r.numerator, r.denominator))
    return r, rt


# ------------------------------------------------------------------------------------------------
# 5. Verma modules
# ------------------------------------------------------------------------------------------------
class D21Alg(LieSuperalgebra):
    """`brD` as a superpbw.LieSuperalgebra (Cartan elements first: H 0, H 1, H 2)."""

    def __init__(self, alpha):
        order = [("H", i) for i in range(3)] + [b for b in BASIS if b[0] != "H"]
        cartan = [(f"H{i}", None) for i in range(3)]
        roots = [(str(b), None, gpar(b), weight(b)) for b in order[3:]]
        posset = {weight(b) for b in BASIS if IsPosD(b)}
        super().__init__(f"D21({alpha})", None, cartan, roots, lambda w: w in posset)
        self.ht_vec = (10, 1, 1)
        self.gens = order
        self.gidx = {b: k for k, b in enumerate(order)}
        for a, x in enumerate(order):
            for b, y in enumerate(order):
                self._br[(a, b)] = {self.gidx[z]: F(c) for z, c in brD(alpha, x, y).items()}


def W_vector(V, g, lam, s):
    """WD lam s . v, transcribed: (fac 1) (fac 2) V(-s) . v with fac i = cas i - cval (lam i + 1)
    if s i, else 1; cas i = E i F i + F i E i + (1/2) H i H i, cval m = m (m + 2) / 2."""
    gi = g.gidx
    vec = V.act(gi[("V", tuple(not b for b in s))], V.hwv())
    for i in (2, 1):           # the rightmost factor acts first
        if not s[i]:
            continue
        E, Fi, H = gi[("E", i)], gi[("F", i)], gi[("H", i)]
        t1 = V.act(E, V.act(Fi, vec))
        t2 = V.act(Fi, V.act(E, vec))
        t3 = V.act(H, V.act(H, vec))
        m = lam[i] + 1
        cas = V.add(V.add(t1, t2), t3, F(1, 2))
        vec = V.add(cas, vec, -(m * (m + 2) / 2))
    return vec


def primitive_space(V, g, words, lam):
    """Kernel of all positive generators on the span of `words` (a weight space)."""
    col = {w: k for k, w in enumerate(words)}
    eqs = {}
    for x in g.gens:
        if not IsPosD(x):
            continue
        a = g.gidx[x]
        for w in words:
            for u, c in V.act_word(a, w).items():
                eqs.setdefault((a, u), {})[col[w]] = c
    rows = [eqs[k] for k in sorted(eqs)]
    rk, ker = rank_and_kernel(rows, len(words))
    return ker


def check_verma(alpha, rng, n_random, box):
    g = D21Alg(alpha)
    stats = {"pairs": 0, "on": 0, "off": 0}
    for s in SIGNS:
        if not s[0]:
            continue
        beta = tuple(sgnD(b) for b in s)
        words = g.words_of_weight(tuple(-b for b in beta))
        lams = []
        for _ in range(n_random):
            lams.append([F(rng.randint(-30, 30), rng.randint(1, 7)) for _ in range(3)])
        for l in iproduct(range(-box, box + 1), repeat=3):
            lams.append([F(x) for x in l])
        # weights on the hyperplane: solve AtypicalD for one coordinate
        on = []
        for lam in lams[: n_random + 40]:
            lam = list(lam)
            c = cD(alpha)
            k = 0 if c[0] != 0 else 1
            rest = sum(c[i] * (lam[i] + RHO[i]) * sgnD(s[i]) for i in range(3) if i != k)
            lam[k] = -rest / (c[k] * sgnD(s[k])) - RHO[k]
            on.append(lam)
        # integral weights on the hyperplane (when the solved coordinate is integral)
        for l in iproduct(range(-box, box + 1), repeat=2):
            c = cD(alpha)
            lam = [F(0), F(l[0]), F(l[1])]
            rest = sum(c[i] * (lam[i] + RHO[i]) * sgnD(s[i]) for i in (1, 2))
            if c[0] != 0:
                lam[0] = -rest / (c[0] * sgnD(s[0])) - RHO[0]
                on.append(lam)
        for lam in lams + on:
            V = Verma(g, lam)
            ker = primitive_space(V, g, words, lam)
            at = atypD(alpha, lam, s) == 0
            W = W_vector(V, g, lam, s)
            stats["pairs"] += 1
            stats["on" if at else "off"] += 1
            # weight of W
            sh = shiftD(lam, s)
            for i in range(3):
                Hw = V.act(g.gidx[("H", i)], W)
                assert Hw == V.scale(W, sh[i]) or (not W and not Hw), ("weight", s, lam)
            assert W, ("W = 0", alpha, s, lam)
            assert all(w in words for w in W), "W not in the weight space"
            Wprim = all(not V.act(g.gidx[x], W) for x in g.gens if IsPosD(x))
            if at:
                assert len(ker) == 1, ("dim on H", alpha, s, lam, len(ker))
                assert Wprim, ("W not primitive on H", alpha, s, lam)
                k = ker[0]
                wv = [W.get(w, 0) for w in words]
                piv = next(j for j in range(len(words)) if k[j] != 0)
                q = wv[piv] / k[piv]
                assert all(wv[j] == q * k[j] for j in range(len(words))), "W does not span"
            else:
                assert len(ker) == 0, ("dim off H", alpha, s, lam, len(ker))
                assert not Wprim, ("W primitive off H", alpha, s, lam)
    return stats, {s: len(g.words_of_weight(tuple(-sgnD(b) for b in s))) for s in SIGNS if s[0]}


def controls():
    """Deliberately wrong variants of the definitions must fail."""
    global RHO, cD, W_vector
    rng = random.Random(7)
    a = F(2)
    out = []
    # (a) a wrong rho
    saved = RHO
    RHO = [1, 1, 1]
    try:
        check_verma(a, rng, 5, 1)
        out.append("wrong rho: NOT detected")
    except AssertionError as e:
        out.append(f"wrong rho (1,1,1): detected ({e.args[0][0]})")
    RHO = saved
    # (b) constants with c0 + c1 + c2 != 0: the Jacobi identity fails
    savedc = cD
    cD = lambda al: [-al, 1, al]  # noqa: E731
    bad = 0
    for x in BASIS:
        for y in BASIS:
            for z in BASIS:
                def bv(u, v):
                    o = {}
                    for w, c in v.items():
                        add_into(o, brD(a, u, w), c)
                    return o
                tot = bv(x, brD(a, y, z))
                t1 = {}
                for w, c in brD(a, x, y).items():
                    add_into(t1, brD(a, w, z), c)
                add_into(tot, t1, -1)
                add_into(tot, bv(y, brD(a, x, z)), -sgD(x, y))
                if clean(tot):
                    bad += 1
    out.append(f"constants (-alpha, 1, alpha): Jacobi fails on {bad} triples")
    cD = savedc
    # (c) a wrong eigenvalue in facD (lam i - 1 instead of lam i + 1)
    savedW = W_vector

    def W_bad(V, g, lam, s):
        return _W_shift(V, g, lam, s, -1)
    W_vector = W_bad
    try:
        check_verma(a, rng, 5, 1)
        out.append("wrong eigenvalue: NOT detected")
    except AssertionError as e:
        out.append(f"wrong eigenvalue (lam i - 1): detected ({e.args[0][0]})")
    W_vector = savedW
    return out


def _W_shift(V, g, lam, s, d):
    gi = g.gidx
    vec = V.act(gi[("V", tuple(not b for b in s))], V.hwv())
    for i in (2, 1):
        if not s[i]:
            continue
        E, Fi, H = gi[("E", i)], gi[("F", i)], gi[("H", i)]
        cas = V.add(V.add(V.act(E, V.act(Fi, vec)), V.act(Fi, V.act(E, vec))),
                    V.act(H, V.act(H, vec)), F(1, 2))
        m = lam[i] + d
        vec = V.add(cas, vec, -(m * (m + 2) / 2))
    return vec


def main():
    for line in controls():
        log("[controls] " + line)
    check_jacobi_symbolic()
    alphas = [F(2), F(3), F(1, 2), F(-3, 2), F(1), F(5, 7), F(-4)]
    for a in alphas + [F(0), F(-1)]:
        info = check_forms(a)
        log(f"[2] alpha = {a}: invariant forms dim {info['dim']}"
            + (f", det {info['det']}, (eps_i,eps_i) = {[str(x) for x in info['eps']]}, "
               f"ratio {[str(x) for x in info['ratio']]} (expected {[str(-(1 + a)), '1', str(a)]})"
               if info["dim"] == 1 and info["det"] != 0 else
               (f", degenerate (det 0)" if info["dim"] == 1 else "")))
        if info["dim"] == 1 and a not in (0, -1):
            assert info["det"] != 0
            assert info["ratio"] == [-(1 + a), F(1), a]
    for a in alphas:
        info, ratios = check_roots(a)
        log(f"[3] alpha = {a}: roots, positive roots, simple roots eps1-eps2-eps3, 2eps2, 2eps3, "
            f"rho = (-1, 1, 1) ok; 2(lam+rho,beta)-(beta,beta) = const * AtypicalD, consts {ratios}")
    for a in alphas:
        r, rt = compare_with_exc(a)
        log(f"[4] alpha = {a}: brD agrees with exc_algebras.D21 under the diagonal map "
            f"(H, E fixed, F from [E,F]=H, V from the E-action); the odd-odd brackets differ by the "
            f"constant factor {r} (so odd basis scaled by sqrt = {rt})")
    rng = random.Random(4)
    tot = {"pairs": 0, "on": 0, "off": 0}
    for a in alphas + [F(0), F(-1)]:
        st, dims = check_verma(a, rng, 25, 2)
        for k in tot:
            tot[k] += st[k]
        log(f"[5] alpha = {a}: {st['pairs']} pairs (root, lam), {st['on']} on the hyperplane; "
            f"weight-space dims {dict((str(k), v) for k, v in dims.items())}; all statements hold")
    log(f"[5] total: {tot}")


if __name__ == "__main__":
    main()
