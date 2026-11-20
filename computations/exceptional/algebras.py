"""D(2,1;alpha), G(3), F(4) as bracket tables, transcribed from the trusted Lean definitions.

  lean/OddSingularVector/Defs/D21.lean   (brD: the brackets are listed there)
  lean/OddSingularVector/Defs/G3.lean    (G_2 inside so(7) = osp(7|0) of Defs/OSP.lean, sl(2), C^7 (x) C^2)
  lean/OddSingularVector/Defs/F4.lean    (so(7), sl(2), spin module (x) C^2)

Same basis, same names, same Cartan basis and weight coordinates as the Lean files (`lam i` there is
`lam[i]` here).  The bracket of two basis elements is computed exactly as the Lean relations state it:
commutators of matrices written in the basis, the actions on the odd part, and the odd-odd brackets
by the moment maps (solved from their trace conditions).  Nothing else is typed in.

The Borel subalgebras are given by their simple roots (paper, Table 3, alpha_* first): `BORELS`.
For the Lean rows the positive roots computed from the simple roots are checked against `IsPosD`,
`IsPosG`, `IsPosF`.
"""
import itertools

from sage.all__sagemath_singular import QQ, FractionField, PolynomialRing, matrix, vector

from scengine import SCAlgebra


# ---- so(7) = osp(7|0): `mat K true` of Defs/OSP.lean with N = 0, M = 3 --------------------------------
# basis of C^7: u(a) = some (false, a) -> a, v(a) = some (true, a) -> 3 + a, z = none -> 6
U = lambda a: a
Vv = lambda a: 3 + a
Z = 6


def E(*entries):
    m = {}
    for (i, j, c) in entries:
        m[(i, j)] = m.get((i, j), 0) + QQ(c)
    return {k: x for k, x in m.items() if x != 0}


def mat7(g):
    """mat K true for N = 0: sigT = tauP = tauQ = rhoP = -1, and Rm a = E[v a, z] - E[z, u a]."""
    if g[0] == "T":
        _, a, b = g
        return E((U(a), U(b), 1), (Vv(b), Vv(a), -1))
    if g[0] == "P":
        _, a, b = g
        return E((U(a), Vv(b), 1), (U(b), Vv(a), -1))
    if g[0] == "Q":
        _, a, b = g
        return E((Vv(a), U(b), 1), (Vv(b), U(a), -1))
    if g[0] == "Rp":
        return E((U(g[1]), Z, 1), (Z, Vv(g[1]), -1))
    if g[0] == "Rm":
        return E((Vv(g[1]), Z, 1), (Z, U(g[1]), -1))
    raise ValueError(g)


def madd(*terms):
    out = {}
    for c, M in terms:
        for k, x in M.items():
            out[k] = out.get(k, 0) + c * x
    return {k: x for k, x in out.items() if x != 0}


def mmul(A, B):
    out = {}
    byrow = {}
    for (j, k), b in B.items():
        byrow.setdefault(j, []).append((k, b))
    for (i, j), a in A.items():
        for k, b in byrow.get(j, ()):
            out[(i, k)] = out.get((i, k), 0) + a * b
    return {k: x for k, x in out.items() if x != 0}


def comm(A, B):
    return madd((1, mmul(A, B)), (-1, mmul(B, A)))


def trace(A):
    return sum((x for (i, j), x in A.items() if i == j), QQ(0))


def in_basis(M, basis_mats, size):
    """Coefficients c with M = sum c_k basis_mats[k] (unique; raises if impossible)."""
    keys = [(i, j) for i in range(size) for j in range(size)]
    A = matrix(QQ, [[B.get(k, 0) for B in basis_mats] for k in keys])
    b = vector(QQ, [M.get(k, 0) for k in keys])
    c = A.solve_right(b)
    assert A * c == b
    return list(c)


def bW7(p, q):
    """The so(7)-invariant symmetric form on C^7: b(e_a, e_{-a}) = 1 = b(e_0, e_0)."""
    if p == Z and q == Z:
        return QQ(1)
    if p != Z and q != Z and p % 3 == q % 3 and (p < 3) != (q < 3):
        return QQ(1)
    return QQ(0)


# ---- the sl(2) of delta (G(3), F(4)): `false` is v_+ -----------------------------------------------------
def psi(d, e):
    return QQ(1) if (d is False and e is True) else (QQ(-1) if (d is True and e is False) else QQ(0))


def sgn(d):
    return QQ(-1) if d else QQ(1)


def mom2(d, e):
    """mu_2(+,+) = -E, mu_2(-,-) = F, mu_2(+,-) = mu_2(-,+) = H/2."""
    if d is False and e is False:
        return {"E": QQ(-1)}
    if d is True and e is True:
        return {"F": QQ(1)}
    return {"H": QQ(1) / 2}


def sl2_brackets(br, idx):
    E_, F_, H_ = idx("E"), idx("F"), idx("H")
    br[(H_, E_)] = {E_: 2}
    br[(E_, H_)] = {E_: -2}
    br[(H_, F_)] = {F_: -2}
    br[(F_, H_)] = {F_: 2}
    br[(E_, F_)] = {H_: 1}
    br[(F_, E_)] = {H_: -1}


def sl2_on_odd(A, d):
    """[A, e_p (x) v_d] = e_p (x) (A v_d): returns (scalar, new d) or None."""
    if A == "E":
        return (QQ(1), False) if d else None
    if A == "F":
        return None if d else (QQ(1), True)
    return (sgn(d), d)


def build_from_parts(name, K, even_labels, even_mats, size, odd_vecs, act, form_odd, c7, c2, extra_cartan, simple,
                     coord_names):
    """Common construction for G(3) and F(4): even part = span of `even_mats` (on C^7) + sl(2), odd part
    `odd_vecs` (x) C^2 with the action `act(x)` (matrix on odd_vecs) of the matrix part, odd-odd bracket
    c7 * psi * mu_7 + c2 * form * mu_2, mu_7 solved from tr(X mu_7(s, t)) = form_odd(act(X) s, t)."""
    labels = [("G", l) for l in even_labels] + ["E", "F", "H"] + \
             [("V", s, d) for s in odd_vecs for d in (False, True)]
    index = {l: i for i, l in enumerate(labels)}
    idx = lambda l: index[l]
    br = {}
    n7 = len(even_labels)
    for a in range(n7):
        for b in range(n7):
            c = in_basis(comm(even_mats[a], even_mats[b]), even_mats, size)
            br[(a, b)] = {k: x for k, x in enumerate(c) if x != 0}
    sl2_brackets(br, idx)
    acts = [act(a) for a in range(n7)]                    # {(t, s): value}: X . s = sum_t value * t
    for a in range(n7):
        for si, s in enumerate(odd_vecs):
            for d in (False, True):
                out = {}
                for (ti, sj), x in acts[a].items():
                    if sj == si:
                        out[idx(("V", odd_vecs[ti], d))] = out.get(idx(("V", odd_vecs[ti], d)), 0) + x
                br[(a, idx(("V", s, d)))] = out
                br[(idx(("V", s, d)), a)] = {k: -x for k, x in out.items()}
    for A in ("E", "F", "H"):
        for s in odd_vecs:
            for d in (False, True):
                r = sl2_on_odd(A, d)
                out = {idx(("V", s, r[1])): r[0]} if r else {}
                br[(idx(A), idx(("V", s, d)))] = out
                br[(idx(("V", s, d)), idx(A))] = {k: -x for k, x in out.items()}
    # mu_7(s, t): the element Z of the matrix part with tr(X Z) = form_odd(X s, t) for all basis X
    G = matrix(QQ, n7, n7, lambda a, b: trace(mmul(even_mats[a], even_mats[b])))
    Gi = G.inverse()
    nodd = len(odd_vecs)
    for si, s in enumerate(odd_vecs):
        for ti, t in enumerate(odd_vecs):
            rhs = vector(QQ, [sum(acts[y].get((ri, si), 0) * form_odd(ri, ti) for ri in range(nodd))
                              for y in range(n7)])
            cz = Gi * rhs                                   # sum_b G[y, b] c_b = rhs_y
            for d in (False, True):
                for e in (False, True):
                    out = {}
                    pd = psi(d, e)
                    if pd != 0:
                        for b in range(n7):
                            if cz[b] != 0:
                                out[b] = out.get(b, 0) + c7 * pd * cz[b]
                    fo = form_odd(si, ti)
                    if fo != 0:
                        for A, x in mom2(d, e).items():
                            out[idx(A)] = out.get(idx(A), 0) + c2 * fo * x
                    br[(idx(("V", s, d)), idx(("V", t, e)))] = {k: x for k, x in out.items() if x != 0}
    cartan = [idx(("G", l)) for l in extra_cartan] + [idx("H")]
    g = SCAlgebra(name, K, labels, [0] * (n7 + 3) + [1] * (2 * nodd), cartan, br, simple, coord_names)
    return g


# ---- D(2,1;alpha) -----------------------------------------------------------------------------------------
def D21(alpha=None, simple=None):
    """Defs/D21.lean.  alpha=None: over QQ(alpha) with alpha an indeterminate."""
    if alpha is None:
        K = FractionField(PolynomialRing(QQ, "alpha"))
        al = K.gen()
    else:
        K = QQ
        al = QQ(alpha)
    c = [-(1 + al), K(1), al]
    S = list(itertools.product((True, False), repeat=3))         # s = (s0, s1, s2); True = v_+
    labels = [("E", i) for i in range(3)] + [("F", i) for i in range(3)] + [("H", i) for i in range(3)] + \
             [("V", s) for s in S]
    index = {l: n for n, l in enumerate(labels)}
    ix = lambda l: index[l]
    psiD = lambda a, b: K(1) if (a and not b) else (K(-1) if (b and not a) else K(0))
    sg = lambda b: K(1) if b else K(-1)
    br = {}
    for i in range(3):
        for j in range(3):
            if i == j:
                br[(ix(("H", i)), ix(("E", j)))] = {ix(("E", j)): 2}
                br[(ix(("H", i)), ix(("F", j)))] = {ix(("F", j)): -2}
                br[(ix(("E", i)), ix(("H", j)))] = {ix(("E", i)): -2}
                br[(ix(("F", i)), ix(("H", j)))] = {ix(("F", i)): 2}
                br[(ix(("E", i)), ix(("F", j)))] = {ix(("H", i)): 1}
                br[(ix(("F", i)), ix(("E", j)))] = {ix(("H", i)): -1}
    upd = lambda s, i, b: tuple(b if k == i else s[k] for k in range(3))
    for s in S:
        v = ix(("V", s))
        for i in range(3):
            br[(ix(("H", i)), v)] = {v: sg(s[i])}
            br[(v, ix(("H", i)))] = {v: -sg(s[i])}
            if not s[i]:
                br[(ix(("E", i)), v)] = {ix(("V", upd(s, i, True))): 1}
                br[(v, ix(("E", i)))] = {ix(("V", upd(s, i, True))): -1}
            else:
                br[(ix(("F", i)), v)] = {ix(("V", upd(s, i, False))): 1}
                br[(v, ix(("F", i)))] = {ix(("V", upd(s, i, False))): -1}
        for t in S:
            out = {}
            for i in range(3):
                co = c[i]
                for j in range(3):
                    if j != i:
                        co *= psiD(s[j], t[j])
                if co == 0:
                    continue
                if s[i] and t[i]:
                    m = {ix(("E", i)): 2}
                elif not s[i] and not t[i]:
                    m = {ix(("F", i)): -2}
                else:
                    m = {ix(("H", i)): -1}
                for k, x in m.items():
                    out[k] = out.get(k, 0) + co * x
            br[(v, ix(("V", t)))] = {k: x for k, x in out.items() if x != 0}
    cartan = [ix(("H", i)) for i in range(3)]
    simple = simple or [(1, -1, -1), (0, 2, 0), (0, 0, 2)]
    name = "D(2,1;%s)" % ("alpha" if alpha is None else alpha)
    return SCAlgebra(name, K, labels, [0] * 9 + [1] * 8, cartan, br, simple, ["l0", "l1", "l2"])


def lean_pos_D21(label):
    if label[0] == "E":
        return True
    if label[0] in ("F", "H"):
        return False
    return label[1][0] is True


# ---- G(3) -------------------------------------------------------------------------------------------------
W7 = [(False, a) for a in range(3)] + [(True, a) for a in range(3)] + [None]   # positions 0..6


def g2_labels():
    out = [("L", a, b) for a in range(3) for b in range(3) if a != b]
    out += [("S", b, a) for b in (False, True) for a in range(3)]
    out += [("K", 0), ("K", 1)]
    return out


def matG2(l):
    if l[0] == "L":
        return mat7(("T", l[1], l[2]))
    if l[0] == "S":
        _, b, a = l
        if not b:
            return madd((1, mat7(("Rp", a))), (1, mat7(("Q", (a + 1) % 3, (a + 2) % 3))))
        return madd((1, mat7(("Rm", a))), (QQ(1) / 2, mat7(("P", (a + 1) % 3, (a + 2) % 3))))
    if l[1] == 0:
        return madd((2, mat7(("T", 0, 0))), (-1, mat7(("T", 1, 1))), (-1, mat7(("T", 2, 2))))
    return madd((1, mat7(("T", 1, 1))), (-1, mat7(("T", 0, 0))))


def G3(simple=None):
    labs = g2_labels()
    mats = [matG2(l) for l in labs]

    def act(a):                         # C^7 position q <- p: entry (q, p) of the matrix
        return {(q, p): x for (q, p), x in mats[a].items()}
    form = lambda p, q: bW7(p, q)
    simple = simple or [(-1, 0, 1), (2, -1, 0), (-3, 2, 0)]          # delta + eps3, eps1, eps2 - eps1
    return build_from_parts("G(3)", QQ, labs, mats, 7, W7, act, form, QQ(3), QQ(-2),
                            [("K", 0), ("K", 1)], simple, ["l0", "l1", "l2"])


def lean_pos_G3(label):
    if label in ("E",):
        return True
    if label in ("F", "H"):
        return False
    if label[0] == "V":
        return label[2] is False
    l = label[1]
    if l[0] == "L":
        return (l[1], l[2]) in ((1, 0), (0, 2), (1, 2))
    if l[0] == "S":
        return (l[1] is False and l[2] != 2) or (l[1] is True and l[2] == 2)
    return False


# ---- F(4) -------------------------------------------------------------------------------------------------
SPIN = list(itertools.product((False, True), repeat=3))           # s = (s0, s1, s2); True: e_a is a factor


def b7_labels():
    out = [("T", a, b) for a in range(3) for b in range(3)]
    out += [("P", a, b) for a in range(3) for b in range(3) if a < b]
    out += [("Q", a, b) for a in range(3) for b in range(3) if a < b]
    out += [("Rp", a) for a in range(3)] + [("Rm", a) for a in range(3)]
    return out


def wedge(l):
    if l[0] == "T":
        return U(l[1]), Vv(l[2])
    if l[0] == "P":
        return U(l[1]), U(l[2])
    if l[0] == "Q":
        return Vv(l[1]), Vv(l[2])
    if l[0] == "Rp":
        return U(l[1]), Z
    return Vv(l[1]), Z


def cre(a):
    out = {}
    for si, s in enumerate(SPIN):
        if not s[a]:
            t = tuple(True if k == a else s[k] for k in range(3))
            out[(SPIN.index(t), si)] = QQ((-1) ** sum(1 for b in range(a) if s[b]))
    return out


def gam(p):
    if p == Z:
        return {(si, si): QQ((-1) ** sum(s)) for si, s in enumerate(SPIN)}
    if p < 3:
        return {k: 2 * x for k, x in cre(p).items()}
    return {(j, i): x for (i, j), x in cre(p - 3).items()}


def spin(l):
    u, v = wedge(l)
    return {k: x / 4 for k, x in comm(gam(u), gam(v)).items()}


def omF(si, ti):
    s, t = SPIN[si], SPIN[ti]
    if t == tuple(not x for x in s):
        return QQ((-1) ** (int(s[0]) + int(s[2])))
    return QQ(0)


BORELS_F4 = {
    "i": [(-QQ(1) / 2, -QQ(1) / 2, -QQ(1) / 2, 1), (1, -1, 0, 0), (0, 1, -1, 0), (0, 0, 1, 0)],
    "ii": [(QQ(1) / 2, -QQ(1) / 2, -QQ(1) / 2, -1), (0, 0, 0, 2), (0, 1, -1, 0), (0, 0, 1, 0)],
    "iii": [(-QQ(1) / 2, QQ(1) / 2, QQ(1) / 2, -1), (0, 0, 0, 2), (1, -1, 0, 0), (0, 1, -1, 0)],
}


def F4(borel="i"):
    labs = b7_labels()
    mats = [mat7(l) for l in labs]
    spins = [spin(l) for l in labs]
    act = lambda a: spins[a]
    return build_from_parts("F(4)", QQ, labs, mats, 7, SPIN, act, omF, QQ(4), QQ(-3),
                            [("T", 0, 0), ("T", 1, 1), ("T", 2, 2)], BORELS_F4[borel], ["l0", "l1", "l2", "l3"])


def lean_pos_F4(label):
    if label == "E":
        return True
    if label in ("F", "H"):
        return False
    if label[0] == "V":
        return label[2] is False
    l = label[1]
    return (l[0] == "T" and l[1] < l[2]) or l[0] in ("P", "Rp")


# ---- weights in the delta / epsilon notation ---------------------------------------------------------------
def _fmt(terms, latex):
    """terms: list of (coefficient, symbol) -> '2\\delta - \\epsilon_1' style."""
    out = ""
    for c, sym in terms:
        if c == 0:
            continue
        a = abs(c)
        if latex:
            co = "" if a == 1 else ("\\tfrac{%d}{%d}" % (a.numerator(), a.denominator()) if a.denominator() != 1
                                    else str(a))
        else:
            co = "" if a == 1 else str(a)
        out += (" - " if c < 0 else " + ") + co + sym
    out = out.strip()
    if out.startswith("+ "):
        out = out[2:]
    elif out.startswith("- "):
        out = "-" + out[2:]
    return out or "0"


def name_D21(w, latex=False):
    sym = ["\\epsilon_{%d}" % (i + 1) if latex else "e%d" % (i + 1) for i in range(3)]
    return _fmt(list(zip(w, sym)), latex)


EPS_G = {0: (2, -1, 0), 1: (-1, 1, 0), 2: (-1, 0, 0)}


def name_G3(w, latex=False):
    d = QQ(w[2])
    x = (QQ(w[0]), QQ(w[1]))
    eps = lambda i: "\\epsilon_{%d}" % (i + 1) if latex else "e%d" % (i + 1)
    cands = [((0, 0), [])]
    for i in range(3):
        cands.append(((EPS_G[i][0], EPS_G[i][1]), [(1, eps(i))]))
        cands.append(((-EPS_G[i][0], -EPS_G[i][1]), [(-1, eps(i))]))
        for j in range(3):
            if i != j:
                cands.append(((EPS_G[i][0] - EPS_G[j][0], EPS_G[i][1] - EPS_G[j][1]), [(1, eps(i)), (-1, eps(j))]))
    terms = None
    for v, t in cands:
        if (QQ(v[0]), QQ(v[1])) == x:
            terms = t
            break
    if terms is None:                                          # general weight: in eps1, eps2
        M = matrix(QQ, [[2, -1], [-1, 1]])
        c = M.solve_left(vector(QQ, x))
        terms = [(c[0], eps(0)), (c[1], eps(1))]
    return _fmt([(d, "\\delta" if latex else "d")] + terms, latex)


def name_F4(w, latex=False):
    eps = ["\\epsilon_{%d}" % (i + 1) if latex else "e%d" % (i + 1) for i in range(3)]
    d = QQ(w[3]) / 2
    co = [QQ(w[0]), QQ(w[1]), QQ(w[2])]
    if d.denominator() == 2 or any(c.denominator() == 2 for c in co):
        inner = _fmt([(2 * d, "\\delta" if latex else "d")] + list(zip([2 * c for c in co], eps)), latex)
        return ("\\tfrac{1}{2}(%s)" if latex else "(%s)/2") % inner
    return _fmt([(d, "\\delta" if latex else "d")] + list(zip(co, eps)), latex)


def label_text(l):
    """A short text for a basis label."""
    if isinstance(l, str):
        return l
    if l[0] == "V" and len(l) == 2:
        return "V(%s)" % "".join("+" if b else "-" for b in l[1])
    if l[0] == "V":
        p, d = l[1], l[2]
        if isinstance(p, tuple) and len(p) == 3 and all(isinstance(x, bool) for x in p):
            ps = "".join("1" if x else "0" for x in p)
        elif p is None or p == Z:
            ps = "e0"
        else:
            ps = str(p)
        return "V(%s,%s)" % (ps, "-" if d else "+")
    if l[0] == "G":
        return "G" + str(l[1]).replace(" ", "")
    return str(l).replace(" ", "")
