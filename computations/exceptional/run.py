"""Singular vectors of the odd positive roots of D(2,1;alpha), G(3), F(4): direct solution and the formula.

    python run.py [CASE ...]        CASE in: D21 D21-b2 D21-b3 G3 F4-i F4-ii F4-iii   (default: all)

Writes results/<CASE>.json and prints one line per root.  Everything is exact (QQ, or QQ(alpha) with
alpha an indeterminate for D(2,1;alpha)); lam is symbolic throughout.  Labels: "computed", not proved.

For each odd positive root beta (see README.md for the statements of the paper that are tested):
  direct:  the PBW basis of U(n^-)_{-beta}; the family w(lam) with [w : m0] = 1 killed by the simple root
           vectors of g_0 (Inv), by top-down elimination with constant pivots over QQ[lam]; the symbol
           criterion (so dim Inv <= 1 for every lam); e_* w = h(lam) u with h = 2(lam+rho,beta) - (beta,beta)
           and u with a non-zero constant coordinate (so Sing = 0 off H, Sing = C w on H); the solution on
           the hyperplane H with all simple root vectors (= w on H); one integral weight on H (kernel 1) and
           one off H (kernel 0), by the kernel of a rational matrix.
  formula: W = prod_i prod_{mu in U_i(-beta), mu != -beta} (Omega_i - c_i(lam + mu)) f_beta v (Definition 8.6),
           and the chain expansion of Proposition 8.10(a); both computed, compared; W = c w; c as in 8.10.
  F(4) (iii) (no formula): the same direct computations; if the constant-pivot elimination fails, the
           generic dimension over the fraction field.
"""
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import random                                                         # noqa: E402

from sage.all__sagemath_singular import QQ, ZZ, PolynomialRing, matrix, gcd  # noqa: E402
from sage.misc.latex import latex                                     # noqa: E402

import algebras as A                                                  # noqa: E402
from scengine import System, Verma                                    # noqa: E402

RES = HERE / "results"
CASES = {
    "D21": dict(make=lambda: A.D21(), name=A.name_D21, lean="Defs/D21.lean", lean_pos=A.lean_pos_D21,
                lean_form=lambda g: (lambda u, v: sum([-(1 + g.K.gen()), 1, g.K.gen()][i] * u[i] * v[i] for i in range(3)))),
    "D21-b2": dict(make=lambda: A.D21(simple=[(-1, 1, -1), (0, 0, 2), (2, 0, 0)]), name=A.name_D21),
    "D21-b3": dict(make=lambda: A.D21(simple=[(-1, -1, 1), (2, 0, 0), (0, 2, 0)]), name=A.name_D21),
    "G3": dict(make=A.G3, name=A.name_G3, lean="Defs/G3.lean", lean_pos=A.lean_pos_G3,
               lean_form=lambda g: (lambda u, v: 2 * u[2] * v[2] - 2 * u[0] * v[0] - 3 * (u[0] * v[1] + u[1] * v[0])
                                    - 6 * u[1] * v[1])),
    "F4-i": dict(make=lambda: A.F4("i"), name=A.name_F4, lean="Defs/F4.lean", lean_pos=A.lean_pos_F4,
                 lean_form=lambda g: (lambda u, v: 4 * (u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) - 3 * u[3] * v[3])),
    "F4-ii": dict(make=lambda: A.F4("ii"), name=A.name_F4),
    "F4-iii": dict(make=lambda: A.F4("iii"), name=A.name_F4, no_formula=True),
}


# ---- display ----------------------------------------------------------------------------------------------
def nice(c):
    """(text, LaTeX) of a polynomial, factored into primitive integral factors when the base is QQ."""
    if c == 0:
        return "0", "0"
    R = c.parent()
    if R.base_ring() is not QQ:
        return str(c), latex(c)
    if c.is_constant():
        return str(c), latex(c)
    F = c.factor()
    unit = QQ(F.unit())
    facs = []
    for f, e in F:
        d = 1
        for x in f.coefficients():
            d = d * QQ(x).denominator() // gcd(d, QQ(x).denominator())
        g_ = gcd([ZZ(QQ(x) * d) for x in f.coefficients()])
        f2 = f * d / g_
        unit *= (QQ(g_) / d) ** e
        if f2.lc() < 0:
            f2, unit = -f2, unit * (-1) ** e
        facs.append((f2, e))
    facs.sort(key=lambda fe: (fe[0].degree(), str(fe[0])))

    def part(f, e, tex):
        t = latex(f) if tex else str(f)
        if len(f.monomials()) > 1 and (len(facs) > 1 or e > 1 or unit != 1):
            t = "(%s)" % t
        return t + (("^{%d}" % e if tex else "^%d" % e) if e > 1 else "")
    bt = "*".join(part(f, e, False) for f, e in facs)
    bl = " ".join(part(f, e, True) for f, e in facs)
    if unit == 1:
        return bt, bl
    if unit == -1:
        return "-" + bt, "-" + bl
    return "%s*%s" % (unit, bt), "%s\\, %s" % (latex(unit), bl)


def exact_div(c, h):
    """c / h in the polynomial ring of c if h divides c, else None.  Over QQ(alpha) the division is done in
    QQ[alpha, lam] after clearing denominators (Gauss: h is primitive in lam, checked)."""
    R = c.parent()
    if R.base_ring() is QQ:
        q, rem = c.quo_rem(h)
        return q if rem == 0 else None
    Kf = R.base_ring()
    P = PolynomialRing(QQ, [str(Kf.gen())] + [str(x) for x in R.gens()])
    a = P.gen(0)

    def lift(f):
        den = 1
        for co in f.coefficients():
            den = den * co.denominator() // gcd(den, co.denominator())
        out = P(0)
        for co, mon in zip(f.coefficients(), f.monomials()):
            num = (co * den).numerator()
            e = mon.exponents()[0]
            m = P(1)
            for x, k in zip(P.gens()[1:], e):
                m *= x ** k
            out += num.subs({num.parent().gen(): a}) * m if num.parent() is not QQ else num * m
        return out, den
    cl, cd = lift(c)
    hl, hd = lift(h)
    q, rem = cl.quo_rem(hl)
    if rem != 0:
        return None
    out = R(0)
    for co, mon in zip(q.coefficients(), q.monomials()):
        e = mon.exponents()[0]
        m = R(Kf.gen() ** e[0])
        for x, k in zip(R.gens(), e[1:]):
            m *= x ** k
        out += co * m
    return out * hd / cd


def prec(c):
    t, l = nice(c)
    return {"text": t, "latex": l}


def word_tex(g, name, w):
    out, k = [], 0
    while k < len(w):
        j = k
        while j < len(w) and w[j] == w[k]:
            j += 1
        gam = tuple(-x for x in g.wt[g.neg[w[k]]])
        out.append("f_{%s}" % name(gam, True) + ("^{%d}" % (j - k) if j - k > 1 else ""))
        k = j
    return " ".join(out) if out else "1"


# ---- the algebra-level data -------------------------------------------------------------------------------
def ideals(g):
    """Simple ideals of [g_0, g_0]: lists of positive roots (basis indices) of g_0, by connectivity."""
    pos0 = [k for k in g.pos if g.degree(g.wt[k]) == 0]
    wts = {g.wt[k] for k in g.roots if g.degree(g.wt[k]) == 0}
    parent = {k: k for k in pos0}

    def find(k):
        while parent[k] != k:
            k = parent[k]
        return k
    for a in pos0:
        for b in pos0:
            s = tuple(x + y for x, y in zip(g.wt[a], g.wt[b]))
            d = tuple(x - y for x, y in zip(g.wt[a], g.wt[b]))
            if a != b and (s in wts or d in wts):
                parent[find(a)] = find(b)
    comps = {}
    for k in pos0:
        comps.setdefault(find(k), []).append(k)
    out = sorted(comps.values(), key=lambda c: min(g.height[k] for k in c) * 0 + min(c))
    return out


def casimir(g, comp):
    """Basis of the ideal (root vectors and coroots), its trace form on g_{-1}, the dual pairs and c_i."""
    gm1 = [k for k in g.neg if g.degree(g.wt[k]) == -1]
    pos = list(comp)
    negs = [g.byweight[tuple(-x for x in g.wt[k])] for k in pos]
    simple_i = [k for k in pos if k in g.simple]
    cor = []
    for k in simple_i:
        kk = g.byweight[tuple(-x for x in g.wt[k])]
        h = g.bracket(k, kk)
        assert set(h) <= set(g.cartan)
        cor.append(h)
    basis = [{k: 1} for k in pos] + [{k: 1} for k in negs] + cor

    def ad(x):
        M = matrix(g.K, len(gm1), len(gm1))
        pos_ = {k: n for n, k in enumerate(gm1)}
        for j, f in enumerate(gm1):
            for k, c in g.br_vec(x, {f: 1}).items():
                M[pos_[k], j] += c
        return M
    ads = [ad(x) for x in basis]
    G = matrix(g.K, len(basis), len(basis), lambda a, b: (ads[a] * ads[b]).trace())
    Gi = G.inverse()
    return dict(pos=pos, negs=negs, simple=simple_i, basis=basis, Gi=Gi, gm1=gm1,
                B=lambda x, y: (ad(x) * ad(y)).trace())


def apply_casimir(V, cas, vec):
    out = {}
    basis, Gi = cas["basis"], cas["Gi"]
    first = [V.act_elt(x, vec) for x in basis]
    for a in range(len(basis)):
        for b in range(len(basis)):
            c = Gi[a, b]
            if c == 0 or not first[b]:
                continue
            for w, x in V.act_elt(basis[a], first[b]).items():
                out[w] = out.get(w, 0) + c * x
    return {w: x for w, x in out.items() if x != 0}


def casimir_value(g, cas, Rf):
    """c_i(mu) as a polynomial in mu (the generators of Rf): the eigenvalue on a highest weight vector."""
    V = Verma(g, list(Rf.gens()))
    res = apply_casimir(V, cas, V.hwv())
    assert set(res) <= {()}
    return res.get((), Rf(0))


# ---- one root ---------------------------------------------------------------------------------------------
def analyse_root(g, case, kb, rng, cas_list, cval, Rf, form, rho, name, no_formula):
    t0 = time.time()
    beta = g.wt[kb]
    r = g.r
    lam = list(Rf.gens())
    out = {"beta": [str(x) for x in beta], "beta_text": name(beta), "beta_latex": name(beta, True),
           "degree": int(g.degree(beta)), "generator": A.label_text(g.labels[kb])}
    fb = g.byweight[tuple(-x for x in beta)]
    out["f_beta"] = A.label_text(g.labels[fb])
    hyp = Rf(2 * form([lam[c] + rho[c] for c in range(r)], beta) - form(beta, beta))
    out["hyperplane"] = {"text": str(hyp), "latex": latex(hyp), "beta_isotropic": form(beta, beta) == 0}
    simple0 = [k for k in g.simple if k != g.simple[0]]
    estar = g.simple[0]
    # -- Inv: killed by the simple root vectors of g_0
    Sy0 = System(g, beta, simple0)
    words = Sy0.words
    out["weight_space_dim"] = len(words)
    out["pbw_words_latex"] = [word_tex(g, name, w) for w in words]
    sym_ok, sym = Sy0.symbol_criterion()
    out["inv_symbol_criterion"] = bool(sym_ok)
    m0 = [w for w in words if all(g.neg[i] in [g.byweight[tuple(-x for x in g.wt[s])] for s in g.simple]
                                  for i in w)]
    m0 = m0[0] if len(m0) == 1 else None
    out["m0_latex"] = word_tex(g, name, m0) if m0 is not None else None
    out["top_degree_words"] = sum(1 for x in words if len(x) == max(len(y) for y in words))
    try:
        if m0 is None:
            raise AssertionError("no PBW word in the simple root vectors (alpha_* would occur more than once)")
        w, res = Sy0.solve_family(Rf, lam)
        out["inv_family_found"] = not res
    except AssertionError as e:
        w, res = None, None
        out["inv_family_found"] = False
        out["inv_family_error"] = str(e)
    if w is not None and not res:
        out["inv_family"] = [{"word_latex": word_tex(g, name, x), **prec(w.get(x, Rf(0)))} for x in words]
        # e_* w = hyp * u
        V = Verma(g, lam)
        ew = V.act(estar, w)
        quot = {x: exact_div(c, hyp) for x, c in ew.items()}
        divisible = all(q is not None for q in quot.values())
        quot = quot if divisible else {}
        const = any(q != 0 and q.is_constant() for q in quot.values())
        out["estar_w_divisible_by_h"] = bool(divisible)
        out["quotient_has_nonzero_constant"] = bool(const)
        out["every_lambda_statement"] = bool(sym_ok and divisible and const)
        # all positive root vectors kill w on H?  (checked below on the hyperplane ring)
    # -- the hyperplane ring and the direct solution with all simple root vectors
    cvar = max(c for c in range(r) if hyp.monomial_coefficient(lam[c]) != 0) if not hyp.is_constant() else None
    a_ = hyp.monomial_coefficient(lam[cvar])
    sol = -(hyp - a_ * lam[cvar]) / a_
    free = [c for c in range(r) if c != cvar]
    SH = PolynomialRing(g.K, [g.coord_names[c] for c in free])
    lamH = [None] * r
    for c, x in zip(free, SH.gens()):
        lamH[c] = x
    phi = Rf.hom([SH(sol.subs({lam[c]: lamH[c] for c in free})) if c == cvar else lamH[c] for c in range(r)], SH)
    lamH[cvar] = phi(lam[cvar])
    out["hyperplane"]["solved"] = "%s = %s" % (g.coord_names[cvar], lamH[cvar])
    SyA = System(g, beta, g.simple)
    sym_all, _ = SyA.symbol_criterion()
    out["sing_symbol_criterion"] = bool(sym_all)
    try:
        vH, resH = SyA.solve_family(SH, lamH)
        out["sing_family_on_H"] = not resH
    except AssertionError as e:
        vH, resH = None, ["elimination failed: %s" % e]
        out["sing_family_on_H"] = False
    if vH is not None and not resH and w is not None and res is not None and not res:
        out["sing_on_H_equals_inv_on_H"] = all(phi(w.get(x, Rf(0))) == vH.get(x, SH(0)) for x in words)
    if w is None or res:
        Ff = Rf.fraction_field()
        Mi0 = Sy0.matrix(Ff, [Ff(x) for x in lam])
        out["generic_dim_inv"] = int(Sy0.ncols - Mi0.rank())
    if vH is None or resH:
        # generic rank over the fraction field of the hyperplane ring
        FH = SH.fraction_field()
        Mx = SyA.matrix(FH, [FH(x) for x in lamH])
        out["generic_nullity_on_H"] = int(SyA.ncols - Mx.rank())
        Mi = SyA.matrix(Rf.fraction_field(), [Rf.fraction_field()(x) for x in lam])
        out["generic_nullity_off_H"] = int(SyA.ncols - Mi.rank())
    # -- numeric points
    for trial in range(20):
        pt = [QQ(rng.randint(-9, 9)) for _ in range(r)]
        pt[cvar] = QQ(sol.subs({lam[c]: pt[c] for c in free})) if g.K is QQ else None
        if pt[cvar] is None or pt[cvar] in ZZ:
            break
    if g.K is QQ:
        D = SyA.matrix(QQ, pt).dense_matrix()
        off = list(pt)
        off[cvar] += 1
        Doff = SyA.matrix(QQ, off).dense_matrix()
        out["point"] = {"lambda": [str(x) for x in pt], "kernel_dim": int(D.ncols() - D.rank()),
                        "off_H_lambda": [str(x) for x in off], "off_H_kernel_dim": int(Doff.ncols() - Doff.rank()),
                        "matrix_size": [D.nrows(), D.ncols()]}
    else:                                                   # D(2,1;alpha): alpha = 2 and one point
        al = QQ(2)
        spec = lambda x: QQ(x.numerator().subs({x.parent().gen(): al}) / x.denominator().subs({x.parent().gen(): al}))
        lam2 = [QQ(rng.randint(-9, 9)) for _ in range(r)]
        a2 = spec(g.K(a_))
        rest = spec(g.K((hyp - a_ * lam[cvar]).subs({lam[c]: lam2[c] for c in free})))
        lam2[cvar] = -rest / a2
        D = matrix(QQ, SyA.nrows, SyA.ncols)
        Doff = matrix(QQ, SyA.nrows, SyA.ncols)
        off = list(lam2)
        off[cvar] += 1
        for (i, j), c in SyA.ent.items():
            vals = {x: v for x, v in zip(SyA.L.gens(), lam2)}
            valo = {x: v for x, v in zip(SyA.L.gens(), off)}
            D[i, j] = spec(g.K(c.subs(vals)))
            Doff[i, j] = spec(g.K(c.subs(valo)))
        out["point"] = {"alpha": "2", "lambda": [str(x) for x in lam2], "kernel_dim": int(D.ncols() - D.rank()),
                        "off_H_lambda": [str(x) for x in off], "off_H_kernel_dim": int(Doff.ncols() - Doff.rank()),
                        "matrix_size": [D.nrows(), D.ncols()]}
    # -- the formula
    if not no_formula and w is not None and not res:
        V = Verma(g, lam)
        gm1 = cas_list[0]["gm1"] if cas_list else [k for k in g.neg if g.degree(g.wt[k]) == -1]
        wts_m1 = [tuple(g.wt[k]) for k in gm1]
        mb = tuple(-x for x in beta)
        Ui = []
        for cas in cas_list:
            sim = [g.wt[k] for k in cas["simple"]]
            Mi = matrix(QQ, [list(s) for s in sim]) if sim else None
            U_ = []
            for mu in wts_m1:
                d = tuple(x - y for x, y in zip(mu, mb))
                if not any(d):
                    U_.append(mu)
                    continue
                try:
                    co = Mi.solve_left(matrix(QQ, [list(d)]))[0]
                except ValueError:
                    continue
                if all(c in ZZ and c >= 0 for c in co):
                    U_.append(mu)
            Ui.append(U_)
        out["U_i"] = [[name(mu, True) for mu in U_] for U_ in Ui]
        sub = lambda P, mu: P.subs({x: lam[c] + mu[c] for c, x in enumerate(Rf.gens())})
        # Casimir product
        vec = V.act(fb, V.hwv())
        nfac = 0
        for i, cas in enumerate(cas_list):
            for mu in Ui[i]:
                if mu == mb:
                    continue
                cmu = sub(cval[i], mu)
                new = apply_casimir(V, cas, vec)
                for x, c in vec.items():
                    new[x] = new.get(x, 0) - cmu * c
                vec = {x: c for x, c in new.items() if c != 0}
                nfac += 1
        Wc = vec
        out["casimir_factors"] = nfac
        # chain expansion (Proposition 8.10(a))
        def chains(i):
            cas = cas_list[i]
            Uset = set(Ui[i])
            res_ = []

            def rec(seq, steps):
                res_.append((list(seq), list(steps)))
                for k in cas["pos"]:
                    nxt = tuple(x + y for x, y in zip(seq[-1], g.wt[k]))
                    if nxt in Uset:
                        rec(seq + [nxt], steps + [k])
            rec([mb], [])
            return res_
        fmu = {tuple(g.wt[k]): k for k in gm1}
        chain_terms = []
        per_ideal = []
        for i, cas in enumerate(cas_list):
            cl = []
            gamma = sub(cval[i], mb)
            for seq, steps in chains(i):
                N = g.K(1)
                for mu, k in zip(seq[:-1], steps):
                    br = g.br_vec({k: 1}, {fmu[mu]: 1})
                    nxt = fmu[tuple(x + y for x, y in zip(mu, g.wt[k]))]
                    N *= br.get(nxt, 0)
                coef = Rf(2 ** len(steps) * N)
                for mu in Ui[i]:
                    if mu not in seq:
                        coef *= gamma - sub(cval[i], mu)
                # e_{-alpha} = dual of e_alpha: (basis vector of -alpha) / B(e_alpha, basis(-alpha))
                letters = []
                for k in steps:
                    kk = g.byweight[tuple(-x for x in g.wt[k])]
                    bval = cas["B"]({k: 1}, {kk: 1})
                    letters.append((kk, 1 / bval))
                skipped = [(mu, gamma - sub(cval[i], mu)) for mu in Ui[i] if mu not in seq]
                cl.append({"weights": seq, "steps": steps, "N": N, "coef": coef, "letters": letters,
                           "skipped": skipped, "ideal": i})
            per_ideal.append(cl)
        import itertools
        Wch = {}
        nonzero = 0
        for combo in itertools.product(*per_ideal):
            coef = Rf(1)
            letters = []
            final = list(mb)
            for ch in combo:
                coef *= ch["coef"]
                letters += ch["letters"]
                final = [x + y - z for x, y, z in zip(final, ch["weights"][-1], mb)]
            if coef == 0:
                continue
            nonzero += 1
            vec = V.act(fmu[tuple(final)], V.hwv())
            sc = g.K(1)
            for kk, s in reversed(letters):
                vec = V.act(kk, vec)
                sc *= s
            for x, c in vec.items():
                Wch[x] = Wch.get(x, 0) + coef * sc * c
            chain_terms.append({"coefficient": coef, "letters": letters, "final": tuple(final), "scalar": sc,
                                "weights": [ch["weights"] for ch in combo], "steps": [ch["steps"] for ch in combo],
                                "N": [ch["N"] for ch in combo], "parts": list(combo)})
        Wch = {x: c for x, c in Wch.items() if c != 0}
        out["chains"] = len(chain_terms)
        out["chains_total"] = int(len(list(itertools.product(*per_ideal))))
        out["casimir_equals_chains"] = (Wc == Wch)
        c = Wc.get(m0, Rf(0))
        out["c"] = prec(c)
        out["c_constant"] = bool(c.is_constant())
        out["W_equals_c_w"] = all(Wc.get(x, Rf(0)) == c * w.get(x, Rf(0)) for x in words)
        if not c.is_constant():
            # F(4) (i): c = K (lam + rho_so7, beta-bar), and d_beta W = K (beta-bar, beta-bar) w on c = 0
            rso7 = [QQ(5) / 2, QQ(3) / 2, QQ(1) / 2]
            bb = beta[:3]
            lin = sum((lam[a] + rso7[a]) * bb[a] for a in range(3))
            Kc = c / lin
            out["K"] = str(Kc)
            out["c_is_K_times_form"] = bool(Kc in g.K and (c - QQ(Kc) * lin) == 0) if Kc in g.K else False
            if out["c_is_K_times_form"]:
                Kc = QQ(Kc)
                dW = {x: sum(beta[cc] * Wc.get(x, Rf(0)).derivative(lam[cc]) for cc in range(r)) for x in words}
                cv = max(cc for cc in range(r) if c.monomial_coefficient(lam[cc]) != 0)
                a2 = c.monomial_coefficient(lam[cv])
                s2 = -(c - a2 * lam[cv]) / a2
                rest = lambda P: P.subs({lam[cv]: s2})
                bbn = sum(x * x for x in bb)
                out["beta_bar_norm"] = str(bbn)
                out["derivative_check"] = all(rest(dW[x]) == rest(Kc * bbn * w.get(x, Rf(0))) for x in words)
                out["W_zero_on_c_zero"] = all(rest(Wc.get(x, Rf(0))) == 0 for x in words)
        out["_Ui"] = Ui
        out["_mb"] = mb
        out["_W"] = Wc
        out["_w"] = w
        out["_chains"] = chain_terms
    out["seconds"] = round(time.time() - t0, 2)
    return out


def analyse(case):
    spec = CASES[case]
    t0 = time.time()
    g = spec["make"]()
    name = spec["name"]
    head = {"case": case, "algebra": g.name, "dim": g.dim, "rank": g.r, "base_field": str(g.K),
            "simple_roots": [name(s) for s in g.simple_wts],
            "simple_roots_latex": [name(s, True) for s in g.simple_wts],
            "coordinates": g.coord_names}
    head["jacobi_failures"] = g.check_jacobi()
    forms = g.invariant_form()
    head["invariant_forms_dim"] = len(forms)
    form = g.weight_form(forms[0])
    rho = g.rho()
    head["rho"] = [str(x) for x in rho]
    if spec.get("lean_pos"):
        head["positive_roots_equal_lean_IsPos"] = all((k in g.pos) == spec["lean_pos"](g.labels[k]) for k in g.roots)
    if spec.get("lean_form"):
        lf = spec["lean_form"](g)
        e = [tuple(1 if a == b else 0 for a in range(g.r)) for b in range(g.r)]
        M1 = matrix(g.K, g.r, g.r, lambda a, b: form(e[a], e[b]))
        M2 = matrix(g.K, g.r, g.r, lambda a, b: lf(e[a], e[b]))
        ratio = [M1[a, b] / M2[a, b] for a in range(g.r) for b in range(g.r) if M2[a, b] != 0]
        head["form_proportional_to_lean"] = bool(len(set(ratio)) == 1 and all(M1[a, b] == 0 for a in range(g.r)
                                                                            for b in range(g.r) if M2[a, b] == 0))
    degs = {k: g.degree(g.wt[k]) for k in g.roots}
    head["grading_G1"] = all((g.par[k] == 1) == (degs[k] % 2 == 1) for k in g.roots)
    head["grading_G2"] = all(abs(degs[k]) <= 2 for k in g.roots)
    head["max_degree"] = int(max(degs.values()))
    no_formula = spec.get("no_formula", False)
    Rf = PolynomialRing(g.K, g.coord_names)
    comps = ideals(g)
    head["g0_ideals"] = [[name(g.wt[k], True) for k in comp] for comp in comps]
    cas_list = [casimir(g, comp) for comp in comps] if not no_formula else []
    cval = [casimir_value(g, cas, Rf) for cas in cas_list]
    head["casimir_values"] = [prec(c) for c in cval]
    head["g_minus1_weights"] = [name(g.wt[k], True) for k in g.neg if degs[k] == -1]
    rng = random.Random(20261119)
    roots = []
    odd_pos = sorted([k for k in g.pos if g.par[k]], key=lambda k: (g.height[k], g.wt[k]))
    for kb in odd_pos:
        res = analyse_root(g, case, kb, rng, cas_list, cval, Rf, form, rho, name, no_formula)
        roots.append(res)
        print("%-7s beta=%-24s deg %d dim %3d inv-sym %s inv %s every-lam %s | H: sing %s %s %s | pt ker %s off %s"
              " | formula: factors %s chains %s/%s cas=chain %s c=%s W=cw %s %s  (%.1fs)" % (
                  case, res["beta_text"], res["degree"], res["weight_space_dim"], res.get("inv_symbol_criterion"),
                  res.get("inv_family_found"), res.get("every_lambda_statement"), res.get("sing_family_on_H"),
                  res.get("generic_nullity_on_H", ""), res.get("generic_dim_inv", ""), res["point"]["kernel_dim"],
                  res["point"]["off_H_kernel_dim"],
                  res.get("casimir_factors"), res.get("chains"), res.get("chains_total"),
                  res.get("casimir_equals_chains"), res.get("c", {}).get("text"), res.get("W_equals_c_w"),
                  ("K=%s c=K(x,bb) %s dW=K(bb,bb)w %s" % (res.get("K"), res.get("c_is_K_times_form"),
                                                          res.get("derivative_check"))) if "K" in res else "",
                  res["seconds"]), flush=True)
    head["seconds"] = round(time.time() - t0, 2)
    return g, head, roots


def strip(roots):
    return [{k: v for k, v in r.items() if not k.startswith("_")} for r in roots]


def main():
    RES.mkdir(exist_ok=True)
    cases = sys.argv[1:] or list(CASES)
    for case in cases:
        g, head, roots = analyse(case)
        head["roots"] = strip(roots)
        (RES / ("%s.json" % case)).write_text(json.dumps(head, indent=1, ensure_ascii=False, default=str))
        print("%s: %d roots, %.1f s, jacobi failures %d, forms %d" % (case, len(roots), head["seconds"],
                                                                    head["jacobi_failures"], head["invariant_forms_dim"]))


if __name__ == "__main__":
    main()
