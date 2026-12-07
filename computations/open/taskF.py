"""Task F (request of 2026-12-07): even positive roots gamma on the hyperplane 2 (Lambda, gamma) = (gamma, gamma)
(k = 1), Lambda = lam + rho.

    python3 taskF.py f1                                  G(3), Borel [3]: the two weights of task C, two code paths
    python3 taskF.py list KIND [ALPHA]                   Borel subalgebras, even positive roots, weight-space sizes
    python3 taskF.py strat KIND [ALPHA] [--borels i,j] [--part i/k] [--budget S] [--json FILE]

KIND = G3, F4 or D21 (D21 needs ALPHA, a rational number).  The algebras, coordinates and the numbering
[k] of the Borel subalgebras are those of taskC.py (G(3): eps1 = (1,0,0), eps2 = (-1,1,0), eps3 = (0,-1,0),
delta = (0,0,1)); for D(2,1;alpha) the coordinates of exc_algebras.D21 are (eps2, eps3, eps1)-coefficients.

f1.  At Lambda = eps1 + delta/2 and Lambda = eps2 + delta/2 (Borel [3], simple roots eps1-eps2, eps2-delta,
delta), beta = -eps3+delta, lam = Lambda - rho, mu = lam - delta, gamma = beta - delta = -eps3 (even):
dim Sing_beta(lam) and dim Sing_gamma(mu), by
  path 1: osvlib (Borel of the closure under odd reflections, PBW order of superpbw, conditions e_a w = 0 for
          the simple roots a, rank by Gaussian elimination over Fractions);
  path 2: a separate build of G(3) (exc_algebras.G3 with pbw="odd-first", its own bracket table), the positive
          system defined by a height functional with value 1 on eps1-eps2, eps2-delta, delta, the reversed
          PBW order, conditions e_a w = 0 for EVERY positive root a, rank by sympy DomainMatrix over QQ.
Also: f_delta v is singular in M(lam); mu lies on H_gamma (k = 1); the map M(mu) -> M(lam), u v' -> u f_delta v,
sends Sing_gamma(mu) injectively into Sing_beta(lam) (checked on the computed bases).

strat.  For every chosen Borel subalgebra and every even positive root gamma: the exact stratification of
dim Sing_gamma on H_gamma (osvlib.stratify_on_hyperplane, as in tasks A and C).  Verdicts:
  HOLDS = dim 1 on all of H_gamma;  FAILS = dim >= 2 somewhere (components given);  ZERO = dim 0 somewhere
  (components given).  The generic dimension is also computed at two random rational points of H_gamma.
For each component with dim >= 2: equations in (Lambda, x), generic dim Sing, and at one random point the
dimensions of Sing cap N_a = U(n^-) f_a v for the odd simple roots a with f_a v singular.
"""
import json
import random
import sys
import time
from fractions import Fraction as F

from osvlib import (log, exc_algebra, stratify_on_hyperplane, maximal, aff_in_pairings, PointData, Affine,
                    rank_of)
from taskC import setup as setup_c, describe_borels, frac


# =================================================================================================
# algebras
# =================================================================================================
def setup(kind, alpha=None):
    if kind in ("G3", "F4"):
        return setup_c(kind)
    A = exc_algebra("D21", F(alpha))
    names = ["e1", "e2", "e3"]
    # weight (a, b, c) = a eps2 + b eps3 + c eps1  (exc_algebras.D21: sl_2 of eps_2, of eps_3, of eps_1)

    def fmt(w):
        a, b, c = (F(x) for x in w)
        coeff = (c / 1, a, b)                    # eps1, eps2, eps3 ; roots: (+-1, +-1, +-1) or 2 eps_i
        s = ""
        for x, n in zip(coeff, names):
            if x:
                s += ("+" if x > 0 else "-") + ("" if abs(x) == 1 else frac(abs(x))) + n
        return s.lstrip("+") or "0"
    A._fmt = fmt
    A.refs = (names, [(0, 0, 1), (1, 0, 0), (0, 1, 0)])
    return A


def even_positive(B):
    return [tuple(B.g.wt[a]) for a in B.g.pos if B.g.par[a] == 0]


def on_H(A, B, lam, gamma):
    Lam = [F(x) + y for x, y in zip(lam, B.rho)]
    return 2 * A.form(Lam, gamma) == A.form(gamma, gamma)


# =================================================================================================
# f1
# =================================================================================================
def path2_build():
    """G(3) from a separate build, Borel [3] by a height functional, reversed PBW order"""
    import exc_algebras as X
    from superpbw import LieSuperalgebra
    g0 = X.G3(log=lambda *a: None, pbw="odd-first")
    S3 = [(2, -1, 0), (-1, 1, -1), (0, 0, 1)]          # eps1-eps2, eps2-delta, delta
    # h with h . s = 1 for the three simple roots
    M = [[F(x) for x in s] + [F(1)] for s in S3]
    n = 3
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c] != 0)
        M[c], M[p] = M[p], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    h = tuple(M[i][n] for i in range(n))
    roots_w = [tuple(g0.wt[a]) for a in range(g0.rank, g0.dim)]
    assert all(sum(x * y for x, y in zip(h, w)) != 0 for w in roots_w)

    class Alt(LieSuperalgebra):
        def bracket(self, a, b):
            return g0._br.get((a, b), {})

    def is_pos(w):
        return sum(x * y for x, y in zip(h, w)) > 0
    cartan = [(g0.names[a], None) for a in range(g0.rank)]
    roots = [(g0.names[a], None, g0.par[a], tuple(g0.wt[a])) for a in range(g0.rank, g0.dim)]
    # reversed order: largest |root| first
    g = Alt("G(3) path 2", None, cartan, roots, is_pos,
            neg_key=lambda nm, w: (-sum(abs(x) for x in w), tuple(-x for x in w)))
    g.ht_vec = h
    simple = {tuple(g.wt[a]) for a in g.simple_roots()}
    assert simple == set(S3), "path 2: simple roots %s" % simple
    half = F(1, 2)
    rho = [sum(((half if g.par[a] == 0 else -half) * F(g.wt[a][i]) for a in g.pos), F(0)) for i in range(3)]
    return g0, g, rho


def path2_dim(g, lam, beta):
    from superpbw import Verma
    from sympy.polys.domains import QQ
    from sympy.polys.matrices import DomainMatrix
    V = Verma(g, [F(x) for x in lam])
    words = g.words_of_weight(tuple(-x for x in beta))
    col = {w: i for i, w in enumerate(words)}
    rows = {}
    for a in g.pos:                                # every positive root vector
        for w in words:
            for u, x in V.act_word(a, w).items():
                rows.setdefault((a, u), {})[col[w]] = x
    if not words:
        return 0, 0, 0
    mat = [[QQ(int(F(r.get(c, 0)).numerator), int(F(r.get(c, 0)).denominator)) for c in range(len(words))]
           for r in rows.values()]
    if not mat:
        return len(words), 0, len(words)
    rk = len(DomainMatrix(mat, (len(mat), len(words)), QQ).rref()[1])
    return len(words) - rk, len(mat), len(words)


def run_f1():
    A = setup("G3")
    borels = A.borels(A.start)
    B = borels[3]
    names = [A.fmt(w) for w in B.simple_weights()]
    log("== G(3), Borel [3]: simple roots %s ; rho = %s" % (names, [frac(x) for x in B.rho]))
    assert set(names) == {"e1-e2", "e2-d", "d"}, names
    eps1, eps2, delta = (F(1), F(0), F(0)), (F(-1), F(1), F(0)), (F(0), F(0), F(1))
    beta = (0, 1, 1)                                  # -eps3 + delta
    gamma = (0, 1, 0)                                 # -eps3 = eps1 + eps2 (even)
    log("beta = %s, gamma = %s ((gamma,gamma) = %s, even: %s), beta - gamma = %s"
        % (A.fmt(beta), A.fmt(gamma), frac(A.form(gamma, gamma)), B.g.par[B.idx_of(gamma)] == 0,
           A.fmt([x - y for x, y in zip(beta, gamma)])))
    g0, g2, rho2 = path2_build()
    log("path 2: separate build of G(3), simple roots by a height functional; rho = %s (path 1: %s) -> %s"
        % ([frac(x) for x in rho2], [frac(x) for x in B.rho], "same" if list(rho2) == list(B.rho) else "DIFFERENT"))
    same_table = all(g0._br.get((a, b), {}) == A.table.get((a, b), {}) for a in range(A.dim) for b in range(A.dim))
    log("path 2: bracket table of the separate build equal to the one of path 1: %s" % same_table)
    dl = B.idx_of(delta)
    fdl = B.fidx[dl]
    out = []
    for nm, Lam in (("eps1 + delta/2", [a + b / 2 for a, b in zip(eps1, delta)]),
                    ("eps2 + delta/2", [a + b / 2 for a, b in zip(eps2, delta)])):
        lam = [x - y for x, y in zip(Lam, B.rho)]
        mu = [x - y for x, y in zip(lam, delta)]
        Lmu = [x + y for x, y in zip(mu, B.rho)]
        log("-- Lambda = %s = %s: (Lambda, simple roots) = %s ; lam = %s ; mu = lam - delta = %s"
            % (nm, [frac(x) for x in Lam], [frac(A.form(Lam, w)) for w in B.simple_weights()],
               [frac(x) for x in lam], [frac(x) for x in mu]))
        log("   kappa = Lambda - beta: (kappa, simple roots) = %s"
            % [frac(A.form([x - y for x, y in zip(Lam, beta)], w)) for w in B.simple_weights()])
        log("   Lambda_mu = mu + rho: (Lambda_mu, e1), (Lambda_mu, e2), (Lambda_mu, d) = %s ; 2(Lambda_mu, gamma) = %s, "
            "(gamma, gamma) = %s -> mu on H_gamma (k = 1): %s"
            % ([frac(A.form(Lmu, x)) for x in (eps1, eps2, delta)], frac(2 * A.form(Lmu, gamma)),
               frac(A.form(gamma, gamma)), on_H(A, B, mu, gamma)))
        P1b = PointData(B, lam, beta)
        P1g = PointData(B, mu, gamma)
        # f_delta v singular in M(lam)?
        fv = P1b.V.act(fdl, P1b.V.hwv())
        fsing = all(not P1b.V.act(e, fv) for e in B.simple)
        log("   (lam, delta) = %s ; f_delta v singular in M(lam): %s" % (frac(A.form(lam, delta)), fsing))
        # the map u v' -> u f_delta v on Sing_gamma(mu)
        imgs = []
        for y in P1g.sing:
            v = {}
            for w, c in zip(P1g.words, y):
                if c == 0:
                    continue
                for u, x in P1b.V.apply_product([B.g.neg[i] for i in w], vec=fv).items():
                    v[u] = v.get(u, 0) + c * x
            imgs.append(P1b.coords({u: x for u, x in v.items() if x != 0}))
        r_img = rank_of(imgs, P1b.n) if imgs else 0
        inside = rank_of(imgs + P1b.sing, P1b.n) == len(P1b.sing) if imgs else True
        NS = P1b.cap(P1b.N_span(dl))
        log("   path 1 (osvlib): dim Sing_beta(lam) = %d (weight space %d) ; dim Sing_gamma(mu) = %d (weight space %d)"
            % (len(P1b.sing), P1b.n, len(P1g.sing), P1g.n))
        log("   map u v' -> u f_delta v: rank on Sing_gamma(mu) = %d, image inside Sing_beta(lam): %s ; dim Sing_beta cap N_delta = %d"
            % (r_img, inside, len(NS)))
        lam2 = [x - y for x, y in zip(Lam, rho2)]
        mu2 = [x - y for x, y in zip(lam2, delta)]
        d2b, nr_b, nc_b = path2_dim(g2, lam2, beta)
        d2g, nr_g, nc_g = path2_dim(g2, mu2, gamma)
        log("   path 2 (separate build, all positive root vectors, DomainMatrix rank): dim Sing_beta(lam) = %d "
            "(%d x %d) ; dim Sing_gamma(mu) = %d (%d x %d)" % (d2b, nr_b, nc_b, d2g, nr_g, nc_g))
        # generic comparison: random points of H_gamma near mu
        out.append({"Lambda": nm, "mu": [frac(x) for x in mu], "dim_beta": [len(P1b.sing), d2b],
                    "dim_gamma": [len(P1g.sing), d2g], "map_rank": r_img, "map_inside": inside,
                    "fdelta_singular": fsing, "mu_on_H": on_H(A, B, mu, gamma)})
    # generic points of H_gamma for Borel [3] (both paths)
    rng = random.Random(3)
    for i in range(2):
        x = [F(rng.randint(-10 ** 4, 10 ** 4), rng.randint(1, 97)) for _ in range(2)]
        # Lambda = x0 eps1 + x1 delta + t eps2 with 2(Lambda, gamma) = (gamma, gamma): solve for t
        base = [x[0] * a + x[1] * b for a, b in zip(eps1, delta)]
        t = (A.form(gamma, gamma) / 2 - A.form(base, gamma)) / A.form(eps2, gamma)
        Lam = [b + t * e for b, e in zip(base, eps2)]
        mu = [a - b for a, b in zip(Lam, B.rho)]
        assert on_H(A, B, mu, gamma)
        d1 = len(PointData(B, mu, gamma).sing)
        d2, _, _ = path2_dim(g2, [a - b for a, b in zip(Lam, rho2)], gamma)
        log("-- random point of H_gamma (Lambda = %s): dim Sing_gamma = %d (path 1), %d (path 2)"
            % ([frac(v) for v in Lam], d1, d2))
    log("F1 summary: %s" % json.dumps(out))
    log("DONE")


# =================================================================================================
# strat
# =================================================================================================
def summarize_even(res, A, B, gamma):
    st = res["strata"]
    extra = res.get("extra", [])
    c0 = maximal([a for a, c, _ in st if c == 0])
    comp2 = maximal([a for a, c, _ in st if c >= 2] + [a for a, c in extra if c >= 2])
    comp3 = maximal([a for a, c, _ in st if c >= 3] + [a for a, c in extra if c >= 3])
    zero = bool(c0) or not res.get("stuck_ok", True)
    if res.get("nonlinear"):
        verdict = "UNRESOLVED(non-linear component)"
    elif comp2 and zero:
        verdict = "FAILS+ZERO"
    elif comp2:
        verdict = "FAILS"
    elif zero:
        verdict = "ZERO"
    else:
        verdict = "HOLDS"
    gen = {}
    for a, c, _ in st:
        gen[a.key()] = c
    for Z in comp2 + comp3 + c0:
        if Z.key() not in gen:
            ds = [len(PointData(B, Z.random_point(random.Random(7 + i)), gamma).sing) for i in range(2)]
            gen[Z.key()] = min(ds)
    return verdict, c0, comp2, comp3, gen


def generic_points(A, B, gamma, n=2):
    """dim Sing_gamma at n random rational points of H_gamma"""
    r = A.rank
    Hc = [2 * A.form([1 if i == j else 0 for i in range(r)], gamma) for j in range(r)]
    const = 2 * A.form(B.rho, gamma) - A.form(gamma, gamma)
    H = Affine([(Hc, const)], r)
    return [len(PointData(B, H.random_point(random.Random(100 + i)), gamma).sing) for i in range(n)]


def odd_simple_caps(A, B, lam, gamma):
    """for the odd simple roots a with f_a v singular in M(lam): dim Sing cap N_a"""
    P = PointData(B, lam, gamma)
    out = []
    for a in B.odd_simple:
        w = B.g.wt[a]
        fv = P.V.act(B.fidx[a], P.V.hwv())
        if any(P.V.act(e, fv) for e in B.simple):
            continue
        if tuple(w) == tuple(gamma):
            continue
        out.append((A.fmt(w), len(P.cap(P.N_span(a)))))
    return len(P.sing), out


def run_strat(kind, alpha, opts):
    A = setup(kind, alpha)
    borels = A.borels(A.start)
    log("== %s: %d Borel subalgebras with the even part of the distinguished one" % (A.name, len(borels)))
    describe_borels(A, borels)
    sel = [int(x) for x in opts["--borels"].split(",")] if "--borels" in opts else list(range(len(borels)))
    budget = float(opts.get("--budget", 7200))
    jout = open(opts["--json"], "w") if "--json" in opts else None
    jobs = []
    for k in sel:
        B = borels[k]
        for gamma in even_positive(B):
            jobs.append((len(B.g.words_of_weight(tuple(-x for x in gamma))), k, B, gamma))
    jobs.sort(key=lambda t: (t[0], t[1]))
    if "--part" in opts:
        i, m = map(int, opts["--part"].split("/"))
        jobs = [j for q, j in enumerate(jobs) if q % m == i]
    for ws, k, B, gamma in jobs:
        head = "[%d] gamma = %s (even, (g,g) = %s), weight space %d" % (k, A.fmt(gamma), frac(A.form(gamma, gamma)), ws)
        rec = {"alg": A.name, "borel": k, "gamma": A.fmt(gamma), "ws": ws}
        t0 = time.time()
        try:
            res = stratify_on_hyperplane(B, gamma, deadline=time.time() + budget)
        except TimeoutError:
            log(head, ": UNDECIDED (budget %ss exceeded)" % budget)
            rec["verdict"] = "UNDECIDED"
            if jout:
                jout.write(json.dumps(rec) + "\n")
                jout.flush()
            continue
        verdict, c0, comp2, comp3, gen = summarize_even(res, A, B, gamma)
        gp = generic_points(A, B, gamma)
        coranks = sorted({c for _, c, _ in res["strata"]})
        log(head, ": %s ; generic dim Sing (2 random points) %s ; coranks of the cases %s ; equations %d, cases %d, "
                  "stuck cases %d, %.1fs" % (verdict, gp, coranks, res["nrows"], len(res["strata"]),
                                             len(res["unresolved"]), time.time() - t0))
        rec.update({"verdict": verdict, "generic": gp, "coranks": coranks, "ncases": len(res["strata"]),
                    "time": time.time() - t0, "comps": []})
        if res.get("nonlinear"):
            log("     non-linear components: %s" % res["nonlinear"])
        for tag, comps in (("dim>=2", comp2), ("dim>=3", comp3), ("dim=0", c0)):
            for ci, Z in enumerate(comps):
                L, _ = aff_in_pairings(A, B, Z)
                K, _ = aff_in_pairings(A, B, Z, shift=gamma)
                lam = Z.random_point(random.Random(1000 * k + 10 * ci))
                d, caps = odd_simple_caps(A, B, lam, gamma)
                log("     %s component %d (dim %d in h*, generic dim Sing %d)" % (tag, ci, Z.dim, gen[Z.key()]))
                log("         Lambda: %s" % ", ".join(L))
                log("         kappa : %s" % ", ".join(K))
                log("         at a random point: dim Sing %d ; odd simple a with f_a v singular, dim Sing cap N_a: %s"
                    % (d, caps))
                rec["comps"].append({"tag": tag, "dim": Z.dim, "gen": gen[Z.key()], "L": L, "K": K, "caps": caps})
        if jout:
            jout.write(json.dumps(rec) + "\n")
            jout.flush()
    log("DONE")


def run_list(kind, alpha):
    A = setup(kind, alpha)
    borels = A.borels(A.start)
    log("== %s: %d Borel subalgebras" % (A.name, len(borels)))
    describe_borels(A, borels)
    for k, B in enumerate(borels):
        for gamma in even_positive(B):
            n = len(B.g.words_of_weight(tuple(-x for x in gamma)))
            log("   [%d] gamma = %s ((g,g) = %s): weight space %d" % (k, A.fmt(gamma), frac(A.form(gamma, gamma)), n))
    log("DONE")


def main():
    mode = sys.argv[1]
    if mode == "f1":
        run_f1()
        return
    kind = sys.argv[2]
    rest = sys.argv[3:]
    alpha = None
    if kind == "D21":
        alpha, rest = rest[0], rest[1:]
    opts = dict(zip(rest[0::2], rest[1::2]))
    if mode == "list":
        run_list(kind, alpha)
    else:
        run_strat(kind, alpha, opts)


if __name__ == "__main__":
    main()
