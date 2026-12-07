"""Task C (2026-12-07, see README.md): G(3) and F(4), every Borel subalgebra with the fixed even
part, every odd positive root.

    python3 taskC.py G3|F4 --list
    python3 taskC.py G3|F4 [--part i/k] [--budget S] [--json FILE]

The algebras are those of computations/borels/exceptional/exc_algebras.py (brackets solved from the Jacobi
identity, transcribed in the 2026-11 work from the trusted Lean definitions' conventions).
Coordinates: F(4): (x1, x2, x3, xd) = 1/2 (x1 eps1 + x2 eps2 + x3 eps3 + xd delta);
G(3): (x, y, xd) with eps1 = (1,0,0), eps2 = (-1,1,0), eps3 = (0,-1,0), delta = (0,0,1).
The Borel subalgebras: closure of the distinguished one under odd reflections at isotropic simple roots.
For each pair (b, beta): the exact stratification of dim Sing_beta on H_beta (strat_all.py); for a
failing pair the components, and at three random rational points of each the branch data of task A.
"""
import json
import random
import sys
import time
from fractions import Fraction as F

from osvlib import (log, exc_algebra, stratify_on_hyperplane, summarize, aff_in_pairings, ortho_roots,
                    borel_class, branch_data, class_branch_spaces)


def frac(x):
    x = F(x)
    return str(x) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


def setup(kind):
    A = exc_algebra(kind)
    if kind == "F4":
        names = ["e1", "e2", "e3", "d"]

        def fmt(w):
            c = [F(x, 2) for x in w]
            if all(abs(x) == F(1, 2) for x in c):
                return "(" + "".join(("+" if x > 0 else "-") + n for x, n in zip(c, names)).lstrip("+") + ")/2"
            s = ""
            for x, n in zip(c, names):
                if x:
                    s += ("+" if x > 0 else "-") + ("" if abs(x) == 1 else frac(abs(x))) + n
            return s.lstrip("+") or "0"
        A.refs = (names, [(2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2)])
    else:
        E = {"e1": (1, 0), "e2": (-1, 1), "e3": (0, -1)}

        def fmt(w):
            x, y, d = w
            best = None
            for a1 in (-2, -1, 0, 1, 2):
                for a2 in (-2, -1, 0, 1, 2):
                    for a3 in (-2, -1, 0, 1, 2):
                        v = (a1 * 1 + a2 * -1 + a3 * 0, a1 * 0 + a2 * 1 + a3 * -1)
                        if v == (x, y):
                            sc = (abs(a1) + abs(a2) + abs(a3), -(a1 + a2 + a3 >= 0))
                            if best is None or sc < best[0]:
                                best = (sc, (a1, a2, a3))
            s = ""
            for a, n in zip(best[1], ("e1", "e2", "e3")):
                if a:
                    s += ("+" if a > 0 else "-") + ("" if abs(a) == 1 else str(abs(a))) + n
            if d:
                s += ("+" if d > 0 else "-") + ("" if abs(d) == 1 else str(abs(d))) + "d"
            return s.lstrip("+") or "0"
        A.refs = (["e1", "e2", "d"], [(1, 0, 0), (-1, 1, 0), (0, 0, 1)])
    A._fmt = fmt
    return A


def even_type(A, B):
    """type of the even simple roots of B (Cartan matrix of the even simple roots, as a string)"""
    ev = [B.g.wt[a] for a in B.simple if B.g.par[a] == 0]
    if not ev:
        return "-"
    C = [[2 * A.form(a, b) / A.form(a, a) for b in ev] for a in ev]
    return str([[frac(x) for x in row] for row in C])


def describe_borels(A, borels):
    for k, B in enumerate(borels):
        simp = []
        for a in B.simple:
            w = B.g.wt[a]
            tag = "even" if B.g.par[a] == 0 else ("odd isotropic" if A.isotropic(w) else "odd non-isotropic")
            simp.append("%s [%s, (a,a)=%s]" % (A.fmt(w), tag, frac(A.form(w, w))))
        log("   [%d] %d odd simple root(s): %s" % (k, len(B.odd_simple), "; ".join(simp)))
        log("        even simple roots, Cartan matrix: %s ; rho = %s ; odd positive roots: %d"
            % (even_type(A, B), A.fmt(B.rho) if all(F(x).denominator == 1 for x in B.rho) else [frac(x) for x in B.rho],
               len(B.odd_positive())))


def main():
    kind = sys.argv[1]
    opts = dict(zip(sys.argv[2::2], sys.argv[3::2])) if "--list" not in sys.argv else {}
    A = setup(kind)
    borels = A.borels(A.start)
    log("== %s: %d Borel subalgebras with the even part of the distinguished one" % (A.name, len(borels)))
    describe_borels(A, borels)
    if "--list" in sys.argv:
        for k, B in enumerate(borels):
            for beta in B.odd_positive():
                n = len(B.g.words_of_weight(tuple(-x for x in beta)))
                log("   [%d] beta = %s ((b,b) = %s): weight space %d" % (k, A.fmt(beta), frac(A.form(beta, beta)), n))
        log("DONE")
        return
    budget = float(opts.get("--budget", 7200))
    part = opts.get("--part")
    jout = open(opts["--json"], "w") if "--json" in opts else None
    jobs = []
    for k, B in enumerate(borels):
        for beta in B.odd_positive():
            jobs.append((len(B.g.words_of_weight(tuple(-x for x in beta))), k, B, beta))
    jobs.sort(key=lambda t: (t[0], t[1]))          # biggest weight spaces last
    if part:
        i, m = map(int, part.split("/"))
        jobs = [j for q, j in enumerate(jobs) if q % m == i]
    for ws, k, B, beta in jobs:
        head = "[%d] beta = %s (%s, (b,b) = %s), weight space %d" % (
            k, A.fmt(beta), "isotropic" if A.isotropic(beta) else "non-isotropic", frac(A.form(beta, beta)), ws)
        t0 = time.time()
        rec = {"alg": A.name, "borel": k, "beta": A.fmt(beta), "ws": ws}
        try:
            res = stratify_on_hyperplane(B, beta, deadline=time.time() + budget)
        except TimeoutError:
            log(head, ": UNDECIDED (budget %ss exceeded)" % budget)
            rec["verdict"] = "UNDECIDED"
            if jout:
                jout.write(json.dumps(rec) + "\n")
                jout.flush()
            continue
        verdict, comp2, comp3, gen = summarize(res, B, beta)
        log(head, ": %s ; equations %d, cases %d, %.1fs" % (verdict, res["nrows"], len(res["strata"]), time.time() - t0))
        rec.update({"verdict": verdict, "ncases": len(res["strata"]), "time": time.time() - t0, "comps": []})
        if res.get("nonlinear"):
            log("     non-linear components: %s" % res["nonlinear"])
        for tag, comps in (("dim>=2", comp2), ("dim>=3", comp3)):
            for ci, Z in enumerate(comps):
                L, l0 = aff_in_pairings(A, B, Z)
                K, k0 = aff_in_pairings(A, B, Z, shift=beta)
                log("     %s component %d (dim %d in h*, generic dim Sing %d)" % (tag, ci, Z.dim, gen[Z.key()]))
                log("         Lambda: %s" % ", ".join(L))
                log("         kappa : %s" % ", ".join(K))
                item = {"tag": tag, "dim": Z.dim, "gen": gen[Z.key()], "L": L, "K": K, "points": []}
                for i in range(3):
                    lam = Z.random_point(random.Random(1000 * k + 10 * ci + i))
                    Lam = [x + y for x, y in zip(lam, B.rho)]
                    oL, oK = ortho_roots(A, B, Lam, beta)
                    cls = borel_class(A, B, Lam, beta)
                    per = [{"k": borels.index(C), **branch_data(A, C, Lam, beta)} for C in cls]
                    cb = class_branch_spaces(A, B, Lam, beta)
                    item["points"].append({"oL": [A.fmt(w) for w in oL], "oK": [A.fmt(w) for w in oK],
                                           "class": per, "classwide": cb})
                p = item["points"][0]
                log("         orthogonal to Lambda: %s ; to kappa: %s" % (p["oL"], p["oK"]))
                for c in p["class"]:
                    log("         [%d] dim %d | N: %s S+ %d | fM: %s S- %d"
                        % (c["k"], c["dim"], c["plus"], c["Splus"], c["minus"], c["Sminus"]))
                cb = p["classwide"]
                best = max(max(c["Splus"], c["Sminus"]) for c in p["class"])
                log("         Question Q: %s ; transported over the class: S+ %d, S- %d, together %d; with all simple roots %d (dim Sing %d)"
                    % ("YES" if best >= 2 else "NO", cb["SplusClass"], cb["SminusClass"], cb["Sclass"], cb["SallClass"], cb["dim"]))
                if cb["plusX"] or cb["minusX"]:
                    log("         other simple roots with f_alpha v (resp. f_alpha y) singular: N: %s ; fM: %s" % (cb["plusX"], cb["minusX"]))
                rec["comps"].append(item)
        if jout:
            jout.write(json.dumps(rec) + "\n")
            jout.flush()
    log("DONE")


if __name__ == "__main__":
    main()
