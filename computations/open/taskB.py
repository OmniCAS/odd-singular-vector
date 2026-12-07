"""Task B (2026-12-07, see README.md): all two-branch sets.

    python3 taskB.py OUTDIR M n [--part i/k]

For osp(M|2n), every Borel subalgebra C with the fixed even part, every pair {alpha, alpha'} of
isotropic odd simple roots of C with (alpha, alpha') != 0, every isotropic odd positive root beta of C
outside {alpha, alpha'}:
  Z+ = {Lambda : (Lambda, alpha) = (Lambda, alpha') = (Lambda, beta) = 0},   Z- = beta + Z+.
At three random rational points of Z+ (resp. Z-), lambda = Lambda - rho_C:  dim Sing_beta,
dim(Sing cap N_alpha), dim(Sing cap N_alpha'), dim of their sum (resp. with f_alpha M, f_alpha' M), and
the full branch data of C (all isotropic simple roots orthogonal to Lambda, resp. kappa: S+, S-).
For the sets with dim Sing >= 2: the class of C at the point, and for every Borel subalgebra C' of the
class whether Z is a component of the failure set F(C', beta) computed by strat_all.py
(OUTDIR/strat_osp_M_n*.json).
Output: a log and OUTDIR/taskB_M_n[_part].json.
"""
import glob
import json
import random
import sys

from osvlib import (log, osp_algebra, Affine, F, PointData, borel_class, branch_data, sum_dim)


def load_strat(outdir, M, n):
    d = {}
    for fn in sorted(glob.glob("%s/strat_osp_%d_%d*.json" % (outdir, M, n))):
        for line in open(fn):
            rec = json.loads(line)
            d[(rec["label"], rec["beta"])] = rec
    return d


def main():
    outdir = sys.argv[1]
    M, n = int(sys.argv[2]), int(sys.argv[3])
    part = None
    if "--part" in sys.argv:
        part = tuple(map(int, sys.argv[sys.argv.index("--part") + 1].split("/")))
    A = osp_algebra(M, n)
    r = A.rank
    strat = load_strat(outdir, M, n)
    borels = A.borels(A.start)
    suffix = "" if part is None else "_p%d" % part[0]
    jout = open("%s/taskB_%d_%d%s.json" % (outdir, M, n, suffix), "w")
    log("== %s: %d Borel subalgebras" % (A.name, len(borels)))
    cnt = 0
    for k, C in enumerate(borels):
        if part is not None and k % part[1] != part[0]:
            continue
        iso = C.iso_simple
        pairs = [(a, b) for a, b in [(x, y) for i, x in enumerate(iso) for y in iso[i + 1:]]
                 if A.form(C.g.wt[a], C.g.wt[b]) != 0]
        log("-- [%d] %s (word %s): non-orthogonal isotropic simple pairs: %s"
            % (k, C.label, C.word(), [(A.fmt(C.g.wt[a]), A.fmt(C.g.wt[b])) for a, b in pairs]))
        for a, b in pairs:
            wa, wb = tuple(C.g.wt[a]), tuple(C.g.wt[b])
            for beta in C.odd_positive():
                if not A.isotropic(beta) or beta in (wa, wb):
                    continue
                for side in ("+", "-"):
                    sh = [F(0)] * r if side == "+" else [F(x) for x in beta]
                    eqs = []
                    for w in (wa, wb, beta):
                        c = [A.form(w, [1 if i == j else 0 for i in range(r)]) for j in range(r)]
                        eqs.append((c, -A.form(w, sh)))
                    Z = Affine(eqs, r)                     # in Lambda-space
                    pts = []
                    for i in range(3):
                        cnt += 1
                        rng = random.Random(cnt)
                        Lam = Z.random_point(rng)
                        lam = [x - y for x, y in zip(Lam, C.rho)]
                        P = PointData(C, lam, beta)
                        if side == "+":
                            ca, cb = P.cap(P.N_span(a)), P.cap(P.N_span(b))
                        else:
                            ca, cb = P.cap(P.fM_span(a)), P.cap(P.fM_span(b))
                        bd = branch_data(A, C, Lam, beta)
                        pts.append({"Lam": [str(x) for x in Lam], "dim": len(P.sing), "a": len(ca), "b": len(cb),
                                    "ab": sum_dim([ca, cb], P.n), "S": bd["Splus"] if side == "+" else bd["Sminus"],
                                    "plus": bd["plus"], "minus": bd["minus"]})
                    same = all((p["dim"], p["a"], p["b"], p["ab"], p["S"]) == (pts[0]["dim"], pts[0]["a"], pts[0]["b"],
                                                                             pts[0]["ab"], pts[0]["S"]) for p in pts)
                    p0 = min(pts, key=lambda p: p["dim"])
                    rec = {"alg": A.name, "borel": k, "label": C.label, "word": C.word(), "alpha": A.fmt(wa),
                           "alpha2": A.fmt(wb), "beta": A.fmt(beta), "side": side,
                           "Zrows": [[str(x) for x in row] for row in Z.rows], "points": pts, "same": same,
                           "dim": p0["dim"]}
                    line = ("   %s Z%s alpha=%s alpha'=%s beta=%s: dim Sing %d, cap %d, %d, sum %d, S%s %d%s"
                            % (C.word(), side, A.fmt(wa), A.fmt(wb), A.fmt(beta), p0["dim"], p0["a"], p0["b"],
                               p0["ab"], side, p0["S"], "" if same else "  (POINTS DIFFER: %s)"
                               % [(p["dim"], p["a"], p["b"], p["ab"]) for p in pts]))
                    if p0["dim"] >= 2:
                        # the class at the first point, and the failure sets of its members
                        Lam = [F(x) for x in pts[0]["Lam"]]
                        cls = borel_class(A, C, Lam, beta)
                        memb = []
                        for D in cls:
                            ZD = Z.shifted([-x for x in D.rho])          # lambda-space of D
                            srec = strat.get((D.label, A.fmt(beta)))
                            if srec is None:
                                status = "no strat record"
                            elif srec["verdict"] != "FAILS":
                                status = "F empty (%s)" % srec["verdict"]
                            else:
                                comps = [Affine([([F(x) for x in row[:r]], F(row[r])) for row in c["rows"]], r)
                                         for c in srec["comps"]]
                                if any(c.key() == ZD.key() for c in comps):
                                    status = "component"
                                elif any(c.contains(ZD) for c in comps):
                                    status = "inside a larger component"
                                else:
                                    status = "NOT in F"
                            d = len(PointData(D, [x - y for x, y in zip(Lam, D.rho)], beta).sing)
                            memb.append({"label": D.label, "word": D.word(), "status": status, "dim": d})
                        rec["class"] = memb
                        line += "\n        class: " + "; ".join("%s: %s (dim %d)" % (m["word"], m["status"], m["dim"])
                                                           for m in memb)
                    log(line)
                    jout.write(json.dumps(rec) + "\n")
                    jout.flush()
    jout.close()
    log("DONE")


if __name__ == "__main__":
    main()
