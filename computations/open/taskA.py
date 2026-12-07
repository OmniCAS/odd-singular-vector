"""Task A (2026-12-07, see README.md): the structure of the failure sets of osp.

    python3 taskA.py OUTDIR M n [M n ...]

Reads the stratifications OUTDIR/strat_osp_M_n*.json (strat_all.py).  For every failing pair (b, beta)
(every Borel subalgebra with the fixed even part, positive letters or not) and every component Z of
{dim Sing >= 2} and of {dim Sing >= 3}: at three random rational points of Z (random.Random(n)):
dim Sing_beta; the isotropic odd positive roots orthogonal to Lambda and to kappa; the class of b
(odd reflections at isotropic simple roots gamma with (Lambda,gamma) != 0 != (kappa,gamma)); and for
each Borel subalgebra C of the class: dim Sing (must agree, Lemma S4(iii)), for each isotropic simple
root alpha of C with (Lambda, alpha) = 0 the number dim(Sing cap N_alpha), and dim S+; for each with
(kappa, alpha) = 0 the number dim(Sing cap f_alpha M), and dim S-.
Question Q for Z: is there a C in the class with dim S+ >= 2 or dim S- >= 2?
Output: a log and OUTDIR/taskA_M_n.json.
"""
import glob
import json
import random
import sys
import time

from osvlib import (log, osp_algebra, Affine, F, ortho_roots, borel_class, branch_data, aff_in_pairings,
                    class_branch_spaces)


def load(outdir, M, n):
    recs = []
    for fn in sorted(glob.glob("%s/strat_osp_%d_%d*.json" % (outdir, M, n))):
        for line in open(fn):
            recs.append(json.loads(line))
    return recs


def main():
    outdir = sys.argv[1]
    a = [int(x) for x in sys.argv[2:]]
    for M, n in zip(a[0::2], a[1::2]):
        A = osp_algebra(M, n)
        borels = A.borels(A.start)
        bylabel = {B.label: B for B in borels}
        r = A.rank
        recs = load(outdir, M, n)
        jout = open("%s/taskA_%d_%d.json" % (outdir, M, n), "w")
        log("== %s" % A.name)
        for pi, rec in enumerate(recs):
            if rec["verdict"] not in ("FAILS",):
                if rec["verdict"] not in ("HOLDS",):
                    log("   %s | %s: %s (not treated here)" % (rec["label"], rec["beta"], rec["verdict"]))
                continue
            B = bylabel[rec["label"]]
            beta = next(w for w in B.odd_positive() if A.fmt(w) == rec["beta"])
            log("-- %s [%s] | beta = %s" % (rec["label"], rec["word"], rec["beta"]))
            for tag in ("comps", "comps3"):
                for ci, comp in enumerate(rec[tag]):
                    Z = Affine([([F(x) for x in row[:r]], F(row[r])) for row in comp["rows"]], r)
                    L, _ = aff_in_pairings(A, B, Z)
                    K, _ = aff_in_pairings(A, B, Z, shift=beta)
                    log("   %s component %d: generic dim %d; Lambda: %s | kappa: %s"
                        % ("dim>=2" if tag == "comps" else "dim>=3", ci, comp["gen"], ", ".join(L), ", ".join(K)))
                    pts = []
                    for i in range(3):
                        rng = random.Random(100000 * M + 1000 * n + 10 * pi + i + (500 if tag == "comps3" else 0) + 37 * ci)
                        lam = Z.random_point(rng)
                        Lam = [x + y for x, y in zip(lam, B.rho)]
                        t0 = time.time()
                        oL, oK = ortho_roots(A, B, Lam, beta)
                        cls = borel_class(A, B, Lam, beta)
                        per = []
                        for C in cls:
                            d = branch_data(A, C, Lam, beta)
                            per.append({"label": C.label, "word": C.word(), **d})
                        best = max(max(p["Splus"], p["Sminus"]) for p in per)
                        cb = class_branch_spaces(A, B, Lam, beta)
                        pt = {"lam": [str(x) for x in lam], "Lam": [str(x) for x in Lam],
                              "dim": per[0]["dim"], "oL": [A.fmt(w) for w in oL], "oK": [A.fmt(w) for w in oK],
                              "class": per, "bestS": best, "Q": best >= 2, "classwide": cb,
                              "time": time.time() - t0}
                        pts.append(pt)
                    # consistency of the three points
                    sig = lambda p: (p["dim"], tuple(p["oL"]), tuple(p["oK"]),  # noqa: E731
                                     tuple((c["label"], c["dim"], tuple(c["plus"]), c["Splus"], tuple(c["minus"]),
                                            c["Sminus"]) for c in p["class"]))
                    same = all(sig(p) == sig(pts[0]) for p in pts)
                    p = pts[0]
                    log("      dim Sing = %d at the three points%s; orthogonal to Lambda: %s; to kappa: %s"
                        % (p["dim"], "" if same else " (POINTS DIFFER!)", p["oL"], p["oK"]))
                    log("      class of b: %d Borel subalgebra(s)" % len(p["class"]))
                    for c in p["class"]:
                        log("        %-22s dim %d | N: %s S+ %d | fM: %s S- %d"
                            % (c["label"], c["dim"], c["plus"], c["Splus"], c["minus"], c["Sminus"]))
                    log("      Question Q: %s (max dim S+/S- over the class = %d, dim Sing = %d)"
                        % ("YES" if p["Q"] else "NO", p["bestS"], p["dim"]))
                    cb = p["classwide"]
                    log("      transported into M_b(lambda): S+ over the class %d, S- over the class %d, together %d; with all simple roots %d (dim Sing %d)%s"
                        % (cb["SplusClass"], cb["SminusClass"], cb["Sclass"], cb["SallClass"], cb["dim"],
                           "" if all((q["classwide"]["Sclass"], q["classwide"]["SallClass"]) == (cb["Sclass"], cb["SallClass"]) for q in pts) else " (POINTS DIFFER)"))
                    if cb["plusX"] or cb["minusX"]:
                        log("      other simple roots with f_alpha v (resp. f_alpha y) singular: N: %s ; fM: %s" % (cb["plusX"], cb["minusX"]))
                    if not same:
                        for q in pts[1:]:
                            log("      other point: dim %d, class %s" % (q["dim"], [(c["label"], c["Splus"], c["Sminus"]) for c in q["class"]]))
                    jout.write(json.dumps({"alg": A.name, "label": rec["label"], "word": rec["word"],
                                           "beta": rec["beta"], "tag": tag, "ci": ci, "rows": comp["rows"],
                                           "gen": comp["gen"], "L": L, "K": K, "same": same, "points": pts}) + "\n")
                    jout.flush()
        jout.close()
    log("DONE")


if __name__ == "__main__":
    main()
