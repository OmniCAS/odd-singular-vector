"""Exact rank stratification of Sing_beta on H_beta for every Borel subalgebra with the fixed even part
and every odd positive root (osp(M|2n), or D(2,1;alpha), G(3), F(4)).

    python3 strat_all.py osp M n  [--budget S] [--part i/k] [--only WORD:ROOT,...] [--json FILE]
    python3 strat_all.py D21 alpha | G3 | F4  [same options]

For each pair (b, beta): the cases of the stratification partition H_beta; on each case dim Sing_beta is
constant.  Verdict HOLDS = dim 1 on all of H_beta (with S1: the dichotomy for every lambda);
FAILS = dim >= 2 somewhere; the components of {dim >= 2} and {dim >= 3} are printed (affine subspaces of
lambda-space, in reduced echelon form in the coordinates l0, l1, ... of the 12-06 logs, and as equations
in (Lambda, x), (kappa, x)).  UNDECIDED = time budget exceeded; UNRESOLVED = a non-linear factor.
"""
import json
import sys
import time

from osvlib import (log, osp_algebra, exc_algebra, stratify_on_hyperplane, summarize, aff_in_pairings,
                    F)


def fmt_aff_lam(aff, r):
    out = []
    for row in aff.rows:
        terms = []
        for i in range(r):
            if row[i] != 0:
                c = row[i]
                terms.append("%s%sl%d" % ("+" if c > 0 else "-", "" if abs(c) == 1 else str(abs(c)) + "*", i))
        s = "".join(terms).lstrip("+")
        out.append("%s=%s" % (s, -row[r]))
    return out


def main():
    args = sys.argv[1:]
    opts = {}
    pos = []
    i = 0
    while i < len(args):
        if args[i].startswith("--"):
            opts[args[i][2:]] = args[i + 1]
            i += 2
        else:
            pos.append(args[i])
            i += 1
    kind = pos[0]
    if kind == "osp":
        A = osp_algebra(int(pos[1]), int(pos[2]))
    elif kind == "D21":
        A = exc_algebra("D21", F(pos[1]))
    else:
        A = exc_algebra(kind)
    budget = float(opts.get("budget", 7200))
    part = opts.get("part")
    only = None
    if "only" in opts:
        only = [tuple(x.split(":")) for x in opts["only"].split(",")]
    jout = open(opts["json"], "w") if "json" in opts else None
    borels = A.borels(A.start)
    log("== %s: %d Borel subalgebras with the fixed even part" % (A.name, len(borels)))
    for k, B in enumerate(borels):
        log("   [%d] %s ; word %s ; odd simple %d, isotropic simple %d"
            % (k, B.label, B.word() if A.letters else "-", len(B.odd_simple), len(B.iso_simple)))
    r = A.rank
    count = {}
    for k, B in enumerate(borels):
        if part:
            a, b = map(int, part.split("/"))
            if k % b != a:
                continue
        bw = B.word() if A.letters else str(k)
        for beta in B.odd_positive():
            bs = A.fmt(beta)
            if only and (bw, bs) not in only:
                continue
            t0 = time.time()
            head = "[%d] %s | beta = %s (%s, (b,b) = %s)" % (k, B.label, bs, "isotropic" if A.isotropic(beta)
                                                             else "non-isotropic", A.form(beta, beta))
            try:
                res = stratify_on_hyperplane(B, beta, deadline=time.time() + budget)
            except TimeoutError:
                log(head, ": UNDECIDED (budget %ss exceeded)" % budget)
                count["UNDECIDED"] = count.get("UNDECIDED", 0) + 1
                if jout:
                    jout.write(json.dumps({"alg": A.name, "borel": k, "label": B.label, "word": bw, "beta": bs,
                                           "verdict": "UNDECIDED"}) + "\n")
                    jout.flush()
                continue
            verdict, comp2, comp3, gen = summarize(res, B, beta)
            count[verdict] = count.get(verdict, 0) + 1
            log(head, ": %s ; weight space %d, equations %d, cases %d, %.1fs"
                % (verdict, res["ncols"], res["nrows"], len(res["strata"]), time.time() - t0))
            rec = {"alg": A.name, "borel": k, "label": B.label, "word": bw, "beta": bs, "verdict": verdict,
                   "ncols": res["ncols"], "ncases": len(res["strata"]), "comps": [], "comps3": []}
            for tag, comps in (("dim>=2", comp2), ("dim>=3", comp3)):
                for Z in comps:
                    L, l0 = aff_in_pairings(A, B, Z)
                    K, k0 = aff_in_pairings(A, B, Z, shift=beta)
                    typ = ("Lambda-linear" if l0 else "") + (" kappa-linear" if k0 else "")
                    log("     %s component (dim %d in h*, generic dim Sing %d): lam: %s" %
                        (tag, Z.dim, gen[Z.key()], ", ".join(fmt_aff_lam(Z, r))))
                    log("         Lambda: %s" % ", ".join(L))
                    log("         kappa : %s   [%s]" % (", ".join(K), typ.strip() or "neither"))
                    item = {"rows": [[str(x) for x in row] for row in Z.rows], "dim": Z.dim,
                            "gen": gen[Z.key()], "L": L, "K": K, "Llin": l0, "Klin": k0}
                    rec["comps" if tag == "dim>=2" else "comps3"].append(item)
            if res["unresolved"]:
                log("     UNRESOLVED cases: %d" % len(res["unresolved"]))
            if jout:
                jout.write(json.dumps(rec) + "\n")
                jout.flush()
    log("%s summary: %s" % (A.name, count))
    log("DONE")


if __name__ == "__main__":
    main()
