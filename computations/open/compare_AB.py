"""Comparison of tasks A and B (see README.md), and the check of Proposition N7.

    python3 compare_AB.py OUTDIR

1. For every component Z of a failure set (task A, dim >= 2 components): is Z equal to a two-branch
   set Z+ or Z- (task B) of some Borel subalgebra C in the class of b at the generic point of Z, with
   dim Sing >= 2 there?  (Equality of affine subspaces of Lambda-space, exact.)
2. For every two-branch set with dim Sing >= 2 (task B): is it a component of the failure set of every
   Borel subalgebra of its class (status recorded by taskB.py)?
3. Proposition N7: osp(2m|2n), letters ending with delta_1 eps_m (positive letters), alpha = d1-e_m,
   alpha' = d1+e_m, beta = d1+e_i for every eps_i before delta_1: dim Sing >= 2 on Z+ and Z-.
"""
import glob
import json
import sys
from collections import Counter

from osvlib import log, osp_algebra, Affine, F

ALGS = {"osp(4|2)": (4, 1), "osp(3|4)": (3, 2), "osp(6|2)": (6, 1), "osp(4|4)": (4, 2), "osp(5|4)": (5, 2),
        "osp(3|6)": (3, 3), "osp(6|4)": (6, 2)}


def main():
    outdir = sys.argv[1]
    A_recs, B_recs = [], []
    for fn in sorted(glob.glob(outdir + "/taskA_*.json")):
        A_recs += [json.loads(l) for l in open(fn)]
    for fn in sorted(glob.glob(outdir + "/taskB_*.json")):
        B_recs += [json.loads(l) for l in open(fn)]
    log("task A component records: %d ; task B two-branch sets: %d" % (len(A_recs), len(B_recs)))
    algs = {}
    for name, (M, n) in ALGS.items():
        A = osp_algebra(M, n)
        algs[name] = (A, {B.label: B for B in A.borels(A.start)})
    # index of B records
    Bidx = {}
    for b in B_recs:
        A, _ = algs[b["alg"]]
        r = A.rank
        Z = Affine([([F(x) for x in row[:r]], F(row[r])) for row in b["Zrows"]], r)
        Bidx.setdefault((b["alg"], b["beta"], Z.key()), []).append(b)
    # 1.
    log("\n1. failure components vs two-branch sets")
    stats = Counter()
    for a in A_recs:
        if a["tag"] != "comps":
            continue
        A, borels = algs[a["alg"]]
        r = A.rank
        B = borels[a["label"]]
        Zl = Affine([([F(x) for x in row[:r]], F(row[r])) for row in a["rows"]], r)
        ZL = Zl.shifted(B.rho)
        cls = {c["label"] for c in a["points"][0]["class"]}
        hits = [b for b in Bidx.get((a["alg"], a["beta"], ZL.key()), []) if b["label"] in cls and b["dim"] >= 2]
        hits_any = [b for b in Bidx.get((a["alg"], a["beta"], ZL.key()), []) if b["dim"] >= 2]
        p = a["points"][0]
        Q = p["Q"]
        cw = p.get("classwide", {})
        key = ("two-branch set in the class" if hits else
               ("two-branch set of a Borel OUTSIDE the class" if hits_any else "no two-branch set"))
        stats[(key, "Q yes" if Q else "Q no")] += 1
        log("  %s %s [%s] beta=%s  %s | %s ; dim %d ; Q %s ; class-wide iso %s, all %s ; %s"
            % (a["alg"], a["label"], a["word"], a["beta"], ", ".join(a["L"]), ", ".join(a["K"]), a["gen"],
               "YES" if Q else "NO", cw.get("Sclass"), cw.get("SallClass"), key))
        for b in hits[:4]:
            log("        = Z%s(%s; %s, %s)" % (b["side"], b["word"], b["alpha"], b["alpha2"]))
    log("  summary: %s" % dict(stats))
    # 2.
    log("\n2. two-branch sets with dim Sing >= 2 and the failure sets of their classes")
    st2 = Counter()
    n2 = 0
    for b in B_recs:
        if b["dim"] < 2:
            continue
        n2 += 1
        sts = Counter(m["status"] for m in b.get("class", []))
        st2.update(sts)
        bad = [m for m in b.get("class", []) if m["status"] != "component"]
        if bad:
            log("  %s %s Z%s(%s, %s) beta=%s: %s" % (b["alg"], b["word"], b["side"], b["alpha"], b["alpha2"], b["beta"],
                                                    [(m["word"], m["status"]) for m in bad]))
    log("  two-branch sets with dim >= 2: %d ; statuses of the class members: %s" % (n2, dict(st2)))
    tot = Counter((b["alg"], b["dim"] >= 2) for b in B_recs)
    for name in ALGS:
        log("  %s: two-branch sets %d, with dim Sing >= 2: %d" % (name, tot[(name, True)] + tot[(name, False)], tot[(name, True)]))
    nodiff = [b for b in B_recs if not b["same"]]
    log("  sets where the three random points disagree: %d" % len(nodiff))
    # dim >= 2 but the two caps do not give 2
    weak = [b for b in B_recs if b["dim"] >= 2 and min(p["ab"] for p in b["points"]) < 2]
    log("  sets with dim Sing >= 2 where the two branches span < 2: %d" % len(weak))
    for b in weak:
        log("     %s %s Z%s(%s, %s) beta=%s: dim %d, caps %s" % (b["alg"], b["word"], b["side"], b["alpha"], b["alpha2"],
                                                            b["beta"], b["dim"], [(p["a"], p["b"], p["ab"]) for p in b["points"]]))
    # dim 1 two-branch sets: how many (the two branches do not both exist there)
    # 3. N7
    log("\n3. Proposition N7")
    for b in B_recs:
        A, borels = algs[b["alg"]]
        if A.M % 2 or "-" in b["word"] or not b["word"].endswith("de"):
            continue
        m = A.m
        if {b["alpha"], b["alpha2"]} != {"d1-e%d" % m, "d1+e%d" % m}:
            continue
        letters = borels[b["label"]].label.split()
        pos_d1 = letters.index("d1")
        before = [t for t in letters[:pos_d1] if t.startswith("e")]
        if b["beta"] not in ["d1+%s" % t for t in before]:
            continue
        ok = b["dim"] >= 2
        log("  %s %s Z%s beta=%s: dim Sing %d, caps %d %d -> %s" % (b["alg"], b["word"], b["side"], b["beta"], b["dim"],
                                                                 b["points"][0]["a"], b["points"][0]["b"],
                                                                 "agrees with N7" if ok else "DISAGREES WITH N7"))
    log("DONE")


if __name__ == "__main__":
    main()
