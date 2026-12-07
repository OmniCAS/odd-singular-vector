"""Failure sets of 12-06 (Groebner bases in computations/borels/results/mixed_osp_*.log) against the components of
strat_all.py (OUTDIR/strat_osp_*.json).

    python3 compare_1206.py OUTDIR CLOSINGDIR      (CLOSINGDIR = computations/borels/results)

For each failing pair of 12-06 (positive letters): J = the ideal of the printed Groebner basis (its zero
set is {dim Sing >= 2}), K = the intersection of the ideals of the affine components found here.  The two
zero sets agree iff radical(J) = K (K is radical).  Checked with Singular (radical, std, reduce), exact over Q.
Same coordinates l0, l1, ... in both.
"""
import glob
import json
import os
import re
import subprocess
import sys
from fractions import Fraction as F

import sympy as sp

from osvlib import log


def parse_1206(closing):
    out = []
    for fn in sorted(glob.glob(closing + "/mixed_osp_*.log")):
        alg = word = None
        lines = open(fn).read().split("\n")
        i = 0
        while i < len(lines):
            l = lines[i]
            m = re.match(r"== (osp\(\d+\|\d+\)), letters (\S+);", l)
            if m:
                alg, word = m.group(1), m.group(2)
            m = re.match(r"  beta = (\S+): .*Groebner basis:", l)
            if m:
                gb = []
                i += 1
                while i < len(lines) and lines[i].startswith("        ") and not lines[i].strip().startswith("at lam"):
                    gb.append(lines[i].strip())
                    i += 1
                out.append((fn.rsplit("/", 1)[1], alg, word, m.group(1), gb))
                continue
            i += 1
    return out


def sing_poly(expr, xs):
    p = sp.Poly(sp.expand(sp.sympify(expr)), *xs)
    _, p = p.clear_denoms()
    return str(p.as_expr()).replace("**", "^")


def sing_lin(row, r):
    """row = c_0..c_{r-1}, d : sum c_i l_i + d = 0, as an integer polynomial"""
    vals = [F(x) for x in row]
    den = 1
    for v in vals:
        den = den * v.denominator // __import__("math").gcd(den, v.denominator)
    terms = []
    for i in range(r):
        c = vals[i] * den
        if c:
            terms.append("(%d)*l%d" % (int(c), i))
    c = vals[r] * den
    if c:
        terms.append("(%d)" % int(c))
    return "+".join(terms) if terms else "0"


def main():
    outdir, closing = sys.argv[1], sys.argv[2]
    strat = {}
    for fn in glob.glob(outdir + "/strat_osp_*.json"):
        for l in open(fn):
            r = json.loads(l)
            strat[(r["alg"], r["word"], r["beta"])] = r
    blocks = parse_1206(closing)
    log("12-06 failing pairs with a Groebner basis: %d" % len(blocks))
    os.makedirs(outdir + "/sing", exist_ok=True)
    nok = 0
    for fn, alg, word, beta, gb in blocks:
        rec = strat.get((alg, word, beta))
        if rec is None:
            log("  %s %s %s: no stratification record" % (alg, word, beta))
            continue
        r = len(rec["comps"][0]["rows"][0]) - 1 if rec["comps"] else None
        xs = sp.symbols("l0:%d" % r)
        J = [sing_poly(p, xs) for p in gb]
        Ks = ["ideal(%s)" % ",".join(sing_lin(row, r) for row in c["rows"]) for c in rec["comps"]]
        src = ["LIB \"primdec.lib\";", "ring R = 0, (%s), dp;" % ",".join("l%d" % i for i in range(r)),
               "ideal J = %s;" % ",".join(J)]
        for k, K in enumerate(Ks):
            src.append("ideal K%d = %s;" % (k, K))
        src.append("ideal K = %s;" % ("intersect(%s)" % ",".join("K%d" % k for k in range(len(Ks))) if len(Ks) > 1 else "K0"))
        src += ["ideal RJ = radical(J);", "ideal SK = std(K);", "ideal SR = std(RJ);",
                "print(string(size(reduce(RJ, SK))) + \" \" + string(size(reduce(K, SR))));", "quit;"]
        path = outdir + "/sing/cmp_%s_%s_%s.sing" % (alg.replace("(", "").replace(")", "").replace("|", "_"), word,
                                                      beta.replace("+", "p").replace("-", "m"))
        open(path, "w").write("\n".join(src) + "\n")
        res = subprocess.run(["Singular", "-q", path], capture_output=True, text=True, timeout=600)
        outl = res.stdout.strip().split("\n")[-1] if res.stdout.strip() else res.stderr.strip()
        ok = outl == "0 0"
        nok += ok
        log("  %s %s beta=%s: 12-06 Groebner basis %d polys, components here %d -> %s"
            % (alg, word, beta, len(gb), len(Ks), "same zero set" if ok else "DIFFERENT (%s)" % outl))
    log("same zero set: %d of %d" % (nok, len(blocks)))
    log("DONE")


if __name__ == "__main__":
    main()
