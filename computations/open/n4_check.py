"""Corollary N4 against the two-branch data of taskB.py (see README.md).

    python3 n4_check.py OUTDIR

For every two-branch set (C; alpha, alpha'; beta; side) of OUTDIR/taskB_*.json: are the hypotheses of
Corollary N4 satisfied, i.e. alpha and alpha' have coefficient 1 in beta (simple roots of C), and
gamma_i = beta - alpha_i is a positive root of C whose support is of type A?  "Type A" is tested as: the
support roots can be ordered as x_0 - x_1, x_1 - x_2, ..., x_{r-1} - x_r for signed letters x_j = +-eps,
+-delta with pairwise different letters (as in the proof of N7: delta + eps = delta - (-eps)).
If N4 applies, dim Sing must be >= 2; a set with N4's hypotheses and dim 1 contradicts N4.
"""
import glob
import itertools
import json
import sys
from collections import Counter
from fractions import Fraction as F

from osvlib import log, osp_algebra, solve_square

ALGS = {"osp(4|2)": (4, 1), "osp(3|4)": (3, 2), "osp(6|2)": (6, 1), "osp(4|4)": (4, 2), "osp(5|4)": (5, 2),
        "osp(3|6)": (3, 3), "osp(6|4)": (6, 2)}


def signed_pairs(w):
    """representations of the root w as u - v with signed letters u, v (index, sign); [] if none"""
    nz = [(i, x) for i, x in enumerate(w) if x != 0]
    if len(nz) != 2 or any(abs(x) != 1 for _, x in nz):
        return []
    (i, a), (j, b) = nz
    # w = a e_i + b e_j = (a e_i) - (-b e_j) = (b e_j) - (-a e_i)
    return [((i, a), (j, -b)), ((j, b), (i, -a))]


def type_A(roots):
    for perm in itertools.permutations(roots):
        reps = [signed_pairs(w) for w in perm]
        if any(not r for r in reps):
            return False
        for choice in itertools.product(*reps):
            ok = all(choice[t][1] == choice[t + 1][0] for t in range(len(choice) - 1))
            if not ok:
                continue
            letters = [choice[0][0]] + [c[1] for c in choice]
            if len({l[0] for l in letters}) == len(letters):
                return True
    return False


def main():
    outdir = sys.argv[1]
    recs = []
    for fn in sorted(glob.glob(outdir + "/taskB_*.json")):
        recs += [json.loads(l) for l in open(fn)]
    algs = {}
    for name, (M, n) in ALGS.items():
        A = osp_algebra(M, n)
        algs[name] = (A, {B.label: B for B in A.borels(A.start)})
    stats = Counter()
    for b in recs:
        A, borels = algs[b["alg"]]
        C = borels[b["label"]]
        g = C.g
        simple = [tuple(g.wt[a]) for a in C.simple]
        byfmt = {A.fmt(w): w for w in simple}
        beta = next(tuple(g.wt[a]) for a in g.pos if A.fmt(g.wt[a]) == b["beta"])
        # coefficients of beta in the simple roots: solve S^T c = beta
        r = A.rank
        St = [[F(simple[j][i]) for j in range(r)] for i in range(r)]
        coef = solve_square(St, [F(x) for x in beta])
        posw = {tuple(g.wt[a]) for a in g.pos}
        n4 = True
        why = []
        for an in (b["alpha"], b["alpha2"]):
            al = byfmt[an]
            c = coef[simple.index(al)]
            gam = tuple(x - y for x, y in zip(beta, al))
            if c != 1:
                n4 = False
                why.append("coefficient of %s is %s" % (an, c))
                continue
            if gam not in posw:
                n4 = False
                why.append("beta - %s is not a root" % an)
                continue
            gc = solve_square(St, [F(x) for x in gam])
            supp = [simple[j] for j in range(r) if gc[j] != 0]
            if not type_A(supp):
                n4 = False
                why.append("support of beta - %s not of type A (%s)" % (an, [A.fmt(w) for w in supp]))
        key = ("N4 applies" if n4 else "N4 does not apply", b["dim"] >= 2)
        stats[key] += 1
        if n4 and b["dim"] < 2:
            log("CONTRADICTION WITH N4: %s %s Z%s(%s, %s) beta=%s: dim %d" % (b["alg"], b["word"], b["side"],
                                                                         b["alpha"], b["alpha2"], b["beta"], b["dim"]))
        if not n4 and b["dim"] >= 2:
            log("dim >= 2 without N4: %s %s Z%s(%s, %s) beta=%s: %s" % (b["alg"], b["word"], b["side"], b["alpha"],
                                                                       b["alpha2"], b["beta"], "; ".join(why)))
    log("summary (N4 hypotheses, dim Sing >= 2): %s" % dict(stats))
    log("DONE")


if __name__ == "__main__":
    main()
