"""Markdown tables (those of the report of 2026-12-07) from the JSON outputs of strat_all.py, taskA.py, taskC.py.

    python3 report_tables.py DIR          (DIR = the output directory of the runs)

Reads only JSON files (no computation).
"""
import glob
import json
import sys
from collections import Counter, defaultdict


def jl(fn):
    return [json.loads(l) for l in open(fn)]


def main():
    d = sys.argv[1]
    # ---------------------------------------------------------------- stratification summary
    strat = []
    for fn in sorted(glob.glob(d + "/strat_osp_*.json")):
        strat += jl(fn)
    per = defaultdict(Counter)
    for r in strat:
        pos = "-" not in r["word"]
        per[r["alg"]][(r["verdict"], pos)] += 1
    print("### stratification: pairs per algebra (positive letters / sign variants)\n")
    print("| algebra | Borels | pairs | HOLDS | FAILS | of which positive letters: pairs, FAILS |")
    print("|---|---|---|---|---|---|")
    tot = Counter()
    for alg in sorted(per, key=lambda s: (int(s[4:s.index("|")]), int(s[s.index("|") + 1:-1]))):
        c = per[alg]
        nb = len({r["label"] for r in strat if r["alg"] == alg})
        n = sum(c.values())
        h = c[("HOLDS", True)] + c[("HOLDS", False)]
        f = c[("FAILS", True)] + c[("FAILS", False)]
        npos = c[("HOLDS", True)] + c[("FAILS", True)]
        other = n - h - f
        print("| %s | %d | %d | %d | %d | %d, %d |%s" % (alg, nb, n, h, f, npos, c[("FAILS", True)],
                                                      "" if not other else " other: %d" % other))
        tot.update({"pairs": n, "H": h, "F": f, "pos": npos, "posF": c[("FAILS", True)]})
    print("| total | | %d | %d | %d | %d, %d |\n" % (tot["pairs"], tot["H"], tot["F"], tot["pos"], tot["posF"]))
    # ---------------------------------------------------------------- task A
    strat_idx = {(r["alg"], r["label"], r["beta"]): r for r in strat}
    A = []
    for fn in sorted(glob.glob(d + "/taskA_*.json")):
        A += jl(fn)
    print("### task A: components (dim >= 2: `comps`; dim >= 3: `comps3`)\n")
    print("| algebra | Borel (letters) | beta | | component | type | dim Sing | class | Q: best S+/S- in one Borel | "
          "class-wide: S+, S-, together | with non-isotropic/even simple roots |")
    print("|---|---|---|---|---|---|---|---|---|---|---|")
    stats = Counter()
    for a in A:
        s = strat_idx[(a["alg"], a["label"], a["beta"])]
        comp = s[a["tag"]][a["ci"]]
        typ = "Λ" if comp["Llin"] else ("κ" if comp["Klin"] else "neither")
        eqs = ", ".join(a["L"]) if typ != "κ" else ", ".join(a["K"])
        p = a["points"][0]
        cw = p["classwide"]
        stats[(a["tag"], p["Q"], cw["Sclass"] >= cw["dim"], cw["SallClass"] >= cw["dim"])] += 1
        print("| %s | `%s` | %s | %s | %s | %s | %d%s | %d | %s %d | %d, %d, %d | %d |"
              % (a["alg"], a["label"], a["beta"], "≥2" if a["tag"] == "comps" else "≥3", eqs, typ, p["dim"],
                 "" if a["same"] else " (points differ)", len(p["class"]), "yes" if p["Q"] else "**no**",
                 p["bestS"], cw["SplusClass"], cw["SminusClass"], cw["Sclass"], cw["SallClass"]))
    print()
    print("task A statistics (tag, Q, class-wide isotropic spans Sing, with all simple roots spans Sing): %s\n"
          % dict(stats))
    # ---------------------------------------------------------------- task C
    for alg in ("G3", "F4"):
        fn = d + "/taskC_%s.json" % alg
        try:
            C = jl(fn)
        except FileNotFoundError:
            continue
        print("### task C: %s\n" % alg)
        cnt = Counter(r["verdict"] for r in C)
        print("verdicts: %s\n" % dict(cnt))
        print("| Borel | beta | weight space | component (Lambda) | kappa | dim in h* | dim Sing | class | "
              "best S+/S- in one Borel | class-wide S+, S-, together | with all simple roots |")
        print("|---|---|---|---|---|---|---|---|---|---|---|")
        for r in C:
            if r["verdict"] == "HOLDS":
                continue
            for c in r.get("comps", []):
                p = c["points"][0]
                best = max(max(x["Splus"], x["Sminus"]) for x in p["class"])
                cw = p["classwide"]
                print("| [%d] | %s | %d | %s | %s | %d | %d | %d | %d | %d, %d, %d | %d |"
                      % (r["borel"], r["beta"], r["ws"], ", ".join(c["L"]), ", ".join(c["K"]), c["dim"], c["gen"],
                         len(p["class"]), best, cw["SplusClass"], cw["SminusClass"], cw["Sclass"], cw["SallClass"]))
        print()


if __name__ == "__main__":
    main()
