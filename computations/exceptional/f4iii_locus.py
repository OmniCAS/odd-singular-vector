"""F(4), Borel (iii): where on the hyperplane can dim Sing_beta(lam) exceed its generic value 1?

    python f4iii_locus.py

For the two odd positive roots of degree 3 (no formula; the constant-pivot elimination does not apply):
D(lam) is the matrix of "every simple root vector kills w" on U(n^-)_{-beta}, lam on the hyperplane H
(symbolic).  Its generic rank is n - 1 (n = number of PBW words).  The rank drops exactly on the common
zeros of the (n-1)-minors.  We compute some (n-1)-minors (one column left out, rows chosen at a random
rational point so that the minor is not identically zero) and a Groebner basis of the ideal they
generate: if it is the unit ideal, the rank is n - 1 at EVERY lam in H, i.e. dim Sing_beta(lam) = 1 on all
of H (computed).  Off H: n x n minors with lam free, each = h^k q (h = 2(lam+rho,beta)-(beta,beta)); minors are
added (rows chosen at points of the remaining common zeros of the q's) until the q's generate the unit
ideal: then the minors vanish only on H, D(lam) has full rank n off H, i.e. Sing_beta(lam) = 0 there.
Writes results/F4-iii-locus.json.
"""
import json
import random
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from sage.all__sagemath_singular import QQ, PolynomialRing, matrix   # noqa: E402

import algebras as A                                                # noqa: E402
from scengine import System                                         # noqa: E402


def main():
    t0 = time.time()
    g = A.F4("iii")
    forms = g.invariant_form()
    form = g.weight_form(forms[0])
    rho = g.rho()
    rng = random.Random(4)
    Rf = PolynomialRing(QQ, g.coord_names)
    lam = list(Rf.gens())
    out = []
    for kb in sorted([k for k in g.pos if g.par[k] and g.degree(g.wt[k]) == 3], key=lambda k: g.height[k]):
        t1 = time.time()
        beta = g.wt[kb]
        hyp = Rf(2 * form([lam[c] + rho[c] for c in range(g.r)], beta) - form(beta, beta))
        cv = max(c for c in range(g.r) if hyp.monomial_coefficient(lam[c]) != 0)
        a = hyp.monomial_coefficient(lam[cv])
        sol = -(hyp - a * lam[cv]) / a
        free = [c for c in range(g.r) if c != cv]
        SH = PolynomialRing(QQ, [g.coord_names[c] for c in free])
        lamH = [None] * g.r
        for c, x in zip(free, SH.gens()):
            lamH[c] = x
        lamH[cv] = SH(sol.subs({lam[c]: lamH[c] for c in free}))
        Sy = System(g, beta, g.simple)
        M = Sy.matrix(SH, lamH).dense_matrix()
        n = Sy.ncols
        FH = SH.fraction_field()
        grank = M.change_ring(FH).rank()
        minors = []
        for drop in range(n):
            cols = [j for j in range(n) if j != drop]
            for attempt in range(2):
                pt = {x: QQ(rng.randint(-50, 50)) for x in SH.gens()}
                Mp = M.matrix_from_columns(cols).apply_map(lambda e: e.subs(pt)).change_ring(QQ)
                piv = Mp.transpose().pivots()
                if len(piv) < n - 1:
                    continue
                rows = list(piv)
                if attempt == 1:                       # a second, different row choice
                    order = list(range(M.nrows()))
                    rng.shuffle(order)
                    Mp2 = Mp.matrix_from_rows(order)
                    piv2 = Mp2.transpose().pivots()
                    rows = sorted(order[i] for i in piv2)
                d = M.matrix_from_rows_and_columns(rows, cols).det()
                if d != 0:
                    minors.append(d)
        I = SH.ideal(minors)
        G = I.groebner_basis()
        unit = G == [1] or (len(G) == 1 and G[0].is_constant())
        rec = {"beta": A.name_F4(beta), "beta_latex": A.name_F4(beta, True), "words": n, "equations": M.nrows(),
               "hyperplane": "%s = %s" % (g.coord_names[cv], lamH[cv]), "generic_rank": int(grank),
               "generic_nullity_on_H": int(n - grank), "minors_used": len(minors),
               "minor_degrees": sorted({int(m.degree()) for m in minors}),
               "ideal_of_minors_is_unit": bool(unit),
               "groebner_basis": [str(x) for x in G] if not unit else ["1"],
               "seconds": round(time.time() - t1, 1)}
        if not unit:
            rec["dimension_of_zero_set"] = int(I.dimension())
        # off H: the n x n minors (lam free) vanish exactly on H iff h lies in the radical of their ideal
        Mf = Sy.matrix(Rf, lam).dense_matrix()
        full = []
        for attempt in range(16):
            pt = {x: QQ(rng.randint(-50, 50)) for x in Rf.gens()}
            order = list(range(Mf.nrows()))
            rng.shuffle(order)
            Mp = Mf.matrix_from_rows(order).apply_map(lambda e: e.subs(pt)).change_ring(QQ)
            piv = Mp.transpose().pivots()
            if len(piv) < n:
                continue
            rows = sorted(order[i] for i in piv)
            d = Mf.matrix_from_rows(rows).det()
            if d != 0:
                full.append(d)
        rec["full_minors_divisible_by_h"] = all(d % hyp == 0 for d in full)
        quots = []
        for d in full:
            k = 0
            while d % hyp == 0:
                d = d // hyp
                k += 1
            quots.append((d, k))
        # refine: while the non-h parts have common zeros, add a minor that does not vanish at a point of
        # each remaining (linear) component, chosen by the pivots of D at that point
        rounds, certified = 0, False
        while rounds < 10:
            Jq = Rf.ideal([q for q, _ in quots])
            Gq = Jq.groebner_basis()
            if len(Gq) == 1 and Gq[0].is_constant():
                certified = True
                break
            rounds += 1
            progress = False
            for P in Jq.radical().primary_decomposition():
                gens = P.gens()
                if not all(q.degree() == 1 for q in gens):
                    continue
                Ml = matrix(QQ, [[q.monomial_coefficient(x) for x in Rf.gens()] for q in gens])
                rhs = [-q.constant_coefficient() for q in gens]
                piv = Ml.pivots()
                freev = [i for i in range(g.r) if i not in piv]
                for trial in range(5):
                    v = [None] * g.r
                    for i in freev:
                        v[i] = QQ(rng.randint(-20, 20))
                    sub = Ml.matrix_from_columns(list(piv))
                    rest = [rhs[k] - sum(Ml[k, i] * v[i] for i in freev) for k in range(len(gens))]
                    xs = sub.solve_right(matrix(QQ, [[x] for x in rest]))
                    for a_, i in enumerate(piv):
                        v[i] = xs[a_, 0]
                    if hyp.subs(dict(zip(Rf.gens(), v))) == 0:
                        continue
                    Mp = Mf.apply_map(lambda e: e.subs(dict(zip(Rf.gens(), v)))).change_ring(QQ)
                    pv = Mp.transpose().pivots()
                    if len(pv) < n:
                        rec.setdefault("rank_drops_off_H_at", []).append([str(x) for x in v])
                        continue
                    d = Mf.matrix_from_rows(list(pv)).det()
                    k = 0
                    while d % hyp == 0:
                        d = d // hyp
                        k += 1
                    quots.append((d, k))
                    progress = True
                    break
            if not progress:
                break
        rec["full_minors_used"] = len(quots)
        rec["refinement_rounds"] = rounds
        rec["h_multiplicity_in_minors"] = sorted({k for _, k in quots})
        rec["off_H_full_rank_certified"] = bool(certified)
        rec["seconds"] = round(time.time() - t1, 1)
        out.append(rec)
        print(rec["beta"], "| n", n, "rows", M.nrows(), "| generic nullity", n - grank, "| minors", len(minors),
              "| unit ideal:", unit, "| full minors", len(full), "divisible by h", rec["full_minors_divisible_by_h"],
              "h multiplicity", rec["h_multiplicity_in_minors"], "rounds", rec["refinement_rounds"],
              "off-H full rank certified", rec["off_H_full_rank_certified"], rec.get("rank_drops_off_H_at", ""),
              "| %.1f s" % rec["seconds"], flush=True)
    (HERE / "results").mkdir(exist_ok=True)
    (HERE / "results" / "F4-iii-locus.json").write_text(json.dumps(out, indent=1, ensure_ascii=False))
    print("total %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    main()
