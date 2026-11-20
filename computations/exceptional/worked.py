"""Site data: a few worked displays "W = prod of shifted Casimirs = sum of chains = PBW form = c v", and
one experiment record summarising every root (from results/*.json).

    python worked.py            (runs the needed cases of run.py again in memory; writes site/)

Format as content/worked/*.json of the website (keys with `latex` hold KaTeX LaTeX; see site/README.md).
"""
import datetime
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from sage.all__sagemath_singular import QQ          # noqa: E402
from sage.misc.latex import latex                   # noqa: E402

import algebras as A                                # noqa: E402
import run as R                                     # noqa: E402
from scengine import Verma                          # noqa: E402

SITE = HERE / "site"
PICKS = [  # (case, beta in the text notation of results/*.json, id, note)
    ("D21", "e1 + e2 + e3", "d21-e1pe2pe3",
     "D(2,1;α), α an indeterminate; two simple ideals sl(2) ⊕ sl(2), so W is a sum over pairs of chains"),
    ("G3", "d", "g3-d", "G(3), the non-isotropic odd root δ (2δ is a root); one simple ideal G_2"),
    ("F4-i", "(d - e1 + e2 - e3)/2", "f4i-dme1pe2me3", "F(4), distinguished Borel (i): c is a non-zero constant"),
    ("F4-i", "(d + e1 - e2 + e3)/2", "f4i-dpe1me2pe3",
     "F(4) (i), one of the three roots of Proposition 8.10(c): c = K (λ + ρ_so(7), β̄) vanishes on a hyperplane, "
     "and there ∂_β W = K (β̄, β̄) v"),
    ("F4-ii", "(d + e1 - e2 + e3)/2", "f4ii-dpe1me2pe3", "F(4), Borel (ii): sl(2) ⊕ so(5), pairs of chains"),
]
LEGEND = {
    "D21": "l_i = λ(H_i) (i = 0, 1, 2; the copy of sl(2) of ε_{i+1}, Defs/D21.lean); f_γ is the basis vector V s of weight −γ",
    "G3": "l_0 = λ(K_0), l_1 = λ(K_1), l_2 = λ(H) (Defs/G3.lean, cartG); f_γ is the basis vector of weight −γ",
    "F4-i": "l_a = λ(T a a) (the coefficient of ε_{a+1}), l_3 = λ(H) (Defs/F4.lean, cartF); f_γ is the basis vector of weight −γ",
    "F4-ii": "as for F(4) (i), Defs/F4.lean; Borel (ii) of Table 3 (not in Lean)",
}


def terms(vec, g, name):
    out = []
    for wd in sorted(vec, key=lambda x: (-len(x), x)):
        c = vec[wd]
        if c == 0:
            continue
        cl = R.nice(c)[1] if hasattr(c, "is_constant") else latex(c)
        out.append({"word_latex": R.word_tex(g, name, wd), "coefficient_latex": cl})
    return out


def join(ts):
    s = ""
    for t in ts:
        c, wd = t["coefficient_latex"], t["word_latex"] + "\\,v_\\lambda"
        if c == "1":
            piece = wd
        elif c == "-1":
            piece = "-" + wd
        elif R_sum(c):
            piece = "(%s)\\,%s" % (c, wd)
        else:
            piece = "%s\\,%s" % (c, wd)
        if not s:
            s = piece
        elif piece.startswith("-"):
            s += " - " + piece[1:]
        else:
            s += " + " + piece
    return s or "0"


def R_sum(t):
    depth = 0
    for i, ch in enumerate(t):
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth -= 1
        elif ch in "+-" and depth == 0 and t[:i].strip():
            return True
    return False


def build(case, beta_text, ident, note, cache):
    if case not in cache:
        cache[case] = R.analyse(case)
    g, head, roots = cache[case]
    name = R.CASES[case]["name"]
    rt = next(r for r in roots if r["beta_text"] == beta_text)
    V0 = Verma(g, [g.K(0)] * g.r)
    chains = []
    for t in rt["_chains"]:
        vec = V0.act(g.byweight[tuple(t["final"])], V0.hwv())
        for kk, s in reversed(t["letters"]):
            vec = V0.act(kk, vec)
        vec = {x: c * t["scalar"] for x, c in vec.items()}
        parts = []
        for ch in t["parts"]:
            parts.append({"ideal": ch["ideal"],
                          "weights_latex": [name(mu, True) for mu in ch["weights"]],
                          "steps_latex": [name(g.wt[k], True) for k in ch["steps"]],
                          "N": str(ch["N"]),
                          "skipped_latex": [name(mu, True) for mu, _ in ch["skipped"]],
                          "factors_latex": [R.nice(f)[1] for _, f in ch["skipped"]]})
        letters = " ".join("e_{-(%s)}" % name(g.wt[g.byweight[tuple(-x for x in g.wt[kk])]], True)
                           for kk, _ in t["letters"])
        mono = (letters + " " if letters else "") + "f_{%s}" % name(tuple(-x for x in t["final"]), True)
        chains.append({"parts": parts, "coefficient_latex": R.nice(t["coefficient"])[1],
                       "monomial_latex": mono, "normal_form": terms(vec, g, name)})
    Wt = terms(rt["_W"], g, name)
    wt = terms(rt["_w"], g, name)
    rec = {
        "id": ident, "status": "computed", "case": case, "algebra": g.name, "algebra_latex": g.name.replace("alpha", "\\alpha"),
        "borel_simple_roots_latex": head["simple_roots_latex"], "beta_latex": rt["beta_latex"], "note": note,
        "coordinates": LEGEND[case],
        "setup": {"g0_ideals_latex": head["g0_ideals"], "g_minus1_weights_latex": head["g_minus1_weights"],
                  "U_i_latex": rt["U_i"], "casimir_values_latex": [c["latex"] for c in head["casimir_values"]],
                  "hyperplane_latex": rt["hyperplane"]["latex"] + " = 0", "weight_space_dim": rt["weight_space_dim"],
                  "pbw_words_latex": rt["pbw_words_latex"], "m0_latex": rt["m0_latex"],
                  "casimir_factors": rt["casimir_factors"]},
        "chains": chains,
        "equation_chain": {
            "casimir_latex": "W(\\lambda)=\\prod_{i}\\prod_{\\mu\\in U_i(-\\beta),\\,\\mu\\ne-\\beta}"
                             "\\big(\\Omega_i-c_i(\\lambda+\\mu)\\big)\\,f_\\beta v_\\lambda",
            "chains_latex": [("(%s)\\,%s\\,v_\\lambda" % (c["coefficient_latex"], c["monomial_latex"]))
                             for c in chains],
            "pbw_latex": join(Wt), "c_latex": rt["c"]["latex"], "v_latex": join(wt)},
        "W": Wt, "direct": {"v": wt, "inv_symbol_criterion": rt["inv_symbol_criterion"],
                            "every_lambda_statement": rt["every_lambda_statement"]},
        "comparison": {"casimir_equals_chains": rt["casimir_equals_chains"], "W_equals_c_v": rt["W_equals_c_w"],
                       "c_latex": rt["c"]["latex"], "c_constant": rt["c_constant"]},
        "point": rt["point"],
        "reproduce": ["python computations/exceptional/run.py %s" % case, "python computations/exceptional/worked.py"],
    }
    if "K" in rt:
        rec["special"] = {"K": rt["K"], "c_is_K_times_form": rt["c_is_K_times_form"],
                          "beta_bar_norm": rt.get("beta_bar_norm"), "W_zero_where_c_zero": rt.get("W_zero_on_c_zero"),
                          "derivative_equals_K_norm_v": rt.get("derivative_check")}
    return rec


def main():
    SITE.mkdir(exist_ok=True)
    cache = {}
    index = []
    for case, bt, ident, note in PICKS:
        rec = build(case, bt, ident, note, cache)
        (SITE / ("%s.json" % ident)).write_text(json.dumps(rec, indent=1, ensure_ascii=False))
        index.append({"id": ident, "algebra_latex": rec["algebra_latex"], "beta_latex": rec["beta_latex"],
                      "chains": len(rec["chains"]), "weight_space_dim": rec["setup"]["weight_space_dim"],
                      "c_latex": rec["c_latex"] if "c_latex" in rec else rec["comparison"]["c_latex"],
                      "agree": bool(rec["comparison"]["casimir_equals_chains"] and rec["comparison"]["W_equals_c_v"])})
    rows = []
    for f in sorted((HERE / "results").glob("*.json")):
        if f.name == "F4-iii-locus.json":
            continue
        d = json.loads(f.read_text())
        for r in d["roots"]:
            rows.append({"case": d["case"], "algebra": d["algebra"], "beta_latex": r["beta_latex"], "degree": r["degree"],
                         "weight_space_dim": r["weight_space_dim"], "every_lambda_statement": r.get("every_lambda_statement"),
                         "point_kernel_dim": r["point"]["kernel_dim"], "off_H_kernel_dim": r["point"]["off_H_kernel_dim"],
                         "chains": r.get("chains"), "casimir_equals_chains": r.get("casimir_equals_chains"),
                         "c_latex": r.get("c", {}).get("latex"), "W_equals_c_v": r.get("W_equals_c_w"),
                         "K": r.get("K"), "derivative_check": r.get("derivative_check")})
    loc = json.loads((HERE / "results" / "F4-iii-locus.json").read_text())
    exp = {"id": "exceptional-singular-vectors",
           "title": "Singular vectors of D(2,1;alpha), G(3), F(4): direct solution and the Casimir/chain formula",
           "question": "For every odd positive root, with lambda symbolic: is dim Sing = 1 on the hyperplane and 0 off "
                       "it, and does the product of shifted Casimir elements (Definition 8.6) equal the chain sum "
                       "(Proposition 8.10(a)) and c times the singular vector, with c as in Proposition 8.10(b), (c)?",
           "method": "Bracket tables transcribed from the trusted Lean definitions (Defs/D21.lean, G3.lean, F4.lean; "
                     "super Jacobi identity rechecked); SageMath over QQ[lambda] (QQ(alpha)[lambda] for D(2,1;alpha)); "
                     "elimination with constant pivots; Casimir elements of the simple ideals of [g_0, g_0] for the "
                     "trace form on g_{-1}; F(4) (iii): minors and Groebner bases.",
           "scale": "7 cases (D(2,1;alpha) with three Borel subalgebras, G(3), F(4) with Borel subalgebras (i), (ii), "
                    "(iii)), %d odd positive roots" % len(rows),
           "result": "Every root agrees with the paper: dim Sing = 1 on H and 0 off H for every lambda; Casimir product "
                     "= chain sum = c v; c a non-zero constant except for the three roots of F(4) (i), where "
                     "c = K (lambda + rho_so(7), beta-bar) and d_beta W = K (beta-bar, beta-bar) v there. F(4) (iii) "
                     "(no formula): the same dimensions for every lambda, including the two roots of degree 3.",
           "outcome": "confirmed", "reproduce": "python computations/exceptional/run.py && python computations/exceptional/f4iii_locus.py",
           "generated_at": datetime.datetime.now().astimezone().isoformat(timespec="seconds"),
           "rows": rows, "f4_iii_degree3": loc}
    (SITE / "experiment.json").write_text(json.dumps(exp, indent=1, ensure_ascii=False))
    (SITE / "index.json").write_text(json.dumps(index, indent=1, ensure_ascii=False))
    print("site files:", len(index) + 2)


if __name__ == "__main__":
    main()
