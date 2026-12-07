#!/usr/bin/env bash
# Run `comparator` on every challenge/solution pair of this repository:
#   comparator/singular.json   Theorem 1: S v is annihilated by n^+ and has weight lam - beta
#   comparator/existence.json  Theorem 1: the Verma module is not zero; S v is a singular vector (not zero)
#   comparator/main.json       Theorem 1: uniqueness of the singular vector; Hom(M(lam - beta), M(lam)) = C
#   comparator/examples.json   Example 2: the three explicit formulas for S
#   comparator/osp.json        Proposition 9 (osp): S v is annihilated by n^+ and has weight lam - beta
#   comparator/osp-existence.json  Proposition 9 (osp): the Verma module is not zero; S v is a singular vector
#   comparator/osp-unique.json     Proposition 9 (osp): uniqueness; Hom(M(lam - beta), M(lam)) = C
#   comparator/osp-plus-unique.json  Conjecture 8 (beta = delta_s + eps_t): uniqueness for every weight, dim Hom <= 1, both series
#   comparator/osp-plus.json         Conjecture 8 (beta = delta_s + eps_t): existence for both series; the conjecture for osp(2M+1|2N)
#   comparator/osp-conjecture.json   Conjecture 8 (beta = delta_s + eps_t) for osp(2M+1|2N) and osp(2M|2N): Hom(M(lam - beta), M(lam)) = C
#   comparator/osp-chain.json        the chain-sum formula (not in the paper): weight, annihilated by n^+, singular vector; roots delta_s +- eps_t and delta_s
#   comparator/osp-chain-zero.json   the chain-sum vector: where it vanishes (never, or exactly on l_t = 0 for osp(2M|2N) and delta_s + eps_t); it spans
#   comparator/osp-chain-unique.json the chain-sum vector spans for delta_s - eps_t and for delta_s; Hom(M(lam - delta_s), M(lam)) = C
#   comparator/osp-chain-deriv.json  osp(2M|2N), delta_s + eps_t, on l_t = 0 where the chain-sum vector vanishes: its derivative along beta is a singular vector and spans
#   comparator/osp-chain-unique-all.json  the chain-sum vector spans for delta_s and Hom(M(lam - delta_s), M(lam)) = C, for every M (including osp(1|2N))
#   comparator/osp-eps.json          osp(2M|2N), Borel subalgebra with the eps's first, roots eps_p +- delta_q: weight, primitive, not zero, spans, Hom = C, zero off the hyperplane
#   comparator/d21.json              D(2,1;alpha), Borel subalgebra of Table 3, roots eps_1 +- eps_2 +- eps_3: weight, primitive, not zero, spans, Hom = C, zero off the hyperplane
#   comparator/g3.json               G(3), Borel subalgebra of Table 3, the seven odd positive roots delta + mu: singular vectors form a line on 2 (lam + rho, beta) = (beta, beta), Hom = C, zero and Hom = 0 off it
#   comparator/f4.json               F(4), distinguished Borel subalgebra (row (i) of Table 3), the eight odd positive roots (delta +- eps_1 +- eps_2 +- eps_3)/2: singular vectors form a line on the hyperplane, Hom = C, zero and Hom = 0 off it
#   comparator/gl-off-hyperplane.json  gl(m|n), Theorem 1 off the hyperplane: no singular vector of weight lam - beta and Hom = 0 when lam is not beta-atypical (the Casimir argument)
#   comparator/g3-formula.json       G(3), Definition 8.6: the Casimir element of G_2 (central in G_2, its eigenvalue), the vector W(lam) v has weight lam - beta, is annihilated by n+ on the hyperplane, never vanishes, spans
#   comparator/f4-formula.json       F(4) (i), Definition 8.6: the Casimir element of so(7), W(lam) v has weight lam - beta, is annihilated by n+ on the hyperplane, never vanishes for five roots, vanishes exactly on (lam + rho_so7, beta_bar) = 0 for three, spans where it is not zero
#   comparator/d21-borel.json        D(2,1;alpha), the other two Borel subalgebras with one odd simple root (eps_{k+1} first): weight, primitive, not zero, spans, Hom = C, zero off the hyperplane (by an isomorphism permuting the three sl(2))
#   comparator/f4ii.json            F(4), Borel subalgebra of row (ii) of Table 3, the eight odd positive roots (eps_1 +- eps_2 +- eps_3 +- delta)/2: singular vectors form a line on the hyperplane, Hom = C, zero and Hom = 0 off it
#   comparator/glshapovalov.json     gl(m|n), LLW Corollary 3 (existence half): theta_beta v = S_{-beta} v for every lam; theta_beta is a Shapovalov element
#   comparator/osp-example10.json    LLW Example 10 (osp(6|2), beta = delta_1 + eps_1), two monomials corrected: weight, never zero, primitive and spanning on the hyperplane; the chain-sum vector is -2 (lam_1 + 2) times it
#   comparator/osp-chain-div.json    osp(2M|2N), beta = delta_s + eps_t: the chain-sum vector divided by 2 l_t is a polynomial family that never vanishes, and half the derivative of the chain sum where l_t = 0
#   comparator/gl-second.json        gl(m|n), the second Borel subalgebra (odd positions first): S2 v singular of weight lam - beta, unique, Hom = C, zero off the hyperplane (via U(gl(m|n)) = U(gl(n|m)) along finAddFlip)
#   comparator/sl.json               sl(m|n), m /= n: the Verma module restricts to the sl Verma module (a contraction, no PBW); singular vectors, uniqueness, Hom = C, zero off the hyperplane
#   comparator/f4ii-formula.json     F(4) row (ii), Definition 8.6: the Casimir elements of sl(2) and so(5), W(lam) v has weight lam - beta, is annihilated by n+ on the hyperplane, never vanishes, spans
#   comparator/f4-div.json           F(4) (i), the three roots where W vanishes on a hyperplane: W = linB7 . v(lam) with v a polynomial family in U(n-) that never vanishes, of weight lam - beta, primitive on the hyperplane
#   comparator/sl-second.json        sl(m|n), m /= n, second Borel subalgebra: restriction of Verma modules, singular vectors, uniqueness, Hom = C, zero off the hyperplane
#   comparator/sl-env.json           m /= n: the subalgebra Usl of U(gl(m|n)) is the enveloping algebra of sl(m|n) (no PBW)
#   comparator/d21-mixed.json        D(2,1;alpha), Borel subalgebra with three odd simple roots, beta = eps_1 + eps_2 + eps_3, lam = 0: a counterexample, the singular vectors of weight -beta form a plane (Hom has dimension at least 2)
#   comparator/d21-mixed-all.json    D(2,1;alpha), three odd simple roots, beta = eps_1 + eps_2 + eps_3, every lam: zero and Hom = 0 off the hyperplane, a line and Hom = C on it for lam /= 0, beta, a plane and dim Hom = 2 for lam = 0 and lam = beta
#   comparator/osp-off-hyperplane.json  off the hyperplane 2 (lam + rho, beta) = (beta, beta): no singular vector of weight lam - beta, Hom = 0; roots delta_s +- eps_t and delta_s
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
for config in comparator/singular.json comparator/existence.json comparator/main.json comparator/examples.json comparator/osp.json comparator/osp-existence.json comparator/osp-unique.json comparator/osp-plus-unique.json comparator/osp-plus.json comparator/osp-conjecture.json comparator/osp-chain.json comparator/osp-chain-zero.json comparator/osp-chain-unique.json comparator/osp-chain-deriv.json comparator/osp-off-hyperplane.json comparator/osp-chain-unique-all.json comparator/osp-eps.json comparator/d21.json comparator/g3.json comparator/f4.json comparator/gl-off-hyperplane.json comparator/g3-formula.json comparator/f4-formula.json comparator/d21-borel.json comparator/f4ii.json comparator/glshapovalov.json comparator/osp-example10.json comparator/osp-chain-div.json comparator/gl-second.json comparator/sl.json comparator/f4ii-formula.json comparator/f4-div.json comparator/sl-second.json comparator/sl-env.json comparator/d21-mixed.json comparator/d21-mixed-all.json; do
  echo "=== $config"
  "$ROOT/scripts/comparator/run.sh" "$config"
done
