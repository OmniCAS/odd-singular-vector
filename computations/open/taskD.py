"""Task D (2026-12-07, see README.md): gl(n|n) (n = 4), distinguished Borel subalgebra,
Sing_{beta + k sigma}(lam) for k = 1, ..., n - 1 and every odd positive root beta.

    python3 taskD.py count N
    python3 taskD.py sym N [--only p:q:k,...] [--budget S]
    python3 taskD.py points N [--only p:q:k,...] [--per C]

Conventions (as computations/borels/sl_nn_locus.py): positions 0..N-1 of gl(N|N) are even, N..2N-1 odd; the weight
of E_{p,q} is e_p - e_q; beta = e_p - e_q (p < N <= q) is eps_{p+1} - delta_{q-N+1};
sigma = (1, ..., 1, -1, ..., -1).  The weight space of M(lam) of weight lam - beta - k sigma is non-zero
only for 1 + k N <= N^2 (a word has 1 + k N distinct odd letters).

count  : the dimensions of the weight spaces and of the systems e_alpha w = 0.
sym    : the system over QQ[l0, ..., l_{2N-1}] (lam a vector of indeterminates), reduced with non-zero
         constant pivots (as sl_nn_locus.py, with sparse polynomial rows).  If no unknown is left,
         Sing_{beta + k sigma}(lam) = 0 for EVERY lam (computed).  Otherwise the residual system is
         written out.
points : lam at rational points of the sets of Proposition N8 (lam = 0; random points of every
         component of case 1 (A = C, a_a = c_b) and of the sets A = C with a_a != c_b; case 2 for k = 1;
         case 3 for k >= 2), random.Random(n); the rank of the system modulo two large primes.  Full
         column rank modulo a prime certifies Sing = 0 at that point (a non-zero maximal minor modulo p is
         non-zero over Q); otherwise the exact rank over Q is computed (fractions).
"""
import itertools
import json
import random
import sys
import time
from fractions import Fraction as F

from osvlib import log, ring, QQ, qq
from superpbw import Verma
from all_borels_check import gl_word  # noqa: E402

PRIMES = (2147483629, 2147483587)


def setup(N):
    word = (0,) * N + (1,) * N
    g = gl_word(word)
    install_fast_words(g, 2 * N)
    return g


def install_fast_words(g, N):
    """Replace g.words_of_weight by an enumeration of the exponent matrices: a PBW monomial of U(n^-) is
    a family x_{q,p} >= 0 (q > p; E_{q,p} has weight e_q - e_p; x <= 1 for odd ones) with
    out_p - in_p = gamma_p, out_p = sum_q x_{q,p}, in_p = sum_p' x_{p,p'}, where -gamma is the target.
    Columns p = 0, 1, ... are filled in turn: in_p is known when column p is reached, so out_p is fixed.
    The result is the same set of words (tuples of positions in g.neg, non-decreasing) as the generic
    enumeration; checked against it for gl(2|2) and gl(3|3) by taskD.py selftest."""
    pos_of = {}
    for i, a in enumerate(g.neg):
        w = g.wt[a]
        q, p = w.index(1), w.index(-1)
        pos_of[(q, p)] = (i, g.par[a])
    orig = g.words_of_weight

    def fast(target):
        gamma = [-x for x in target]
        out = []
        inn = [0] * N
        x = {}

        def col(p):
            if p == N:
                word = []
                for (q, pp), e in x.items():
                    word += [pos_of[(q, pp)][0]] * e
                out.append(tuple(sorted(word)))
                return
            need = gamma[p] + inn[p]
            if need < 0:
                return
            rows = list(range(p + 1, N))
            if not rows:
                if need == 0:
                    col(p + 1)
                return

            def dist(j, left):
                if j == len(rows) - 1:
                    q = rows[j]
                    if pos_of[(q, p)][1] and left > 1:
                        return
                    if left:
                        x[(q, p)] = left
                        inn[q] += left
                    col(p + 1)
                    if left:
                        del x[(q, p)]
                        inn[q] -= left
                    return
                q = rows[j]
                top = min(left, 1) if pos_of[(q, p)][1] else left
                for e in range(top + 1):
                    if e:
                        x[(q, p)] = e
                        inn[q] += e
                    dist(j + 1, left - e)
                    if e:
                        del x[(q, p)]
                        inn[q] -= e
            dist(0, need)
        col(0)
        return sorted(out)
    g.words_of_weight = fast
    g._orig_words = orig


def gamma_of(N, p, q, k):
    gm = [k] * N + [-k] * N
    gm[p] += 1
    gm[q] -= 1
    return gm


def jobs(N, only):
    out = []
    for p in range(N):
        for q in range(N, 2 * N):
            for k in range(1, N):
                if 1 + k * N > N * N:
                    continue
                if only and (p, q, k) not in only:
                    continue
                out.append((p, q, k))
    return out


def parse_only(opts):
    if "only" not in opts:
        return None
    return {tuple(int(t) for t in x.split(":")) for x in opts["only"].split(",")}


# ---------------------------------------------------------------- symbolic

def sym_eliminate(rows, ncols, deadline):
    """Sparse elimination with non-zero constant pivots over a polynomial ring (PolyElement entries)."""
    rows = [dict(r) for r in rows if r]
    free = set(range(ncols))
    # column -> set of row indices
    colrows = {}
    for i, r in enumerate(rows):
        for c in r:
            colrows.setdefault(c, set()).add(i)
    alive = set(range(len(rows)))
    npiv = 0
    progress = True
    while progress:
        progress = False
        # candidates: rows with a constant entry; prefer short rows
        cand = []
        for i in alive:
            r = rows[i]
            for c, x in r.items():
                if x.is_ground and x != 0:
                    cand.append((len(r), len(colrows.get(c, ())), i, c))
                    break
        if not cand:
            break
        cand.sort()
        for _, _, i, c in cand:
            if i not in alive or c not in rows[i] or not rows[i][c].is_ground:
                continue
            if time.time() > deadline:
                raise TimeoutError
            prow = rows[i]
            inv = 1 / prow[c].LC if hasattr(prow[c], "LC") else 1 / prow[c]
            alive.discard(i)
            free.discard(c)
            for cc in prow:
                colrows[cc].discard(i)
            for j in list(colrows.get(c, ())):
                r = rows[j]
                f = r[c] * inv
                for cc, x in prow.items():
                    y = r.get(cc)
                    y = -f * x if y is None else y - f * x
                    if y == 0:
                        if cc in r:
                            del r[cc]
                            colrows[cc].discard(j)
                    else:
                        if cc not in r:
                            colrows.setdefault(cc, set()).add(j)
                        r[cc] = y
                if not r:
                    alive.discard(j)
            npiv += 1
            progress = True
    resid = [rows[i] for i in alive if rows[i]]
    return npiv, free, resid


def run_sym(N, only, budget):
    g = setup(N)
    R, *xs = ring(",".join("l%d" % i for i in range(2 * N)), QQ)
    V = Verma(g, list(xs), conv=lambda x: R(qq(x)))
    allzero = True
    for p, q, k in jobs(N, only):
        t0 = time.time()
        gm = gamma_of(N, p, q, k)
        words, rows = V.singular_system(gm)
        t1 = time.time()
        try:
            npiv, free, resid = sym_eliminate(rows, len(words), time.time() + budget)
        except TimeoutError:
            log("beta = e%d - e%d, k = %d: weight space %d, equations %d: UNDECIDED (budget %ss)"
                % (p, q, k, len(words), len(rows), budget))
            allzero = False
            continue
        log("beta = e%d - e%d (eps_%d - delta_%d), k = %d: weight space %d, equations %d; %d constant pivots; "
            "%d unknown(s) left, %d residual equation(s); %.1fs + %.1fs"
            % (p, q, p + 1, q - N + 1, k, len(words), len(rows), npiv, len(free), len(resid), t1 - t0,
               time.time() - t1))
        if free:
            allzero = False
            polys = set()
            for row in resid:
                for x in row.values():
                    polys.add(str(x.factor_list()))
            for x in sorted(polys)[:30]:
                log("      ", x)
    log("gl(%d|%d): Sing_{beta + k sigma}(lam) = 0 for every lam for all pairs run: %s" % (N, N, allzero))


# ---------------------------------------------------------------- points

def rank_mod(rows, ncols, pr):
    """rank modulo the prime pr of a sparse system with Fraction entries (dict rows)"""
    M = []
    for r in rows:
        d = {}
        for c, x in r.items():
            x = F(x)
            v = x.numerator % pr * pow(x.denominator % pr, pr - 2, pr) % pr
            if v:
                d[c] = v
        if d:
            M.append(d)
    rank = 0
    pivrow = {}                       # column -> reduced row with leading column
    for d in M:
        d = dict(d)
        while d:
            c = min(d)
            if c in pivrow:
                pr_row = pivrow[c]
                f = d[c]
                for cc, x in pr_row.items():
                    y = (d.get(cc, 0) - f * x) % pr
                    if y:
                        d[cc] = y
                    else:
                        d.pop(cc, None)
            else:
                inv = pow(d[c], pr - 2, pr)
                pivrow[c] = {cc: x * inv % pr for cc, x in d.items()}
                rank += 1
                break
    return rank


def n8_points(N, p, q, k, rng, per):
    """Points (a_1..a_N, c_1..c_N) = ((Lam, eps_i), (Lam, delta_j)) on the sets of Proposition N8 for
    beta = eps_a - delta_b (a = p, b = q - N, 0-based).  Returns a list of (description, a, c)."""
    a, b = p, q - N
    pts = []

    def rnd():
        return F(rng.randint(-10 ** 6, 10 ** 6), rng.randint(1, 10 ** 4))
    # case 1 and A = C: c_{pi(i)} = a_i
    for perm in itertools.permutations(range(N)):
        for t in range(per):
            av = [rnd() for _ in range(N)]
            cv = [None] * N
            for i in range(N):
                cv[perm[i]] = av[i]
            tag = "case 1 (A = C, pi(a) = b)" if perm[a] == b else "A = C, a_a != c_b"
            pts.append(("%s, pi = %s" % (tag, "".join(str(x + 1) for x in perm)), av, cv))
    if k == 1:
        # case 2: a_i0 = c_b - 1, c_j0 = a_a - 1, the other N - 1 a's and c's matched by a bijection
        for i0 in range(N):
            for j0 in range(N):
                others_a = [i for i in range(N) if i != i0]
                others_c = [j for j in range(N) if j != j0]
                for perm in itertools.permutations(others_c):
                    for t in range(per):
                        # free parameters: the values of the matched pairs; solve the two conditions
                        val = {i: rnd() for i in others_a}
                        cv = [None] * N
                        for i, j in zip(others_a, perm):
                            cv[j] = val[i]
                        av = [None] * N
                        for i in others_a:
                            av[i] = val[i]
                        # unknowns av[i0], cv[j0]; equations av[i0] = cv[b] - 1, cv[j0] = av[a] - 1
                        ok = True
                        for _ in range(3):
                            if av[i0] is None and cv[b] is not None:
                                av[i0] = cv[b] - 1
                            if cv[j0] is None and av[a] is not None:
                                cv[j0] = av[a] - 1
                        if av[i0] is None or cv[j0] is None:
                            # i0 = a and j0 = b: av[a] = cv[b] - 1 and cv[b] = av[a] - 1: impossible
                            ok = False
                        if not ok or av[i0] != cv[b] - 1 or cv[j0] != av[a] - 1 or av[a] == cv[b]:
                            continue
                        pts.append(("case 2, c_b - 1 = a_%d, a_a - 1 = c_%d, match %s"
                                    % (i0 + 1, j0 + 1, "".join(str(j + 1) for j in perm)), av, cv))
    else:
        for m in [x for x in range(-(N - 1), N) if x != 0]:
            am = abs(m)
            # positions of the chain elements in A (a_a is one of them when m > 0) and in C
            for ia in itertools.permutations(range(N), am):
                if m > 0 and ia[0] != a:
                    continue
                if m < 0 and a in ia:
                    continue
                for jc in itertools.permutations(range(N), am):
                    if b in jc:
                        continue
                    rest_a = [i for i in range(N) if i not in ia]
                    rest_c = [j for j in range(N) if j not in jc]
                    for perm in itertools.permutations(rest_c):
                        if m < 0 and False:
                            pass
                        for t in range(per):
                            av = [None] * N
                            cv = [None] * N
                            x0 = rnd()          # a_a
                            if m > 0:
                                for s, i in enumerate(ia):
                                    av[i] = x0 + s * k
                                for s, j in enumerate(jc):
                                    cv[j] = x0 - 1 + s * k
                            else:
                                av[a] = x0
                                for s, i in enumerate(ia):
                                    av[i] = x0 - 1 - (s + 1) * k
                                for s, j in enumerate(jc):
                                    cv[j] = x0 - (s + 1) * k
                            # common part; c_b = a_a + m k must be in it
                            for i, j in zip(rest_a, perm):
                                if j == b:
                                    v = x0 + m * k
                                else:
                                    v = rnd()
                                if av[i] is None:
                                    av[i] = v
                                cv[j] = v
                            if any(x is None for x in av + cv):
                                continue
                            # the common pairs must really match (a_i = c_perm(i))
                            if any(av[i] != cv[j] for i, j in zip(rest_a, perm)):
                                continue
                            if cv[b] - av[a] != m * k:
                                continue
                            pts.append(("case 3, m = %d, A-chain at %s, C-chain at %s, match %s"
                                        % (m, "".join(str(i + 1) for i in ia), "".join(str(j + 1) for j in jc),
                                           "".join(str(j + 1) for j in perm)), av, cv))
    return pts


def lam_from(N, g, av, cv):
    """lam = Lam - rho with (Lam, e_p) = a_{p+1} (p < N), (Lam, e_{N+j}) = c_{j+1}; the form on h* is
    (e_p, e_p) = +1 for p < N, -1 for p >= N, so the coordinate of Lam on e_{N+j} is -c_{j+1}."""
    Lam = [F(x) for x in av] + [-F(x) for x in cv]
    rho = gl_rho(N, g)
    return [x - y for x, y in zip(Lam, rho)]


def gl_rho(N, g):
    """rho = 1/2 (sum of even positive roots) - 1/2 (sum of odd positive roots), coordinates in e_p"""
    r = [F(0)] * (2 * N)
    for i in g.pos:
        w = g.wt[i]
        s = F(1, 2) if g.par[i] == 0 else F(-1, 2)
        for j in range(2 * N):
            r[j] += s * w[j]
    return r


def run_points(N, only, per, jfile):
    g = setup(N)
    rho = gl_rho(N, g)
    log("rho = %s" % [str(x) for x in rho])
    jout = open(jfile, "w") if jfile else None
    for p, q, k in jobs(N, only):
        rng = random.Random(1000 * p + 100 * q + k)
        gm = gamma_of(N, p, q, k)
        pts = [("lam = 0", None, None)] + n8_points(N, p, q, k, rng, per)
        t0 = time.time()
        res = []
        for desc, av, cv in pts:
            lam = [F(0)] * (2 * N) if av is None else lam_from(N, g, av, cv)
            V = Verma(g, lam)
            words, rows = V.singular_system(gm)
            n = len(words)
            rk = max(rank_mod(rows, n, pr) for pr in PRIMES)
            exact = None
            if rk < n:
                from superpbw import rank_and_kernel
                exact, _ = rank_and_kernel(rows, n)
            dim = n - (exact if exact is not None else rk)
            res.append((desc, dim, exact is not None))
            if dim:
                log("   beta = e%d - e%d, k = %d: %s: dim Sing = %d (lam = %s)" % (p, q, k, desc, dim,
                                                                                 [str(x) for x in lam]))
            if jout:
                jout.write(json.dumps({"p": p, "q": q, "k": k, "desc": desc, "lam": [str(x) for x in lam],
                                       "ncols": n, "dim": dim, "exact": exact is not None}) + "\n")
                jout.flush()
        nz = [r for r in res if r[1]]
        log("beta = e%d - e%d (eps_%d - delta_%d), k = %d: weight space %d; %d points (lam = 0 and the N8 sets); "
            "Sing != 0 at %d of them; %.1fs" % (p, q, p + 1, q - N + 1, k, n, len(res), len(nz), time.time() - t0))
    if jout:
        jout.close()


# ---------------------------------------------------------------- count

def run_count(N):
    g = setup(N)
    for p, q, k in jobs(N, None):
        gm = gamma_of(N, p, q, k)
        words = g.words_of_weight(tuple(-x for x in gm))
        neq = 0
        for e in g.simple_roots():
            w = tuple(-(x - y) for x, y in zip(gm, g.wt[e]))
            neq += len(g.words_of_weight(w))
        log("beta = e%d - e%d, k = %d: weight space %d, equations %d" % (p, q, k, len(words), neq))


def main():
    args = sys.argv[1:]
    opts, pos, i = {}, [], 0
    while i < len(args):
        if args[i].startswith("--"):
            opts[args[i][2:]] = args[i + 1]
            i += 2
        else:
            pos.append(args[i])
            i += 1
    mode, N = pos[0], int(pos[1])
    only = parse_only(opts)
    if mode == "selftest4":
        # gl(4|4): the fast enumeration against the generic one where the generic one is fast enough
        g = setup(4)
        for p, q, k in [(p, q, 0) for p in range(4) for q in range(4, 8)] + [(3, 4, 1), (3, 4, 2), (3, 4, 3), (2, 4, 3)]:
            t = tuple(-x for x in gamma_of(4, p, q, k))
            t0 = time.time()
            a, b = sorted(g.words_of_weight(t)), sorted(g._orig_words(t))
            log("gl(4|4) beta = e%d - e%d, k = %d: fast %d words, generic %d words, %s (%.1fs)"
                % (p, q, k, len(a), len(b), "agree" if a == b else "DIFFER", time.time() - t0))
    elif mode == "selftest":
        for n in range(2, N + 1):
            g = setup(n)
            for p, q, k in jobs(n, None):
                for kk in (0, k):
                    t = tuple(-x for x in gamma_of(n, p, q, kk))
                    a, b = sorted(g.words_of_weight(t)), sorted(g._orig_words(t))
                    assert a == b, (n, p, q, kk, len(a), len(b))
            log("gl(%d|%d): fast enumeration agrees with the generic one" % (n, n))
    elif mode == "count":
        run_count(N)
    elif mode == "sym":
        run_sym(N, only, float(opts.get("budget", 7200)))
    elif mode == "points":
        run_points(N, only, int(opts.get("per", 1)), opts.get("json"))
    log("DONE")


if __name__ == "__main__":
    main()
