"""Super PBW normal ordering in Verma modules of matrix Lie superalgebras.

Everything is computed from matrices: a Lie superalgebra is given as a set of homogeneous matrices
inside gl(V), V a super vector space; the brackets are matrix supercommutators, decomposed in the
given basis.  Nothing about roots, structure constants or singular vectors is entered by hand.

Conventions
-----------
* V has basis indexed 0..D-1 with parities `parV[i]` in {0,1}.
* A matrix is a dict {(i, j): Fraction}; the parity of a homogeneous matrix is parV[i]+parV[j].
* Supercommutator: [A, B] = AB - (-1)^{|A||B|} BA.
* A basis element is a Cartan element (diagonal, weight 0) or a root vector with a weight, a tuple
  of integers: the eigenvalues of ad(H_1), ..., ad(H_r) on it.
* Verma module M(lam): vectors are dicts {word: coefficient}, a word being a non-decreasing tuple of
  positions in the ordered list `neg` of negative root vectors (odd ones occur at most once).
  `lam[i]` is the value of the highest weight on the i-th Cartan element.
"""
from fractions import Fraction
from itertools import product as iproduct

F = Fraction


def mat_mul(A, B):
    out = {}
    byrow = {}
    for (j, k), b in B.items():
        byrow.setdefault(j, []).append((k, b))
    for (i, j), a in A.items():
        for k, b in byrow.get(j, ()):
            out[(i, k)] = out.get((i, k), 0) + a * b
    return {k: v for k, v in out.items() if v != 0}


def mat_add(A, B, c=1):
    out = dict(A)
    for k, v in B.items():
        out[k] = out.get(k, 0) + c * v
    return {k: v for k, v in out.items() if v != 0}


def solve_in_span(target, cands):
    """Coefficients x with target = sum x_i cands[i] (exact); raises if impossible."""
    keys = sorted(set(target) | {k for c in cands for k in c})
    n = len(cands)
    rows = [[F(c.get(k, 0)) for c in cands] + [F(target.get(k, 0))] for k in keys]
    piv = []
    r = 0
    for col in range(n):
        p = next((i for i in range(r, len(rows)) if rows[i][col] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = 1 / rows[r][col]
        rows[r] = [x * inv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][col] != 0:
                f = rows[i][col]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        piv.append(col)
        r += 1
    for i in range(r, len(rows)):
        if rows[i][n] != 0:
            raise ValueError("target is not in the span")
    if len(piv) != n:
        raise ValueError("candidates are linearly dependent")
    return [rows[i][n] for i in range(n)]


class LieSuperalgebra:
    """A Lie superalgebra with a triangular decomposition, given by matrices.

    cartan : list of (name, matrix)
    roots  : list of (name, matrix, parity, weight)
    is_positive : weight -> bool
    neg_key : sort key on (name, weight) fixing the PBW order of the negative root vectors
    """

    def __init__(self, name, parV, cartan, roots, is_positive, neg_key=None):
        self.name = name
        self.parV = parV
        self.rank = len(cartan)
        self.names = [c[0] for c in cartan] + [r[0] for r in roots]
        self.mats = [c[1] for c in cartan] + [r[1] for r in roots]
        self.par = [0] * self.rank + [r[2] for r in roots]
        zero = (0,) * self.rank
        self.wt = [zero] * self.rank + [tuple(r[3]) for r in roots]
        self.dim = len(self.names)
        self.cartan = list(range(self.rank))
        self.is_positive = is_positive
        self.pos = [a for a in range(self.rank, self.dim) if is_positive(self.wt[a])]
        negs = [a for a in range(self.rank, self.dim) if not is_positive(self.wt[a])]
        if neg_key is None:
            neg_key = lambda nm, w: (sum(abs(x) for x in w), w)
        negs.sort(key=lambda a: neg_key(self.names[a], self.wt[a]))
        self.neg = negs
        self.negpos = {a: i for i, a in enumerate(negs)}   # basis index -> position in PBW order
        self.kind = {}
        for a in self.cartan:
            self.kind[a] = "h"
        for a in self.pos:
            self.kind[a] = "+"
        for a in self.neg:
            self.kind[a] = "-"
        self.byweight = {}
        for a in range(self.dim):
            self.byweight.setdefault(self.wt[a], []).append(a)
        self._br = {}
        self._ml = {}
        self.index = {nm: a for a, nm in enumerate(self.names)}

    # ---- structure constants -------------------------------------------------------------
    def bracket(self, a, b):
        """[x_a, x_b] as a dict {c: Fraction}."""
        key = (a, b)
        if key in self._br:
            return self._br[key]
        A, B = self.mats[a], self.mats[b]
        sign = -1 if (self.par[a] and self.par[b]) else 1
        C = mat_add(mat_mul(A, B), mat_mul(B, A), -sign)
        res = {}
        if C:
            w = tuple(x + y for x, y in zip(self.wt[a], self.wt[b]))
            cands = self.byweight.get(w, [])
            cands = [c for c in cands if self.par[c] == (self.par[a] + self.par[b]) % 2]
            xs = solve_in_span(C, [self.mats[c] for c in cands])
            res = {c: x for c, x in zip(cands, xs) if x != 0}
        self._br[key] = res
        return res

    def check_jacobi(self):
        """Super Jacobi identity on all triples of basis elements (a consistency check)."""
        def br_vec(a, v):
            out = {}
            for b, cb in v.items():
                for c, cc in self.bracket(a, b).items():
                    out[c] = out.get(c, 0) + cb * cc
            return {k: x for k, x in out.items() if x != 0}
        for a in range(self.dim):
            for b in range(self.dim):
                ab = self.bracket(a, b)
                for c in range(self.dim):
                    # [a,[b,c]] = [[a,b],c] + (-1)^{|a||b|} [b,[a,c]]
                    lhs = br_vec(a, self.bracket(b, c))
                    t1 = {}
                    for d, cd in ab.items():
                        for e, ce in self.bracket(d, c).items():
                            t1[e] = t1.get(e, 0) + cd * ce
                    s = -1 if (self.par[a] and self.par[b]) else 1
                    t2 = br_vec(b, self.bracket(a, c))
                    tot = dict(lhs)
                    for e, x in t1.items():
                        tot[e] = tot.get(e, 0) - x
                    for e, x in t2.items():
                        tot[e] = tot.get(e, 0) - s * x
                    if any(x != 0 for x in tot.values()):
                        return False
        return True

    # ---- roots ----------------------------------------------------------------------------
    def positive_roots(self):
        return [self.wt[a] for a in self.pos]

    def simple_roots(self):
        """Indices (into the basis) of the root vectors of the simple roots."""
        P = set(self.positive_roots())
        out = []
        for a in self.pos:
            w = self.wt[a]
            if not any(tuple(x - y for x, y in zip(w, u)) in P for u in P):
                out.append(a)
        return out

    # ---- U(n^-): left multiplication with normal ordering ----------------------------------
    def mul_left(self, i, word):
        """x_{neg[i]} * (ordered word) in U(n^-) as {word: Fraction}; i a position in self.neg."""
        key = (i, word)
        r = self._ml.get(key)
        if r is not None:
            return r
        if not word or i < word[0]:
            r = {(i,) + word: F(1)}
        else:
            j, rest = word[0], word[1:]
            a, b = self.neg[i], self.neg[j]
            if i == j:
                if self.par[a] == 0:
                    r = {(i,) + word: F(1)}
                else:
                    # x x = (1/2) [x, x] for odd x
                    r = {}
                    for c, cc in self.bracket(a, a).items():
                        for w, cw in self.mul_left(self.negpos[c], rest).items():
                            r[w] = r.get(w, 0) + cc * cw / 2
            else:
                # x_a x_b = (-1)^{|a||b|} x_b x_a + [x_a, x_b]
                sign = -1 if (self.par[a] and self.par[b]) else 1
                r = {}
                for w, cw in self.mul_left(i, rest).items():
                    for w2, c2 in self.mul_left(j, w).items():
                        r[w2] = r.get(w2, 0) + sign * cw * c2
                for c, cc in self.bracket(a, b).items():
                    for w, cw in self.mul_left(self.negpos[c], rest).items():
                        r[w] = r.get(w, 0) + cc * cw
            r = {w: x for w, x in r.items() if x != 0}
        self._ml[key] = r
        return r

    def word_weight(self, word):
        w = [0] * self.rank
        for i in word:
            for k, x in enumerate(self.wt[self.neg[i]]):
                w[k] += x
        return tuple(w)

    def words_of_weight(self, target):
        """All PBW words of U(n^-) of weight `target` (a tuple; a sum of negative roots)."""
        negw = [self.wt[a] for a in self.neg]
        odd = [self.par[a] for a in self.neg]
        height = lambda w: sum(self._ht(x) for x in [w])
        out = []
        n = len(self.neg)

        def rec(i, remaining, acc):
            if all(x == 0 for x in remaining):
                out.append(tuple(acc))
                return
            if i == n:
                return
            if self._ht(remaining) < 0:
                return
            # exponent 0
            rec(i + 1, remaining, acc)
            # exponent k >= 1
            k = 1
            cur = remaining
            while True:
                cur = tuple(x - y for x, y in zip(cur, negw[i]))
                if self._ht(cur) < 0 or not self._feasible(cur):
                    break
                rec(i + 1, cur, acc + [i] * k)
                if odd[i]:
                    break
                k += 1
        rec(0, tuple(target), [])
        return out

    # height functional: positive roots have positive height (set by subclasses / builders)
    ht_vec = None

    def _ht(self, w):
        # w is a weight that should be minus a sum of positive roots: return the height of -w
        return -sum(x * y for x, y in zip(w, self.ht_vec))

    def _feasible(self, w):
        return True


class Verma:
    """The Verma module M(lam) of `g`; coefficients live in any commutative ring containing Q.

    `conv` converts a Fraction into the coefficient ring.
    """

    def __init__(self, g, lam, conv=lambda x: x):
        self.g = g
        self.lam = list(lam)
        self.conv = conv
        self._act = {}

    def hwv(self):
        return {(): self.conv(F(1))}

    def add(self, u, v, c=1):
        out = dict(u)
        for w, x in v.items():
            out[w] = out.get(w, 0) + c * x
        return {w: x for w, x in out.items() if x != 0}

    def scale(self, u, c):
        return {w: c * x for w, x in u.items() if c * x != 0}

    def act_word(self, a, word):
        """x_a . (word v_lam) as a vector; a is a basis index of g."""
        key = (a, word)
        r = self._act.get(key)
        if r is not None:
            return r
        g = self.g
        kind = g.kind[a]
        if kind == "-":
            r = {w: self.conv(x) for w, x in g.mul_left(g.negpos[a], word).items()}
        elif kind == "h":
            s = self.lam[a]
            ww = g.word_weight(word)
            s = s + self.conv(F(ww[a]))
            r = {word: s} if s != 0 else {}
        else:
            if not word:
                r = {}
            else:
                j, rest = word[0], word[1:]
                b = g.neg[j]
                sign = -1 if (g.par[a] and g.par[b]) else 1
                r = {}
                inner = self.act_word(a, rest)
                for w, cw in inner.items():
                    for w2, c2 in g.mul_left(j, w).items():
                        r[w2] = r.get(w2, 0) + cw * self.conv(sign * c2)
                for c, cc in g.bracket(a, b).items():
                    for w, cw in self.act_word(c, rest).items():
                        r[w] = r.get(w, 0) + cw * self.conv(cc)
                r = {w: x for w, x in r.items() if x != 0}
        self._act[key] = r
        return r

    def act(self, a, vec):
        out = {}
        for word, cw in vec.items():
            for w, x in self.act_word(a, word).items():
                out[w] = out.get(w, 0) + cw * x
        return {w: x for w, x in out.items() if x != 0}

    def apply_product(self, factors, vec=None):
        """x_{a_1} x_{a_2} ... x_{a_k} . vec (the rightmost factor acts first)."""
        v = self.hwv() if vec is None else vec
        for a in reversed(factors):
            v = self.act(a, v)
        return v

    def singular_system(self, beta):
        """Rows of the linear system `e_alpha . v = 0` (alpha simple) on the weight space lam - beta.

        Returns (words, rows): `words` is the PBW basis of the weight space, each row is a dict
        {column: coefficient}.
        """
        g = self.g
        words = g.words_of_weight(tuple(-x for x in beta))
        col = {w: i for i, w in enumerate(words)}
        rows = []
        for e in g.simple_roots():
            eqs = {}
            for w in words:
                for u, x in self.act_word(e, w).items():
                    eqs.setdefault(u, {})[col[w]] = x
            for u in sorted(eqs):
                rows.append(eqs[u])
        return words, rows


def rank_and_kernel(rows, ncols, field=F):
    """Exact Gaussian elimination of a sparse system over a field; returns (rank, kernel basis).

    `field` converts an entry into the field (Fractions by default; a sympy fraction field works)."""
    M = [[field(r.get(c, 0)) for c in range(ncols)] for r in rows]
    F = field
    piv = []
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(ncols) if c not in piv]
    kernel = []
    for fcol in free:
        v = [F(0)] * ncols
        v[fcol] = F(1)
        for i, pc in enumerate(piv):
            v[pc] = -M[i][fcol]
        kernel.append(v)
    return r, kernel


# ---------------------------------------------------------------------------------------------
# gl(m|n)
# ---------------------------------------------------------------------------------------------
def gl(m, n, odd_first=False):
    """gl(m|n) with the standard Borel.  Positions 0..m+n-1; positions < m are even.

    With `odd_first` the PBW order puts the odd negative root vectors (those of g_{-1}) first, so
    that U(n^-) = U(n^-_1) U(n^-_0) is visible on words.

    Dictionary with the paper (I = {m-bar < ... < 1-bar < 1 < ... < n}):
      position p < m   <->  the barred index (m - p)-bar,   position m + j - 1  <->  the index j.
    The root vector E_{p,q} has weight eps_p - eps_q; it is positive iff p < q.
    PBW order of the negative root vectors: decreasing row, then decreasing column.
    """
    N = m + n
    parV = [0] * m + [1] * n
    cartan = [("H%d" % p, {(p, p): F(1)}) for p in range(N)]
    roots = []
    for p in range(N):
        for q in range(N):
            if p != q:
                w = [0] * N
                w[p] += 1
                w[q] -= 1
                roots.append(("E%d_%d" % (p, q), {(p, q): F(1)}, (parV[p] + parV[q]) % 2, tuple(w)))

    def is_positive(w):
        return next(x for x in w if x != 0) > 0

    def neg_key(nm, w):
        p = w.index(1)
        q = w.index(-1)
        if odd_first:
            return (0 if parV[p] != parV[q] else 1, -p, -q)
        return (-p, -q)

    g = LieSuperalgebra("gl(%d|%d)" % (m, n), parV, cartan, roots, is_positive, neg_key)
    g.ht_vec = tuple(N - i for i in range(N))
    g.m, g.n, g.N = m, n, N
    g.E = lambda p, q: g.index["E%d_%d" % (p, q)] if p != q else p
    return g


# ---------------------------------------------------------------------------------------------
# osp(M|2n)
# ---------------------------------------------------------------------------------------------
def osp(M, n, order=None):
    """osp(M|2n) as the Lie superalgebra preserving an even supersymmetric form on C^{M|2n}.

    V_0 (even, dimension M = 2m or 2m+1) has basis e_1..e_m, e_{-1}..e_{-m} (and e_0 if M is odd)
    with B(e_k, e_{-k}) = 1 (symmetric), B(e_0, e_0) = 1.  V_1 (odd, dimension 2n) has basis
    d_1..d_n, d_{-1}..d_{-n} with B(d_i, d_{-i}) = 1 = -B(d_{-i}, d_i).
    The algebra is spanned by T_{u,v} : w -> u B(v,w) - (-1)^{|u||v|} v B(u,w).
    Weights are written in the coordinates (delta_n, ..., delta_1, eps_1, ..., eps_m); the positive
    system is the lexicographic one for this order (the distinguished Borel of the paper), unless
    `order` gives another ordering of the coordinates with signs.
    """
    m = M // 2
    odd_dim = M % 2
    labels = []           # (label, parity, weight)
    r = n + m

    def wvec(kind, k, sgn):
        w = [0] * r
        if kind == "d":
            w[n - k] = sgn          # delta_k sits at coordinate n-k  (delta_n first)
        elif kind == "e":
            w[n + k - 1] = sgn
        return tuple(w)

    for k in range(1, m + 1):
        labels.append((("e", k), 0, wvec("e", k, 1)))
    for k in range(1, m + 1):
        labels.append((("e", -k), 0, wvec("e", k, -1)))
    if odd_dim:
        labels.append((("e", 0), 0, (0,) * r))
    for i in range(1, n + 1):
        labels.append((("d", i), 1, wvec("d", i, 1)))
    for i in range(1, n + 1):
        labels.append((("d", -i), 1, wvec("d", i, -1)))
    D = len(labels)
    idx = {lab: i for i, (lab, _, _) in enumerate(labels)}
    parV = [p for _, p, _ in labels]

    def B(u, v):
        (ku, iu), (kv, iv) = labels[u][0], labels[v][0]
        if ku != kv:
            return 0
        if ku == "e":
            if iu == 0 and iv == 0:
                return 1
            return 1 if (iu == -iv and iu != 0) else 0
        if iu == -iv:
            return 1 if iu > 0 else -1
        return 0

    def T(u, v):
        s = -1 if (parV[u] and parV[v]) else 1
        mat = {}
        for w in range(D):
            b = B(v, w)
            if b:
                mat[(u, w)] = mat.get((u, w), 0) + F(b)
            b = B(u, w)
            if b:
                mat[(v, w)] = mat.get((v, w), 0) - s * F(b)
        return {k: x for k, x in mat.items() if x != 0}

    # Cartan: H for each coordinate: diagonal matrix with eigenvalue = coordinate of the weight
    cartan = []
    for c in range(r):
        mat = {}
        for i, (_, _, w) in enumerate(labels):
            if w[c]:
                mat[(i, i)] = F(w[c])
        nm = ("Hd%d" % (n - c)) if c < n else ("He%d" % (c - n + 1))
        cartan.append((nm, mat))
    roots = []
    seen = set()
    for u in range(D):
        for v in range(u, D):
            mat = T(u, v)
            if not mat:
                continue
            w = tuple(x + y for x, y in zip(labels[u][2], labels[v][2]))
            if all(x == 0 for x in w):
                continue
            assert w not in seen, "root space of dimension > 1"
            seen.add(w)
            roots.append(("T[%s%d,%s%d]" % (labels[u][0] + labels[v][0]), mat,
                          (parV[u] + parV[v]) % 2, w))
    if order is None:
        def is_positive(w):
            return next(x for x in w if x != 0) > 0
        ht = tuple(3 ** (r - i) for i in range(r))
    else:
        raise NotImplementedError
    g = LieSuperalgebra("osp(%d|%d)" % (M, 2 * n), parV, cartan, roots, is_positive)
    g.ht_vec = ht
    g.M, g.m, g.n = M, m, n
    g.coords = ["d%d" % (n - c) if c < n else "e%d" % (c - n + 1) for c in range(r)]
    return g


def form(g_type, n_delta, n_eps, u, v):
    """The bilinear form on weights in coordinates (delta..., eps...): (delta_i, delta_j) = d_ij,
    (eps_k, eps_l) = -d_kl (the normalization of the paper for gl; only the relative sign matters)."""
    s = 0
    for i, (x, y) in enumerate(zip(u, v)):
        s += x * y * (1 if i < n_delta else -1)
    return s


def from_matrices(name, parV, cartan, named, is_positive, ht_vec, neg_key=None):
    """A Lie superalgebra from explicitly given matrices (e.g. the root vectors printed in a paper).

    cartan : list of (name, diagonal matrix);  named : list of (name, matrix).
    Parities and weights are computed; raises ValueError if a matrix is not homogeneous or not a
    weight vector.  Closure under the bracket is NOT assumed: `closure_defects` lists the failures.
    """
    roots = []
    for nm, mat in named:
        pars = {(parV[i] + parV[j]) % 2 for (i, j) in mat}
        if len(pars) != 1:
            raise ValueError("%s is not homogeneous" % nm)
        w = []
        for _, H in cartan:
            ev = {H.get((i, i), 0) - H.get((j, j), 0) for (i, j) in mat}
            if len(ev) != 1:
                raise ValueError("%s is not a weight vector" % nm)
            w.append(int(ev.pop()))
        roots.append((nm, mat, pars.pop(), tuple(w)))
    g = LieSuperalgebra(name, parV, cartan, roots, is_positive, neg_key)
    g.ht_vec = ht_vec
    return g


def closure_defects(g):
    """Pairs of basis elements whose bracket is not in the span of the basis."""
    bad = []
    for a in range(g.dim):
        for b in range(a, g.dim):
            try:
                g.bracket(a, b)
            except ValueError:
                bad.append((g.names[a], g.names[b]))
    return bad
