"""Lie superalgebras given by structure constants over a field K, their Verma modules, singular vectors.

SageMath (passagemath 10.8).  Nothing here knows about a particular algebra: `algebras.py` builds the
bracket tables from the trusted Lean definitions, this file computes everything else from the table.

* `SCAlgebra(name, K, labels, par, cartan, br, simple)`: a basis (labels, parities), the indices of a
  basis of the Cartan subalgebra, the brackets of basis elements (`br[(i, j)] = {k: c}`), and the simple
  roots of a Borel subalgebra (as weights).  Weights are the eigenvalues of the Cartan basis; a root is
  positive iff its coordinates in the simple roots are >= 0.  `check_jacobi`, `invariant_form`.
* PBW order of the negative root vectors: even letters first, then by height, then by weight (so the
  letters of g_{-1} come last); words are non-decreasing tuples of positions; `mul_left` normal-orders.
* `Verma(g, lam)`: lam a list of elements of any commutative K-algebra (numbers or polynomials).
* `system(g, beta, rows)`: the equations "x . w = 0" (x in `rows`) on U(n^-)_{-beta}, affine in lam.
* `solve_family(...)`: the family with [w : m0] = 1, degree by degree from the top, inverting only
  constant symbol blocks; returns (w, residual), residual empty iff w solves the system identically.
"""
from sage.all__sagemath_singular import QQ, ZZ, PolynomialRing, matrix, vector


class SCAlgebra:
    def __init__(self, name, K, labels, par, cartan, br, simple, coord_names=None):
        self.name, self.K = name, K
        self.labels = list(labels)
        self.index = {l: i for i, l in enumerate(self.labels)}
        self.dim = len(self.labels)
        self.par = list(par)
        self.cartan = list(cartan)
        self.r = len(self.cartan)
        self.br = {k: {a: K(c) for a, c in v.items() if c != 0} for k, v in br.items()}
        self.coord_names = coord_names or ["l%d" % c for c in range(self.r)]
        # weights: eigenvalues of ad(cartan[c])
        self.wt = []
        for k in range(self.dim):
            w = []
            for h in self.cartan:
                b = self.bracket(h, k)
                if not b:
                    w.append(QQ(0))
                    continue
                assert set(b) == {k}, ("not a weight vector", self.labels[k])
                w.append(QQ(b[k]))
            self.wt.append(tuple(w))
        zero = tuple([QQ(0)] * self.r)
        assert all(self.wt[h] == zero for h in self.cartan)
        self.roots = [k for k in range(self.dim) if k not in self.cartan]
        assert all(self.wt[k] != zero for k in self.roots), "a non-Cartan basis element of weight 0"
        assert len({self.wt[k] for k in self.roots}) == len(self.roots), "a root space of dimension > 1"
        self.byweight = {self.wt[k]: k for k in self.roots}
        # simple roots, positivity, heights
        self.simple_wts = [tuple(QQ(x) for x in s) for s in simple]
        self.simple = [self.byweight[s] for s in self.simple_wts]
        self._S = matrix(QQ, [list(s) for s in self.simple_wts])
        assert self._S.rank() == len(self.simple), "simple roots are dependent"
        self.coeffs, self.pos, self.negs, self.height = {}, [], [], {}
        for k in self.roots:
            co = self.simple_coordinates(self.wt[k])
            assert all(c in ZZ for c in co) and (all(c >= 0 for c in co) or all(c <= 0 for c in co)), \
                ("not a signed integral combination of the simple roots", self.labels[k])
            if all(c >= 0 for c in co):
                self.pos.append(k)
            else:
                self.negs.append(k)
            self.coeffs[k] = tuple(int(c) for c in co)
            self.height[k] = abs(sum(int(c) for c in co))
        assert len(self.pos) == len(self.negs)
        key = lambda k: (self.par[k], self.height[k], tuple(-x for x in self.wt[k]))
        self.neg = sorted(self.negs, key=key)
        self.negpos = {k: i for i, k in enumerate(self.neg)}
        self.negpar = [self.par[k] for k in self.neg]
        self.kind = {k: "h" for k in self.cartan}
        self.kind.update({k: "+" for k in self.pos})
        self.kind.update({k: "-" for k in self.neg})
        self._ml = {}

    # -- structure --------------------------------------------------------------------------------
    def bracket(self, i, j):
        return self.br.get((i, j), {})

    def br_vec(self, u, v):
        out = {}
        for i, a in u.items():
            for j, b in v.items():
                for k, c in self.bracket(i, j).items():
                    out[k] = out.get(k, 0) + a * b * c
        return {k: c for k, c in out.items() if c != 0}

    def check_jacobi(self):
        """[x,[y,z]] = [[x,y],z] + (-1)^{|x||y|} [y,[x,z]] and super antisymmetry on all basis triples;
        returns the number of failures."""
        bad = 0
        for i in range(self.dim):
            for j in range(self.dim):
                s = -1 if (self.par[i] and self.par[j]) else 1
                a, b = self.bracket(i, j), self.bracket(j, i)
                if {k: -s * c for k, c in b.items()} != a:
                    bad += 1
        for i in range(self.dim):
            for j in range(self.dim):
                sij = -1 if (self.par[i] and self.par[j]) else 1
                bij = self.bracket(i, j)
                for k in range(self.dim):
                    lhs = self.br_vec({i: 1}, self.bracket(j, k))
                    r1 = self.br_vec(bij, {k: 1})
                    r2 = self.br_vec({j: 1}, self.bracket(i, k))
                    tot = dict(r1)
                    for m, c in r2.items():
                        tot[m] = tot.get(m, 0) + sij * c
                    tot = {m: c for m, c in tot.items() if c != 0}
                    if lhs != tot:
                        bad += 1
        return bad

    def simple_coordinates(self, w):
        co = self._S.solve_left(vector(QQ, list(w)))
        assert co * self._S == vector(QQ, list(w))
        return co

    def degree(self, w):
        """The coefficient of the first simple root (alpha_*) in w."""
        return self.simple_coordinates(w)[0]

    def invariant_form(self):
        """The even supersymmetric invariant bilinear forms: returns a basis of the solution space, each as
        {(i, j): value} on basis pairs of opposite weight."""
        pairs = [(i, j) for i in range(self.dim) for j in range(self.dim)
                 if self.par[i] == self.par[j] and all(a + b == 0 for a, b in zip(self.wt[i], self.wt[j]))]
        col = {p: n for n, p in enumerate(pairs)}
        rows = []
        for (i, j) in pairs:                                   # supersymmetry B(i,j) = (-1)^{|i|} B(j,i)
            row = {col[(i, j)]: 1}
            s = -1 if self.par[i] else 1
            row[col[(j, i)]] = row.get(col[(j, i)], 0) - s
            rows.append(row)
        for x in range(self.dim):                              # B([x,y],z) = B(x,[y,z])
            for y in range(self.dim):
                bxy = self.bracket(x, y)
                for z in range(self.dim):
                    if not all(a + b + c == 0 for a, b, c in zip(self.wt[x], self.wt[y], self.wt[z])):
                        continue
                    row = {}
                    for k, c in bxy.items():
                        if (k, z) in col:
                            row[col[(k, z)]] = row.get(col[(k, z)], 0) + c
                    for k, c in self.bracket(y, z).items():
                        if (x, k) in col:
                            row[col[(x, k)]] = row.get(col[(x, k)], 0) - c
                    row = {a: b for a, b in row.items() if b != 0}
                    if row:
                        rows.append(row)
        Mx = matrix(self.K, len(rows), len(pairs), sparse=True)
        for n, row in enumerate(rows):
            for a, b in row.items():
                Mx[n, a] = b
        ker = Mx.right_kernel().basis()
        return [{p: v[col[p]] for p in pairs if v[col[p]] != 0} for v in ker]

    def weight_form(self, B):
        """The form on weights induced by an invariant form B (dual of B restricted to the Cartan)."""
        G = matrix(self.K, self.r, self.r, lambda a, b: B.get((self.cartan[a], self.cartan[b]), 0))
        Gi = G.inverse()
        return lambda u, v: sum(Gi[a, b] * u[a] * v[b] for a in range(self.r) for b in range(self.r))

    def rho(self):
        out = [QQ(0)] * self.r
        for k in self.pos:
            s = -1 if self.par[k] else 1
            for c in range(self.r):
                out[c] += s * self.wt[k][c] / 2
        return out

    # -- U(n^-) -----------------------------------------------------------------------------------
    def words_of_weight(self, target):
        n = len(self.neg)
        negco = [self.coeffs[k] for k in self.neg]               # all <= 0
        co_t = self.simple_coordinates(target)
        assert all(c in ZZ and c <= 0 for c in co_t)
        memo = {}

        def rec(i, rem):
            key = (i, rem)
            if key in memo:
                return memo[key]
            if not any(rem):
                res = [()]
            elif i == n:
                res = []
            else:
                res = list(rec(i + 1, rem))
                cur, k = rem, 0
                while True:
                    cur = tuple(a - b for a, b in zip(cur, negco[i]))
                    k += 1
                    if any(a > 0 for a in cur):
                        break
                    res.extend((i,) * k + tail for tail in rec(i + 1, cur))
                    if self.negpar[i]:
                        break
            memo[key] = res
            return res
        out = rec(0, tuple(int(c) for c in co_t))
        out.sort(key=lambda w: (-len(w), w))
        return out

    def word_weight(self, word):
        w = [QQ(0)] * self.r
        for i in word:
            for c, x in enumerate(self.wt[self.neg[i]]):
                w[c] += x
        return tuple(w)

    def mul_left(self, i, word):
        key = (i, word)
        res = self._ml.get(key)
        if res is not None:
            return res
        if not word or i < word[0]:
            res = {(i,) + word: self.K(1)}
        else:
            j, rest = word[0], word[1:]
            if i == j:
                if not self.negpar[i]:
                    res = {(i,) + word: self.K(1)}
                else:
                    res = {}
                    a = self.neg[i]
                    for c, cc in self.bracket(a, a).items():           # f f = 1/2 [f, f]
                        for w, cw in self.mul_left(self.negpos[c], rest).items():
                            res[w] = res.get(w, 0) + cc * cw / 2
            else:
                s = -1 if (self.negpar[i] and self.negpar[j]) else 1
                res = {}
                for w, cw in self.mul_left(i, rest).items():
                    for w2, c2 in self.mul_left(j, w).items():
                        res[w2] = res.get(w2, 0) + s * cw * c2
                for c, cc in self.bracket(self.neg[i], self.neg[j]).items():
                    for w, cw in self.mul_left(self.negpos[c], rest).items():
                        res[w] = res.get(w, 0) + cc * cw
            res = {w: x for w, x in res.items() if x != 0}
        self._ml[key] = res
        return res


class Verma:
    """M(lam) = U(n^-) v; vectors {word: coefficient}; lam[c] = lam(cartan[c])."""

    def __init__(self, g, lam):
        self.g, self.lam = g, list(lam)
        self.R = self.lam[0].parent() if hasattr(self.lam[0], "parent") else g.K
        self._act = {}

    def act_word(self, x, word):
        key = (x, word)
        res = self._act.get(key)
        if res is not None:
            return res
        g = self.g
        kind = g.kind[x]
        if kind == "-":
            res = dict(g.mul_left(g.negpos[x], word))
        elif kind == "h":
            c = g.cartan.index(x)
            s = self.lam[c] + g.word_weight(word)[c]
            res = {word: s} if s != 0 else {}
        else:
            res = {}
            if word:
                j, rest = word[0], word[1:]
                s = -1 if (g.par[x] and g.negpar[j]) else 1
                for w, cw in self.act_word(x, rest).items():
                    for w2, c2 in g.mul_left(j, w).items():
                        res[w2] = res.get(w2, 0) + s * c2 * cw
                for c, cc in g.bracket(x, g.neg[j]).items():
                    if g.kind[c] == "h":
                        cidx = g.cartan.index(c)
                        val = self.lam[cidx] + g.word_weight(rest)[cidx]
                        if val != 0:
                            res[rest] = res.get(rest, 0) + cc * val
                    else:
                        for w, cw in self.act_word(c, rest).items():
                            res[w] = res.get(w, 0) + cc * cw
                res = {w: c for w, c in res.items() if c != 0}
        self._act[key] = res
        return res

    def act(self, x, vec):
        out = {}
        for word, c in vec.items():
            for w, d in self.act_word(x, word).items():
                out[w] = out.get(w, 0) + c * d
        return {w: c for w, c in out.items() if c != 0}

    def act_elt(self, elt, vec):
        """elt = {basis index: scalar}."""
        out = {}
        for x, a in elt.items():
            for w, d in self.act(x, vec).items():
                out[w] = out.get(w, 0) + a * d
        return {w: c for w, c in out.items() if c != 0}

    def hwv(self):
        return {(): self.R(1)}


class System:
    """The equations x . w = 0 (x in rows) on U(n^-)_{-beta}, with lam symbolic: D(lam) = D0 + sum lam_c D_c."""

    def __init__(self, g, beta, rows):
        self.g, self.beta = g, tuple(beta)
        self.L = PolynomialRing(g.K, ["L%d" % c for c in range(g.r)])
        V = Verma(g, list(self.L.gens()))
        self.words = g.words_of_weight(tuple(-x for x in beta))
        self.col = {w: i for i, w in enumerate(self.words)}
        rk, ent = {}, {}
        for e in rows:
            for w in self.words:
                for u, c in V.act_word(e, w).items():
                    rk.setdefault((e, u), len(rk))
                    ent[(rk[(e, u)], self.col[w])] = self.L(c)
        self.rowkeys = sorted(rk, key=lambda k: (-len(k[1]), k[0], k[1]))
        perm = {rk[k]: i for i, k in enumerate(self.rowkeys)}
        self.ent = {(perm[i], j): c for (i, j), c in ent.items()}
        self.nrows, self.ncols = len(self.rowkeys), len(self.words)
        self.rowdeg = [len(k[1]) for k in self.rowkeys]
        self.coldeg = [len(w) for w in self.words]
        for c in self.ent.values():
            assert c.degree() <= 1

    def specialise(self, S, lam):
        """The entries with lam (a list of elements of S) substituted."""
        out = {}
        for k, c in self.ent.items():
            v = S(c.constant_coefficient())
            for li, x in zip(lam, self.L.gens()):
                co = c.monomial_coefficient(x)
                if co:
                    v += co * li
            if v != 0:
                out[k] = v
        return out

    def matrix(self, S, lam):
        Mx = matrix(S, self.nrows, self.ncols, sparse=True)
        for (i, j), c in self.specialise(S, lam).items():
            Mx[i, j] = c
        return Mx

    def symbol_criterion(self):
        top = max(self.coldeg)
        ok = sum(1 for d in self.coldeg if d == top) == 1
        info = {}
        for d in sorted(set(self.coldeg)):
            cols = [j for j in range(self.ncols) if self.coldeg[j] == d]
            rows = [i for i in range(self.nrows) if self.rowdeg[i] == d]
            Sg = matrix(self.g.K, len(rows), len(cols), sparse=True)
            ri, ci = {i: n for n, i in enumerate(rows)}, {j: n for n, j in enumerate(cols)}
            for (i, j), c in self.ent.items():
                if i in ri and j in ci:
                    assert c.degree() <= 0, "a symbol entry depends on lam"
                    Sg[ri[i], ci[j]] = self.g.K(c)
                elif self.rowdeg[i] > self.coldeg[j]:
                    raise AssertionError("D raises the PBW degree")
            rk = int(Sg.rank()) if rows else 0
            info[d] = (len(cols), len(rows), rk)
            if (d < top and len(cols) - rk) or (d == top and len(cols) - rk != 1):
                ok = False
        return ok, info

    def solve_family(self, S, lam):
        """D(lam) w = 0 over S with w(top) = 1, top-down with constant symbol blocks; (w, residual)."""
        top = max(self.coldeg)
        tops = [j for j in range(self.ncols) if self.coldeg[j] == top]
        assert len(tops) == 1
        jtop = tops[0]
        Dl = self.specialise(S, lam)
        bycol = {}
        for (i, j), c in Dl.items():
            bycol.setdefault(j, []).append((i, c))
        rows_of, cols_of = {}, {}
        for i in range(self.nrows):
            rows_of.setdefault(self.rowdeg[i], []).append(i)
        for j in range(self.ncols):
            cols_of.setdefault(self.coldeg[j], []).append(j)
        w, acc = {jtop: S(1)}, {}

        def push(j):
            for i, c in bycol.get(j, ()):
                acc[i] = acc.get(i, S(0)) + c * w[j]
        push(jtop)
        residual = []
        for d in range(top - 1, -1, -1):
            rows, cols = rows_of.get(d, []), cols_of.get(d, [])
            if cols:
                ri, ci = {i: n for n, i in enumerate(rows)}, {j: n for n, j in enumerate(cols)}
                Sg = matrix(self.g.K, len(rows), len(cols))
                for j in cols:
                    for i, c in bycol.get(j, ()):
                        if i in ri:
                            Sg[ri[i], ci[j]] = self.g.K(c)
                piv = Sg.transpose().pivots()
                assert len(piv) == len(cols), "symbol block not injective"
                Ai = Sg.matrix_from_rows(piv).inverse()
                rhs = [-acc.get(rows[k], S(0)) for k in piv]
                for jj, j in enumerate(cols):
                    val = sum((Ai[jj, kk] * rhs[kk] for kk in range(len(cols)) if Ai[jj, kk]), S(0))
                    if val != 0:
                        w[j] = val
                        push(j)
            for i in rows:
                if acc.get(i, S(0)) != 0:
                    residual.append((self.rowkeys[i], acc[i]))
        return {self.words[j]: c for j, c in w.items()}, residual
