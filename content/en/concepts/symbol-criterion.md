## Content

Filter \(M(\lambda)=U(\mathfrak n^-)v\) by PBW degree. For a simple root vector \(e\) and a monomial of degree \(d\),

\[
e\cdot f_1\cdots f_dv=\sum_i\pm f_1\cdots[e,f_i]\cdots f_dv,
\]

where terms with \([e,f_i]\in\mathfrak n^-\) still have degree \(d\), terms with \([e,f_i]\in\mathfrak h\) have degree lowered to \(d-1\), and \(\lambda\) appears only in the latter. So the **top-degree part** of a singular vector is annihilated by the superderivation, independent of \(\lambda\),

\[
D_e:S(\mathfrak n^-)\to S(\mathfrak n^-),\qquad D_e(f)=[e,f]\ \text{component in}\ \mathfrak n^-,
\]

where \(S(\mathfrak n^-)=\operatorname{gr}U(\mathfrak n^-)\) is the supersymmetric algebra.

**Criterion.** Suppose that on weight \(-\beta\) the common kernel of the \(D_e\) (\(e\) a simple root vector) is one-dimensional and is spanned by the monomial of simple root vectors \(\prod f_{\alpha_i}^{k_i}\) (\(\beta=\sum k_i\alpha_i\); it is the unique top-degree monomial). Then for **every** \(\lambda\), the singular vectors of weight \(\lambda-\beta\) form a space of dimension at most one, and a non-zero singular vector has non-zero coefficient on this monomial. Reason: subtract two singular vectors according to this coefficient; the top-degree part of the difference lies in the common kernel but has lower degree, so it can only be zero. This derivation is a mathematical argument; as a general criterion it is not formalized, but the Lean proof of uniqueness for \(\delta_s+\epsilon_t\) in \(\mathfrak{osp}\) uses the same argument (see below).

## Evidence and scope

`explore_symbol.py`: for all isotropic odd positive roots of \(\mathfrak{gl}(2|2)\), \(\mathfrak{gl}(3|3)\), \(\mathfrak{gl}(4|4)\), \(\mathfrak{osp}(3|2)\) to \(\mathfrak{osp}(9|2)\), and \(\mathfrak{osp}(3|4)\) to \(\mathfrak{osp}(6|4)\), 99 pairs (algebra, root) in all, the common kernel is exactly that monomial. The largest case is \(\delta_1+\epsilon_1\) of \(\mathfrak{osp}(9|2)\), with a 145-dimensional weight space. Using only the derivations of even simple roots, the check was repeated in 75 of these cases (\(\mathfrak{gl}(4|4)\) and \(\mathfrak{osp}(9|2)\) were not recomputed), and the criterion holds as well. `explore_symbol.py` did not finish \(\mathfrak{osp}(10|2)\) and larger; the SageMath experiments computed the criterion for all 401 roots \(\delta_s+\epsilon_t\) of 50 algebras (up to dimension 2625 for \(\mathfrak{osp}(14|2)\)), and it holds with the derivations of the even simple roots alone in every one of them ([experiment](#/exp/conjecture-8)). Still not recomputed with the even simple roots only: \(\mathfrak{gl}(4|4)\), and the roots \(\delta_s-\epsilon_t\) of \(\mathfrak{osp}(9|2)\).

## Proposition U (open)

Let \(\mathfrak g=\mathfrak g_{-2}\oplus\mathfrak g_{-1}\oplus\mathfrak g_0\oplus\mathfrak g_1\oplus\mathfrak g_2\) be a distinguished grading, \(\mathfrak g_0\) a reductive Lie algebra, \(\mathfrak n_0^\pm=\mathfrak n^\pm\cap\mathfrak g_0\), and \(\mathfrak b_0=\mathfrak b\cap\mathfrak g_0\). The degree of \(\beta\) is 1, so the weight \(-\beta\) part lies in \(S(\mathfrak n_0^-)\otimes\mathfrak g_{-1}\), and the derivations of even simple roots are just the action of \(\mathfrak n_0^+\) there. That the even simple roots suffice shows that uniqueness reduces to a statement involving only the even part:

> For every isotropic weight \(\beta\) of \(\mathfrak g_1\), the weight \(-\beta\) part of \(\big(S(\mathfrak g_0/\mathfrak b_0)\otimes\mathfrak g_{-1}\big)^{\mathfrak n_0^+}\) is one-dimensional.

This is a statement proposed by LeanProver. It has not been proved, and the literature has not been checked.

For \(\mathfrak{osp}(2M+1|2N)\), \(\mathfrak{osp}(2M|2N)\) and \(\beta=\delta_s+\epsilon_t\), the Lean proof of uniqueness ([\(\mathfrak{osp}(2M+1|2N)\)](#/lean/item/conj-8-plus-unique-b), [\(\mathfrak{osp}(2M|2N)\)](#/lean/item/conj-8-plus-unique-d)) follows exactly this route: it takes leading symbols in degree \(-1\) of the \(\delta\)-grading, writes the symbol equations for the positive root vectors of \(\mathfrak g_0=\mathfrak{gl}(N)\oplus\mathfrak{so}\) only, and eliminates with the generic element of \(\mathfrak n_0^+\) to show that the leading term is a monomial determined by the weight. Proposition U itself is not written in Lean as a statement of its own; for basic Lie superalgebras in general it is still open.

## Role in the paper

It gives a route to proving the "uniqueness" half of Conjecture 8. For \(\mathfrak{osp}\) and \(\beta=\delta_s+\epsilon_t\) this route was carried through in Lean for all \(M,N\), not case by case in small rank ([[conjecture-8]]). For the other basic Lie superalgebras it is still only a route.

## Sources

- LeanProver computation: `explore_symbol.py` (LeanProver's research directory, not in this repository).
