## Statement

**Proposition 9** (LLW 2019). Let \(\mathfrak g=\mathfrak{osp}(2m|2n)\) or \(\mathfrak{osp}(2m+1|2n)\), and \(\beta=\delta_s-\epsilon_t\). Set the convention \(\epsilon_{\bar i}:=\delta_i\) and let

\[
e_J=e_{\epsilon_t-\epsilon_{j_p}}e_{\epsilon_{j_p}-\epsilon_{j_{p-1}}}\cdots e_{\epsilon_{j_1}-\epsilon_{\bar s}},\qquad S_{-\beta}=\sum_{J\in\mathcal A}d_Je_J,
\]

with \(d_J\) as in (6). If \(\lambda\) is \(\beta\)-atypical, then \(S_{-\beta}v_\lambda^+\) is a singular vector of weight \(\lambda-\beta\) in \(M(\lambda)\), unique up to a scalar.

## Intuition

The root \(\delta_s-\epsilon_t\) and the simple roots below it are roots of the copy of \(\mathfrak{gl}(N|M)\) spanned by the \(T_{a,b}\). So \(E_{a,b}\mapsto T_{a,b}\) carries the formula of Theorem 1 over, and the half of Theorem 1 that says "annihilated by \(\mathfrak n^+\)" (which holds in any module) applies directly. The span of the other positive root vectors (\(P_{a,b}\), \(R^+_a\)) is closed under brackets with this \(\mathfrak{gl}\); they annihilate \(v\), so they also annihilate \(S_{-\beta}v\). This carries out the paper's "same as the proof of Theorem 1" directly.

For non-vanishing and uniqueness, the Lean proof does not redo PBW for \(\mathfrak{osp}\); it reduces to \(\mathfrak{gl}(N|M)\). **Non-vanishing**: view \(\mathfrak{osp}\) as a subalgebra of \(\mathfrak{gl}(V)\); with the basis of \(V\) suitably ordered, the positive root vectors are upper triangular, so the model of the Verma module used for Theorem 1 (extended to any parity sequence) is also a module over \(\mathfrak{osp}\). Setting the variables outside the \(\mathfrak{gl}(N|M)\) block to zero turns \(S_{-\beta}v\) into \(S\,\mathrm{vac}\ne0\) in the model of \(\mathfrak{gl}(N|M)\). **Uniqueness**: \(C=\sum_aT_{a,a}\) acts by a scalar on \(U(\mathfrak{gl}(N|M))v\), and the negative root vectors outside \(\mathfrak{gl}\) (\(Q_{a,b}\), \(R^-_a\)) all lower its eigenvalue; the coordinates of \(\beta\) add up to 0, so a vector of weight \(\lambda-\beta\) lies in \(U(\mathfrak{gl}(N|M))v\) (characteristic zero), and the uniqueness argument of Theorem 1 applies unchanged.

## Evidence and scope

The paper's proof is the single phrase "same as the proof of Theorem 1"; the whole proposition is now proved in Lean and certified by comparator (next section). The computational checks made before the Lean work: for all \(\delta_s-\epsilon_t\) in \(\mathfrak{osp}(2|2)\) to \(\mathfrak{osp}(7|2)\) and \(\mathfrak{osp}(2|4)\) to \(\mathfrak{osp}(6|4)\), at random atypical weights, the formula gives a singular vector and it is unique ([computation](#/computations?at=proposition-9)). For all isotropic roots of these algebras, [[osp-elimination]] also gives uniqueness at every weight on the hyperplane. The script `lean/scripts/check_osp.py` in the repository checks all four statements with the Lean definitions, non-vanishing and uniqueness included, in 30 cases with \(N+M\le4\) ([computation](#/computations?at=osp-definitions)).

## State in Lean

- `prop_9_primitive` {{lean:prop_9_primitive}}, `prop_9_weight` {{lean:prop_9_weight}}: for \(\beta\)-atypical \(\lambda\), \(S_{-\beta}v_\lambda^+\) is annihilated by \(\mathfrak n^+\) and has weight \(\lambda-\beta\).
- `hwvO_ne_zero` {{lean:hwvO_ne_zero}}, `prop_9_singular` {{lean:prop_9_singular}}: \(v_\lambda^+\ne0\); \(S_{-\beta}v_\lambda^+\) is a singular vector (non-zero, annihilated by \(\mathfrak n^+\), of weight \(\lambda-\beta\)). For the proof see [existence](#/lean/item/prop-9-singular); it reuses the [model](#/lean/item/model) of \(\mathfrak{gl}\).
- `prop_9_unique` {{lean:prop_9_unique}}, `prop_9_hom` {{lean:prop_9_hom}}: every vector of weight \(\lambda-\beta\) annihilated by \(\mathfrak n^+\) is a multiple of \(S_{-\beta}v_\lambda^+\); \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\), that is, [[conjecture-8]] holds for \(\mathfrak{osp}\) and the roots \(\delta_s-\epsilon_t\). For the proof see [uniqueness](#/lean/item/prop-9-unique).

The statements are over \(\mathbb C\). Among the internal theorems, non-vanishing holds over any field; uniqueness and Hom use characteristic zero.

## Role in the paper

It shows that Conjecture 8 holds for half of the isotropic odd positive roots of \(\mathfrak{osp}\) (\(\delta_s-\epsilon_t\)), with the same formula as for \(\mathfrak{gl}\). For the other half (\(\delta_s+\epsilon_t\)) the paper gives only one example, [[example-10]]; one-dimensionality for these roots was later proved in Lean and certified ([[conjecture-8]]), and there is now an explicit formula for the singular vector as well: the [[chain-formula]], which is not in the paper, is one expression for both kinds of roots, and it is certified. For \(\delta_s-\epsilon_t\) it is not the same expression as the formula here term by term, but the chain-sum vector never vanishes and spans the singular vectors (certified in Lean), so the two give the same line.

## Sources

- LLW 2019 Proposition 9.
