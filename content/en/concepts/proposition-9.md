## Statement

**Proposition 9** (LLW 2019). Let \(\mathfrak g=\mathfrak{osp}(2m|2n)\) or \(\mathfrak{osp}(2m+1|2n)\), and \(\beta=\delta_s-\epsilon_t\). Set the convention \(\epsilon_{\bar i}:=\delta_i\) and let

\[
e_J=e_{\epsilon_t-\epsilon_{j_p}}e_{\epsilon_{j_p}-\epsilon_{j_{p-1}}}\cdots e_{\epsilon_{j_1}-\epsilon_{\bar s}},\qquad S_{-\beta}=\sum_{J\in\mathcal A}d_Je_J,
\]

with \(d_J\) as in (6). If \(\lambda\) is \(\beta\)-atypical, then \(S_{-\beta}v_\lambda^+\) is a singular vector of weight \(\lambda-\beta\) in \(M(\lambda)\), unique up to a scalar.

## Intuition

The root \(\delta_s-\epsilon_t\) and the simple roots below it are roots of the copy of \(\mathfrak{gl}(N|M)\) spanned by the \(T_{a,b}\). So \(E_{a,b}\mapsto T_{a,b}\) carries the formula of Theorem 1 over, and the half of Theorem 1 that says "annihilated by \(\mathfrak n^+\)" (which holds in any module) applies directly. The span of the other positive root vectors (\(P_{a,b}\), \(R^+_a\)) is closed under brackets with this \(\mathfrak{gl}\); they annihilate \(v\), so they also annihilate \(S_{-\beta}v\). This is the content of the paper's "same as the proof of Theorem 1", and it is how the Lean proof goes.

## Evidence and scope

The paper's proof is the single phrase "same as the proof of Theorem 1". Computational check: for all \(\delta_s-\epsilon_t\) in \(\mathfrak{osp}(2|2)\) to \(\mathfrak{osp}(7|2)\) and \(\mathfrak{osp}(2|4)\) to \(\mathfrak{osp}(6|4)\), at random atypical weights, the formula gives a singular vector and it is unique ([computation](#/computations?at=proposition-9)). For all isotropic roots of these algebras, [[osp-elimination]] also gives uniqueness at every weight on the hyperplane. The script `lean/scripts/check_osp.py` in the repository checks all four statements with the Lean definitions, non-vanishing and uniqueness included, in 30 cases with \(N+M\le4\) ([computation](#/computations?at=osp-definitions)).

## State in Lean

- `prop_9_primitive` {{lean:prop_9_primitive}}, `prop_9_weight` {{lean:prop_9_weight}}: for \(\beta\)-atypical \(\lambda\), \(S_{-\beta}v_\lambda^+\) is annihilated by \(\mathfrak n^+\) and has weight \(\lambda-\beta\).
- `hwvO_ne_zero` {{lean:hwvO_ne_zero}}, `prop_9_singular` {{lean:prop_9_singular}}, `prop_9_unique` {{lean:prop_9_unique}}: \(v_\lambda^+\ne0\), \(S_{-\beta}v_\lambda^+\ne0\), uniqueness. They need a model of the Verma module of \(\mathfrak{osp}\) (for \(\mathfrak{gl}\) see the [model](#/lean/item/model)).

## Role in the paper

It shows that Conjecture 8 holds for half of the odd roots of \(\mathfrak{osp}\).

## Sources

- LLW 2019 Proposition 9.
