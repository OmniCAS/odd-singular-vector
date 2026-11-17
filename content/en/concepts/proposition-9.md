## Statement

**Proposition 9** (LLW 2019). Let \(\mathfrak g=\mathfrak{osp}(2m|2n)\) or \(\mathfrak{osp}(2m+1|2n)\), and \(\beta=\delta_s-\epsilon_t\). Set the convention \(\epsilon_{\bar i}:=\delta_i\) and let

\[
e_J=e_{\epsilon_t-\epsilon_{j_p}}e_{\epsilon_{j_p}-\epsilon_{j_{p-1}}}\cdots e_{\epsilon_{j_1}-\epsilon_{\bar s}},\qquad S_{-\beta}=\sum_{J\in\mathcal A}d_Je_J,
\]

with \(d_J\) as in (6). If \(\lambda\) is \(\beta\)-atypical, then \(S_{-\beta}v_\lambda^+\) is a singular vector of weight \(\lambda-\beta\) in \(M(\lambda)\), unique up to a scalar.

## Intuition

The root \(\delta_s-\epsilon_t\) and the simple roots below it, \(\delta_{i+1}-\delta_i\), \(\delta_1-\epsilon_1\), \(\epsilon_j-\epsilon_{j+1}\), are all roots of a Levi subalgebra of type \(\mathfrak{gl}\). The other simple root vector (such as \(e_{\epsilon_{m-1}+\epsilon_m}\)) annihilates \(S_{-\beta}v\) automatically for weight reasons: \(\lambda-\beta+\epsilon_{m-1}+\epsilon_m\) is not a weight of \(M(\lambda)\). This is probably what the paper means by "same as the proof of Theorem 1". This is this site's interpretation, and it is not formalized.

## Evidence and scope

The paper's proof is the single phrase "same as the proof of Theorem 1". Computational check: for all \(\delta_s-\epsilon_t\) in \(\mathfrak{osp}(2|2)\) to \(\mathfrak{osp}(7|2)\) and \(\mathfrak{osp}(2|4)\) to \(\mathfrak{osp}(6|4)\), at random atypical weights, the formula gives a singular vector and it is unique ([computation](#/computations?at=proposition-9)). For all isotropic roots of these algebras, [[osp-elimination]] also gives uniqueness at every weight on the hyperplane.

## Role in the paper

It shows that Conjecture 8 holds for half of the odd roots of \(\mathfrak{osp}\).

## Sources

- LLW 2019 Proposition 9.
