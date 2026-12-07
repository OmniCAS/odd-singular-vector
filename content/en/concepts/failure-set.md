## Definition

Let \(\mathfrak b\) be a Borel subalgebra of a basic Lie superalgebra, \(\beta\) an odd positive root, \(H_\beta=\{\lambda:2(\lambda+\rho,\beta)=(\beta,\beta)\}\), and \(V_\beta(\lambda)\) the space of singular vectors of weight \(\lambda-\beta\) in \(M(\lambda)\) (with zero). The **failure set** is

\[
F(\mathfrak b,\beta)=\{\lambda\in H_\beta:\ \dim V_\beta(\lambda)\ge2\}.
\]

It is Zariski closed in \(H_\beta\) (the coefficients of the equations are polynomials in \(\lambda\), and dimension \(\ge2\) is the vanishing of minors). Zero off the hyperplane is the Casimir argument and holds everywhere; where odd reflections apply (for example every Borel subalgebra of \(\mathfrak{osp}\)), non-vanishing on the hyperplane is proved as well, and there the dichotomy holds exactly when \(F(\mathfrak b,\beta)=\varnothing\). Write \(\Lambda=\lambda+\rho\), \(\kappa=\Lambda-\beta\).

## Evidence and scope

The following is **computed** (exact, \(\lambda\) symbolic, stratified on \(H_\beta\); valid for every \(\lambda\), for the algebras computed only):

- \(\mathfrak{osp}\): 13 algebras (up to \(\mathfrak{osp}(6|4)\), \(\mathfrak{osp}(7|2)\), \(\mathfrak{osp}(2|8)\)), all Borel subalgebras with the fixed even part and all odd positive roots, 583 pairs; 41 have a non-empty failure set, all with \(\beta=\delta_s+\epsilon_t\). In \(\mathfrak{osp}(2|2n)\), \(\mathfrak{osp}(3|2)\), \(\mathfrak{osp}(5|2)\), \(\mathfrak{osp}(7|2)\) all are empty.
- **Shape.** All 116 components (100 of \(\{\dim\ge2\}\), 16 of \(\{\dim\ge3\}\)) are affine subspaces, each of the form \(\{\Lambda\perp x_1,\dots,x_r\}\) (\(\Lambda\)-type) or \(\{\kappa\perp x_1,\dots,x_r\}\) (\(\kappa\)-type) with \(x_j\) three or four letters (\(\delta_s\), \(\epsilon_t\)); half are of each type, exchanged in pairs by \(\Lambda\mapsto\beta-\Lambda\).
- **Dimensions.** At the generic point of a component: 2 on 86, 3 on 14 (three branches in one Borel subalgebra); and 5 at two points (\(\mathfrak{osp}(6|4)\), letters \(\epsilon_1\,\delta_2\,\epsilon_2\,\delta_1\,\epsilon_3\), \(\beta=\delta_2+\epsilon_1\), at \(\Lambda=0\) and \(\kappa=0\)).
- \(G(3)\): of 28 pairs for its 4 Borel subalgebras, one is non-empty: two isolated points, dimension 2, of neither \(\Lambda\)- nor \(\kappa\)-type, coming from the non-isotropic simple root \(\delta\). \(F(4)\): of 48 pairs for its 6 Borel subalgebras, 6 are non-empty: 20 lines in all, dimension 2, all of \(\Lambda\)- or \(\kappa\)-type.
- \(D(2,1;\alpha)\) (9 values of \(\alpha\)): only the Borel subalgebra whose simple roots are all odd, with \(\beta=\alpha_1+\alpha_2+\alpha_3\), is non-empty, with \(F=\{0,\beta\}\). This one is certified in Lean, for every \(\alpha\ne0,-1\).

**How much two branches explain.** Of the 100 components of \(\{\dim\ge2\}\), 82 are explained by two (or three) branches in one Borel subalgebra and 18 are not (“Question Q” is false as posed). Class by class, all are:

**Conjecture Q′** (computed only). Suppose the odd simple roots of all Borel subalgebras with the given even part are isotropic. For \(\lambda\in H_\beta\) let \(C(\lambda)\) be the set of Borel subalgebras reached from \(\mathfrak b\) by odd reflections that are typical for \(\Lambda\) and \(\kappa\), and \(T_{\tilde{\mathfrak b}}:V^{\tilde{\mathfrak b}}_\beta\to V^{\mathfrak b}_\beta\) the isomorphisms given by the odd reflections. Then

\[
V_\beta(\lambda)=\sum_{\tilde{\mathfrak b}\in C(\lambda)}T_{\tilde{\mathfrak b}}\big(S^+_{\tilde{\mathfrak b}}(\lambda)+S^-_{\tilde{\mathfrak b}}(\lambda)\big),
\]

where \(S^+\) is the sum of the singular vectors lying in some \(N_\alpha(\lambda)=U(\mathfrak n^-)f_\alpha v\) (\(\alpha\) an isotropic simple root with \((\Lambda,\alpha)=0\)), and \(S^-\) the sum of those lying in some \(f_\alpha M(\lambda)\) (\((\kappa,\alpha)=0\)). At a generic point of \(H_\beta\) this is trivial (\(\beta\) is simple for a Borel subalgebra of the class). It holds on the 116 components of \(\mathfrak{osp}\), the 20 lines of \(F(4)\) and for \(D(2,1;\alpha)\); there is no proof in general. The two points of \(G(3)\) need the branch through the non-isotropic simple root \(\delta\).

**What is proved on paper.** The failure set is closed; along odd reflections typical for \(\Lambda\) and \(\kappa\) the dimension does not change, so if the dichotomy holds for the Borel subalgebra at the end, \(F(\mathfrak b,\beta)\) lies in the union of the hyperplanes \((\Lambda,\alpha_i)=0\), \((\kappa,\alpha_i)=0\); for the lower bound from two branches and the family in \(\mathfrak{osp}(2m|2n)\), see [[two-branches]].

## Role in the paper

Beyond the paper. Read for an arbitrary Borel subalgebra, [[conjecture-8]] says that every failure set is empty; this records which are not, and what they look like.

## Common pitfalls

- The components come in pairs, as a duality \(\mathrm{Hom}(M(\mu),M(\lambda))\cong\mathrm{Hom}(M(-\lambda-2\rho),M(-\mu-2\rho))\) between Verma modules would give; this duality is not proved in the super case, and it is not used here.
- The numbers hold for the algebras computed only; a general description of the failure sets (which subspaces occur, when the dimension is 3 or 5) is open.

## Sources

- LeanProver computation: `strat_all.py`, `taskA.py`, `taskB.py`, `taskC.py`, `compare_AB.py` in `computations/open/` (this repository); see [the computational checks](#/computations?at=open-failure-sets).
