## Definition

Let \(\mathfrak g\) be a basic Lie superalgebra (see [[superalgebra-classification]]) and \(\mathfrak h\) a Cartan subalgebra of the even part \(\mathfrak g_{\bar0}\). Under \(\mathfrak h\), \(\mathfrak g\) splits into root spaces; the roots in \(\mathfrak g_{\bar0}\) are called **even**, those in \(\mathfrak g_{\bar1}\) **odd**. Except for \(A(1|1)\), the root spaces of the basic types are one-dimensional. The invariant form gives a symmetric bilinear form \((\cdot,\cdot)\) on \(\mathfrak h^*\).

- An odd root \(\beta\) is **isotropic** if \((\beta,\beta)=0\); otherwise it is non-isotropic, and then \(2\beta\) is an even root. In this book the non-isotropic odd roots are only \(\pm\delta_i\) in \(B(m|n)\) and \(\pm\delta\) in \(G(3)\).
- A set of **positive roots** \(\Delta^+\) (\(\Delta=\Delta^+\sqcup(-\Delta^+)\), the roots on which a generic linear functional on \(\mathfrak h^*\) is positive) gives a **Borel subalgebra** \(\mathfrak b=\mathfrak h\oplus\mathfrak n^+\), where \(\mathfrak n^+\) is spanned by the root vectors of the positive roots. The roots of \(\Delta^+\) that are not sums of two positive roots are the **simple roots**.
- \(\rho=\rho_{\bar0}-\rho_{\bar1}\): half the sum of the even positive roots minus half the sum of the odd positive roots. It depends on the Borel subalgebra.

Verma modules \(M(\lambda)\), singular vectors, “odd positive roots” and the hyperplane \(2(\lambda+\rho,\beta)=(\beta,\beta)\) are all relative to a fixed Borel subalgebra.

## Odd reflections

The Borel subalgebras of a simple Lie algebra are all conjugate under the Weyl group. A Lie superalgebra is different: several Borel subalgebras can contain the same even Borel subalgebra, and they are related by **odd reflections**. If \(\alpha\) is an isotropic odd simple root, replacing \(\alpha\) by \(-\alpha\),

\[
\Delta^{+\prime}=\big(\Delta^+\setminus\{\alpha\}\big)\cup\{-\alpha\},
\]

gives another set of positive roots, with the same even positive roots and \(\rho'=\rho+\alpha\). The simple roots and the Dynkin diagram change with it: for example Frappat–Sciarrino–Sorba list 4 systems of simple roots for \(G(3)\) and 6 for \(F(4)\).

## The distinguished Borel subalgebra and the grading

Among the Borel subalgebras with exactly one odd simple root \(\alpha_*\) one is called **distinguished**. Grading the roots by their coefficient of \(\alpha_*\) gives \(\mathfrak g=\bigoplus_k\mathfrak g_k\), with \(\mathfrak g_0\) even and \(\mathfrak g_{\pm1}\) odd. For the distinguished Borel subalgebra the grading is \(\mathfrak g_{-1}\oplus\mathfrak g_0\oplus\mathfrak g_1\) in type I and \(\mathfrak g_{-2}\oplus\dots\oplus\mathfrak g_2\) in type II: depth at most 2. Other Borel subalgebras with one odd simple root can give deeper gradings: \(F(4)\) has three systems of simple roots with a single odd simple root, and the third (where the semisimple part of \(\mathfrak g_0\) is \(\mathfrak{sl}(2)\oplus\mathfrak{sl}(3)\)) gives a grading of depth 4: the coefficient of \(\alpha_*\) in the even root \(\epsilon_1+\epsilon_2\) is 4.

## Examples

The Borel subalgebras used in this book (for the notation of \(\mathfrak{osp}\) see [[osp]]):

| Type | Borel subalgebra | Number of odd simple roots | In this book |
| --- | --- | --- | --- |
| \(\mathfrak{gl}(m|n)\) | distinguished | 1 (\(\delta_1-\epsilon_1\)) | Theorem 1 of the paper, Lean |
| \(\mathfrak{gl}(m|n)\) | the \(\delta\) and \(\epsilon\) blocks exchanged | 1 | reduced to the distinguished one by the isomorphism exchanging the parities, Lean |
| \(\mathfrak{gl}(m|n)\) | any other order of the parities | several | the dichotomy and an explicit vector, proved on paper ([Chapter 10](#/borels)) |
| \(\mathfrak{osp}(2m+1|2n)\) | \(\delta\) first (distinguished) | 1 (isotropic for \(m\ge1\); for \(m=0\) the non-isotropic \(\delta_1\)) | Proposition 9, Conjecture 8, Lean |
| \(\mathfrak{osp}(2m+1|2n)\), \(m\ge1\) | \(\epsilon\) first | 2 (one isotropic, one not) | the dichotomy for roots with support of type A; for the other roots, non-zero on the hyperplane and a line for generic \(\lambda\) (proved on paper, [Chapter 10](#/borels)) |
| \(\mathfrak{osp}(2m|2n)\), \(m\ge2\) | \(\delta\) first (distinguished) | 1 | Proposition 9, Conjecture 8, Lean |
| \(\mathfrak{osp}(2m|2n)\), \(m\ge2\) | \(\epsilon\) first | 1 | \(\mathrm{Hom}=\mathbb C\) and the chain-sum formula, Lean |
| \(\mathfrak{osp}(2|2n)=C(n+1)\) | \(\epsilon\) first (distinguished) | 1 | \(\mathrm{Hom}=\mathbb C\) and the chain-sum formula, Lean |
| \(\mathfrak{osp}(2|2n)=C(n+1)\) | \(\delta\) first | 2 (\(\delta_1\pm\epsilon_1\)) | Lean |
| \(D(2,1;\alpha)\) | distinguished | 1 | \(\mathrm{Hom}=\mathbb C\) and an explicit formula, Lean |
| \(D(2,1;\alpha)\) | the other two with one odd simple root | 1 | \(\mathrm{Hom}=\mathbb C\) and an explicit formula, Lean |
| \(D(2,1;\alpha)\) | the fourth | 3 | where the dichotomy fails; the complete answer for every \(\lambda\) is certified in Lean: on the hyperplane, exactly two-dimensional at \(\lambda=0\) and \(\lambda=\beta\), a line elsewhere ([Chapter 10](#/borels)) |
| \(G(3)\) | distinguished | 1 | \(\mathrm{Hom}=\mathbb C\) and the explicit formula, Lean |
| \(F(4)\) | distinguished | 1 | \(\mathrm{Hom}=\mathbb C\) and the explicit formula, Lean (for three roots, where it vanishes, \(W\) divided by a linear form spans, Lean; that this is a multiple of the derivative: on paper) |
| \(F(4)\) | the second with one odd simple root, (ii) | 1 | \(\mathrm{Hom}=\mathbb C\) and the explicit formula, Lean |
| \(F(4)\) | the third with one odd simple root, (iii), grading of depth 4 | 1 | six roots proved on paper, two computed ([Chapter 10](#/borels)) |

For \(\mathfrak{osp}\), “\(\delta\) first” means that the basis of the vector representation is ordered with the \(\delta\) block first and the \(\epsilon\) block after it, so that the positive root vectors are upper triangular; “\(\epsilon\) first” is the other way round. For the roots of \(\mathfrak{gl}(m|n)\) see [[roots-rho]].

## Role in the paper

The paper uses the distinguished Borel subalgebra of \(\mathfrak{gl}(m|n)\) and the Borel subalgebra “\(\delta\) first” of \(\mathfrak{osp}\); Conjecture 8 does not say which Borel subalgebra. Besides these two, the Lean formalization also covers the Borel subalgebra “\(\epsilon\) first” of \(\mathfrak{osp}(2m|2n)\). How far the proofs go for each type and each Borel subalgebra is the subject of the chapter [the state of each type](#/classification).

## Sources

- Frappat–Sciarrino–Sorba 1996 (systems of simple roots and Dynkin diagrams).
- Cheng–Wang 2012 Ch. 1 (odd reflections).
- LLW 2019 §2.4.
