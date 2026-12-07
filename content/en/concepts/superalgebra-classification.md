## Definition

A Lie superalgebra \(\mathfrak g=\mathfrak g_{\bar0}\oplus\mathfrak g_{\bar1}\) is **simple** if it is not zero and has no non-zero proper graded ideal. From now on we only look at finite-dimensional simple Lie superalgebras over the complex numbers with odd part \(\mathfrak g_{\bar1}\ne0\) (those with zero odd part are the simple Lie algebras). According to how the even part acts on the odd part they fall into three classes:

- **classical**: the representation of \(\mathfrak g_{\bar0}\) on \(\mathfrak g_{\bar1}\) is completely reducible; equivalently, \(\mathfrak g_{\bar0}\) is a reductive Lie algebra. Then \(\mathfrak g_{\bar1}\) is either irreducible as a \(\mathfrak g_{\bar0}\)-module (**type II**) or the sum of two irreducible modules \(\mathfrak g_{\bar1}=\mathfrak g_{-1}\oplus\mathfrak g_1\) (**type I**).
- Among the classical ones, those with a non-degenerate, even, supersymmetric invariant bilinear form are called **basic**, the others **strange**.
- The ones that are not classical are of **Cartan type**.

## Intuition

The basic types are the closest to the simple Lie algebras: they have a Cartan subalgebra, a root system, a Weyl group and a quadratic Casimir element, and highest weight theory and Verma modules carry over. There are two differences: an odd root can be isotropic, \((\beta,\beta)=0\); and the Borel subalgebras are not all conjugate (see [[borel-subalgebras]]). The paper's question and Conjecture 8 are both posed for the basic types.

## Kac's classification

**Theorem** (Kac 1977). The finite-dimensional simple Lie superalgebras over the complex numbers with non-zero odd part are exactly those in the table:

| Class | Notation | Realization | Even part \(\mathfrak g_{\bar0}\) | Type | Odd roots |
| --- | --- | --- | --- | --- | --- |
| basic | \(A(m|n)\), \(m\ne n\), \(m,n\ge0\) | \(\mathfrak{sl}(m+1|n+1)\) | \(\mathfrak{sl}(m+1)\oplus\mathfrak{sl}(n+1)\oplus\mathbb C\) | I | all isotropic |
| basic | \(A(n|n)\), \(n\ge1\) | \(\mathfrak{psl}(n+1|n+1)\) | \(\mathfrak{sl}(n+1)\oplus\mathfrak{sl}(n+1)\) | I | all isotropic |
| basic | \(B(m|n)\), \(m\ge0\), \(n\ge1\) | \(\mathfrak{osp}(2m+1|2n)\) | \(\mathfrak{so}(2m+1)\oplus\mathfrak{sp}(2n)\) | II | \(\pm\delta_i\pm\epsilon_j\) isotropic; \(\pm\delta_i\) not isotropic |
| basic | \(C(n+1)\), \(n\ge1\) | \(\mathfrak{osp}(2|2n)\) | \(\mathbb C\oplus\mathfrak{sp}(2n)\) | I | all isotropic |
| basic | \(D(m|n)\), \(m\ge2\), \(n\ge1\) | \(\mathfrak{osp}(2m|2n)\) | \(\mathfrak{so}(2m)\oplus\mathfrak{sp}(2n)\) | II | all isotropic |
| basic, exceptional | \(D(2,1;\alpha)\), \(\alpha\ne0,-1\) | dimension \(9|8\) | \(\mathfrak{sl}(2)\oplus\mathfrak{sl}(2)\oplus\mathfrak{sl}(2)\) | II | \(\pm\epsilon_1\pm\epsilon_2\pm\epsilon_3\), all isotropic |
| basic, exceptional | \(G(3)\) | dimension \(17|14\) | \(G_2\oplus\mathfrak{sl}(2)\) | II | \(\pm\epsilon_i\pm\delta\) isotropic; \(\pm\delta\) not isotropic |
| basic, exceptional | \(F(4)\) | dimension \(24|16\) | \(\mathfrak{so}(7)\oplus\mathfrak{sl}(2)\) | II | \(\tfrac12(\pm\epsilon_1\pm\epsilon_2\pm\epsilon_3\pm\delta)\), all isotropic |
| strange | \(P(n)\), \(n\ge2\) | a subalgebra of \(\mathfrak{sl}(n+1|n+1)\) | \(\mathfrak{sl}(n+1)\) | I | not basic |
| strange | \(Q(n)\), \(n\ge2\) | a subalgebra of \(\mathfrak{sl}(n+1|n+1)\) modulo its centre | \(\mathfrak{sl}(n+1)\) | II | not basic |
| Cartan type | \(W(n)\), \(S(n)\), \(\tilde S(n)\), \(H(n)\) | the derivations \(W(n)\) of a Grassmann algebra and subalgebras of it | — | — | not classical |

- \(A(m|n)\cong A(n|m)\). A non-isotropic odd root \(\beta\) has \(2\beta\) an even root: \(2\delta_i\) in \(B(m|n)\) is a root of \(\mathfrak{sp}(2n)\), and \(2\delta\) in \(G(3)\) is a root of \(\mathfrak{sl}(2)\). The odd roots of all the other types are isotropic.
- Positive odd roots: \(D(2,1;\alpha)\) has 4, \(G(3)\) has 7 (six isotropic, and \(\delta\)), \(F(4)\) has 8.
- The ranges of the Cartan types differ between sources (a few in low rank are isomorphic to classical ones) and are not given here.
- The facts of the table were checked against Tables II and III of Frappat–Sciarrino–Sorba 1996 and against its entries on the exceptional, strange and Cartan types.

## Examples

- \(\mathfrak{gl}(m|n)\) is not simple. Its part of supertrace zero is \(\mathfrak{sl}(m|n)\); for \(m\ne n\) the identity matrix \(I\) has supertrace \(m-n\ne0\), so \(\mathfrak{gl}(m|n)=\mathfrak{sl}(m|n)\oplus\mathbb CI\), and \(\mathfrak{sl}(m|n)\) is the \(A(m-1|n-1)\) of the table. For \(m=n\), \(I\in\mathfrak{sl}(n|n)\) is central and the simple one is the quotient \(\mathfrak{psl}(n|n)=\mathfrak{sl}(n|n)/\mathbb CI\). The paper and this book work with type A in the form [[gl-mn|\(\mathfrak{gl}(m|n)\)]]: its supertrace form is non-degenerate, and its roots and \(\rho\) are very concrete.
- [[osp|\(\mathfrak{osp}(M|2n)\)]] lies in three series according to \(M\): \(M=2m+1\) gives \(B(m|n)\), \(M=2\) gives \(C(n+1)\), \(M=2m\ge4\) gives \(D(m|n)\). All odd roots of \(\mathfrak{osp}(1|2n)=B(0|n)\) are non-isotropic.
- \(D(2,1;\alpha)\) is a one-parameter deformation of \(D(2|1)=\mathfrak{osp}(4|2)\), which it is for \(\alpha=1\); the paper writes \(D(2|1;\zeta)\).
- The odd part of \(G(3)\) is the tensor product of the 7-dimensional representation of \(G_2\) and the 2-dimensional representation of \(\mathfrak{sl}(2)\); the odd part of \(F(4)\) is the tensor product of the 8-dimensional spin representation of \(\mathfrak{so}(7)\) and the 2-dimensional representation of \(\mathfrak{sl}(2)\).

## Why only the basic types

A non-degenerate even invariant form gives the form \((\cdot,\cdot)\) on \(\mathfrak h^*\), \(\rho\) and the quadratic Casimir element; so the condition \(2(\lambda+\rho,\beta)=(\beta,\beta)\) makes sense, and comparing the scalars of the Casimir element shows that it is necessary for \(M(\lambda)\) to have a singular vector of weight \(\lambda-\beta\). The other two classes lack these tools: every invariant bilinear form on \(P(n)\) vanishes identically; the Cartan subalgebra of \(Q(n)\) has an odd part; the Cartan types are not classical.

Type A appears only in the form \(\mathfrak{gl}(m|n)\); the results for \(\mathfrak{sl}(m|n)\), \(m\ne n\), follow by restriction (\(I\) is central and the root lattice restricts injectively to \(\mathfrak h_{\mathfrak{sl}}\)); for the distinguished Borel subalgebra and the one with the blocks exchanged this is certified in Lean, for the subalgebra of \(U(\mathfrak{gl}(m|n))\) generated by \(\mathfrak{sl}(m|n)\), which is \(U(\mathfrak{sl}(m|n))\) (certified as well). The form on \(\mathfrak{sl}(n|n)\) is degenerate and the simple roots of \(\mathfrak{psl}(n|n)\) are linearly dependent; moreover the supertrace functional \(\sum_s\delta_s-\sum_t\epsilon_t\) is then a sum of positive roots that vanishes on \(\mathfrak h_{\mathfrak{sl}}\), so distinct \(\mathfrak{gl}\)-weights cannot be told apart there and the question has to be posed again; this book treats neither. See [the state of each type](#/classification).

## Role in the paper

The paper's main character is type A (in the form \(\mathfrak{gl}(m|n)\)); §2.4 passes to \(\mathfrak{osp}\) (types B, C, D) and poses [[conjecture-8]] for basic Lie superalgebras in general; among the exceptional types the paper mentions the known result for \(D(2|1;\zeta)\). How far the proofs go, type by type and Borel by Borel, is listed in the last chapter of Part III, [the state of each type](#/classification).

## Sources

- Kac 1977.
- Frappat–Sciarrino–Sorba 1996 (used to check the table of the classification).
- Cheng–Wang 2012 Ch. 1.
