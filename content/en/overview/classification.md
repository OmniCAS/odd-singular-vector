This page puts the classification of the finite-dimensional simple Lie superalgebras next to what is known, type by type, about odd singular vectors. The question: \(\mathfrak g\) is a basic Lie superalgebra with a fixed Borel subalgebra \(\mathfrak b\), \(\beta\) is an odd positive root and \(\lambda\) a weight; how many singular vectors of weight \(\lambda-\beta\) does the Verma module \(M(\lambda)\) have (equivalently, how large is \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))\))? The expected answer: exactly a line on the hyperplane \(2(\lambda+\rho,\beta)=(\beta,\beta)\), and zero off it. When \(\beta\) is isotropic the condition reads \((\lambda+\rho,\beta)=0\), and this is LLW's Conjecture 8 ([[conjecture-8]]).

## The four states

Every cell of the table consists of one or more labels; each label is one of the four states below, and there is an extra mark “in the literature”:

{{classification:legend}}

The four states are kept apart and never merged. A cell may carry several labels, each for its own part: for example a proof “on paper” together with “computed” checks, or “certified” for \(m\ge1\) and “on paper” for \(m=0\).

The half “zero off the hyperplane” is not in the table: if \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))\ne0\), the quadratic Casimir element acts on \(M(\lambda-\beta)\) and on \(M(\lambda)\) by the same scalar, that is \((\lambda-\beta+\rho,\lambda-\beta+\rho)=(\lambda+\rho,\lambda+\rho)\), which is \(2(\lambda+\rho,\beta)=(\beta,\beta)\). This holds for every basic type and every Borel subalgebra; it is the classical argument and is not written in Lean. So the table only asks about the hyperplane.

## The classification

The finite-dimensional simple Lie superalgebras over the complex numbers with non-zero odd part were classified by Kac (Kac 1977). Those whose even part acts completely reducibly on the odd part are called classical (equivalently, the even part is a reductive Lie algebra); among the classical ones, those with a non-degenerate invariant bilinear form are called basic, and the other two families \(P(n)\), \(Q(n)\) are called strange; the ones that are not classical are of Cartan type. Type I means that the odd part is the sum of two irreducible \(\mathfrak g_{\bar0}\)-modules, type II that it is irreducible.

{{classification:kac}}

- The facts of the table were checked against Tables II and III of Frappat–Sciarrino–Sorba, *Dictionary on Lie superalgebras* (arXiv:hep-th/9607161), and against its sections on \(F(4)\), \(G(3)\), \(D(2,1;\alpha)\), \(P(n)\), \(Q(n)\) and the Cartan types. \(A(m|n)\cong A(n|m)\); the dictionary writes \(m>n\ge0\).
- In the computations type A is used in the form \(\mathfrak{gl}(m|n)\). On \(\mathfrak{sl}(n|n)\) the form is degenerate, and the simple roots of \(\mathfrak{psl}(n|n)\) are linearly dependent; neither is treated here.
- One \(\mathfrak g\) has several Borel subalgebras that are not conjugate, related by odd reflections, and a statement has to be made for each of them. Among the Borel subalgebras with a single odd simple root, one is called distinguished: for \(B(m|n)\) and \(D(m|n)\) it is “\(\delta\) first”, for \(C(n+1)\) it is “\(\epsilon\) first”.
- For \(m=1\), \(\mathfrak{osp}(2m|2n)\) is \(C(n+1)\); its Borel subalgebra “\(\delta\) first” has two odd simple roots \(\delta_1\pm\epsilon_1\). The Lean \(\mathfrak{osp}(2M|2N)\) includes \(M=1\), so this Borel subalgebra is within the certified range as well.

## The state of each type

The rows are grouped by type; each row is one Borel subalgebra with one kind of odd positive root. The three columns ask: on the hyperplane, do the singular vectors form exactly a line; is there an explicit formula; where does the formula vanish, and what replaces it there. A certified label links to the section of this book, and “◆ Lean” to the item of the formalization registry.

{{classification:status}}

## How to read the table

- **What is certified**: \(\mathfrak{gl}(m|n)\), and \(\mathfrak{osp}\) with the Borel subalgebra “\(\delta\) first”. The Lean statements for \(\mathfrak{osp}\) hold for general \(M\), \(N\) (\(\mathfrak{osp}(2M|2N)\) and \(\mathfrak{osp}(2M+1|2N)\)), not for small ranks only; their match with the paper rests on the trusted definitions of [[osp]].
- **What is on paper**: \(\mathfrak{osp}(2m|2n)\) with the Borel subalgebra “\(\epsilon\) first” (including the distinguished Borel subalgebra of \(C(n+1)\)); uniqueness for the root \(\delta_s\) of \(\mathfrak{osp}(1|2n)\); the exceptional types \(D(2,1;\alpha)\), \(G(3)\), \(F(4)\) with the Borel subalgebras given by one odd simple root and a grading of depth at most 2 (\(F(4)\) has two of these). These are proof drafts by LeanProver, refereed by another model instance, not checked by a human, and not written in Lean.
- **How far the computations go**: the exact computations on the exceptional types cover 53201 pairs (root, weight) for \(D(2,1;\alpha)\) with 7 values of \(\alpha\), 13170 for \(G(3)\), 60271 for the distinguished Borel subalgebra of \(F(4)\) and 2923 for each of its other two; no counterexample was found. The third Borel subalgebra of \(F(4)\) has a grading of depth 4, where the method of proof does not apply; there are only these computations.
- **Existence of the homomorphism** (for isotropic \(\beta\)) was known: Musson's Šapovalov elements (Musson 2017, see [[conjecture-8]]). For the non-isotropic roots, \(\delta_s\) of \(\mathfrak{osp}(2m+1|2n)\) and \(\delta\) of \(G(3)\), Sale 2017 (arXiv:1710.09966) already gives existence and an explicit formula for the singular vector, without settling whether the space of homomorphisms is one-dimensional; that formula has not been compared term by term with the chain-sum formula. What the table records type by type is uniqueness (dimension at most 1 for every \(\lambda\)), an explicit formula, and where it vanishes.
- **The chain-sum formula is not a new formula**: its part on \(\mathfrak g_0\) is the classical lowering-operator formula of Mickelsson–Zhelobenko (see the section “Literature” of [[chain-formula]]).
- **The paper's Conjecture 8 cannot be called fully proved**: the exceptional types have proofs on paper and computations only, are not written in Lean and were not checked by a human; Borel subalgebras with several odd simple roots are not covered (except “\(\delta\) first” for \(\mathfrak{osp}(2|2n)\)).
- **The results on the exceptional types are not presented as new**: for \(D(2,1;\alpha)\), LLW state that uniqueness was obtained by Cheng–Wang 2017, Lemma 2.3; Cheng–Wang 2018 (arXiv:1804.06951) say in subsection 1.5 of their introduction that the singular vector formulas associated with odd reflections for \(G(3)\) were unknown; the later literature on \(G(3)\), and the literature on \(F(4)\), were not searched systematically.

## Sources

- V. G. Kac, *Lie superalgebras*, Adv. Math. 26 (1977), 8–96: the classification.
- L. Frappat, A. Sciarrino, P. Sorba, *Dictionary on Lie superalgebras*, arXiv:hep-th/9607161: used to check the table of the classification.
- LLW 2019: Theorem 1, Proposition 9, Conjecture 8, Example 10.
- The certified items: [the formalization](#/lean); the proofs on paper and the computations: LeanProver's proof drafts and scripts (not on this site).
