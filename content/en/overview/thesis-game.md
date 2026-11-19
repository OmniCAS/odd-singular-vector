Chapters 4 and 5 of the master's thesis of Zhihong Wang, *Singular vector formulas for ortho-symplectic Lie superalgebras* (East China Normal University, 2022; written in Chinese, the title is translated here), give a combinatorial proof of uniqueness for the longest odd root of \(\mathfrak{osp}(2|2m)\): the linear system "a singular vector of weight \(\lambda-\beta\)" is turned into a cutting game on a graph shaped like a hairpin. The unknowns are the ways of cutting the graph into pieces, the equations are "dig a hole at a simple root", and the rule is "a known finer cut and one equation give a cut with one cut fewer". The game starts from "every edge cut" and reaches "nothing cut", so every coefficient is determined by the coefficient of the finest term: this is uniqueness. This page restates the graph, the rules and the proof, and the reader can play the game on the page.

The restatement comes from LeanProver's notes on reading the thesis. The three sources are kept apart: the graph, the rules and the proof of the thesis's Lemma 5.2 (Wang 2022) are the thesis's, restated here and not formalized; the results of the section "Computed checks" are computed (\(m\le4\)), not proved; the uniqueness itself (for \(\mathfrak{osp}(2M|2N)\) in general) is certified in Lean, by a different proof (see "Relation to the results of this site"). The equations and coefficients of the game on this page are data computed exactly in the Verma module.

## The setting

Take \(\mathfrak g=\mathfrak{osp}(2|2m)\). The thesis writes \(\delta_0\) for the coordinate of the even part \(\mathfrak{o}(2)\) (in this site's notation for "\(\epsilon\) first" it is \(\epsilon_1\)) and \(\delta_1,\dots,\delta_m\) for the others. The simple roots are those of type C:

\[
\alpha_0=\delta_0-\delta_1,\qquad \alpha_i=\delta_i-\delta_{i+1}\ (1\le i\le m-1),\qquad \alpha_m=2\delta_m ,
\]

where \(\alpha_0\) is odd and isotropic. This is the standard Borel subalgebra of \(C(m+1)\), that is, this site's Borel subalgebra with "\(\epsilon\) first" for \(M=1\) ([[borel-subalgebras]]; the [trusted definitions](#/lean/item/def-osp-eps) in the registry). The root studied is the longest odd root

\[
\beta=\delta_0+\delta_1=\alpha_0+2\alpha_1+\dots+2\alpha_{m-1}+\alpha_m ,
\]

which is \(\epsilon_1+\delta_1\) in this site's notation.

Let \(M(\lambda)\) be the Verma module of highest weight \(\lambda\) and \(v_\lambda\) its highest weight vector. Write a vector of weight \(\lambda-\beta\) as \(v=\sum_\Gamma t_\Gamma f_\Gamma v_\lambda\), where \(f_\Gamma\) runs over a PBW basis of \(U(\mathfrak n^-)_{-\beta}\). Then \(v\) is a singular vector if and only if \(e_\alpha v=0\) for every simple root \(\alpha\); this is a linear system in the \(t_\Gamma\). Uniqueness says that its solutions form at most a line. In the coefficients below, \(a_0=\lambda(h_{\delta_0})\) and \(a_i=\lambda(h_{\delta_i})\) are the coordinates of \(\lambda\).

Section 5.3 of the thesis reduces the general case, \(\mathfrak{osp}(2n|2m)\) and \(\beta=\epsilon_p+\delta_q\), to this one by one reduction step, argued with sketches only; this page does not discuss that step.

## The hairpin

**Definition 4.1** (Wang 2022, PDF pp. 39–40). The positive root graph of \(\beta\) is a path with \(2m\) vertices, drawn as a hairpin: the top row is \(\alpha_0,\alpha_1,\dots,\alpha_{m-1}\) from left to right, the bend is \(\alpha_m\), and the bottom row runs back from right to left, \(\alpha_{m-1},\dots,\alpha_1\). The vertices are simple roots; \(\alpha_0\) is drawn as ⊗ (odd) and \(\alpha_m\) with a double ring (a long root). Column \(c\) of the top row and column \(c\) of the bottom row are the same simple root \(\alpha_c\), because \(\alpha_c\) has coefficient 2 in \(\beta\).

- **Property 4.1**: every connected sub-path is a positive root (add the simple roots at its vertices); conversely every positive root occurs in this way (\(\beta\) is the highest root), and a root may occur at two places, in the top row and in the bottom row. For example the top piece \(\alpha_i,\dots,\alpha_{j-1}\) is \(\delta_i-\delta_j\); from \(\alpha_i\) in the top row round the bend to \(\alpha_j\) in the bottom row is \(\delta_i+\delta_j\) (\(2\delta_i\) when \(i=j\)); the top piece \(\alpha_0,\dots,\alpha_{p-1}\) containing \(\alpha_0\) is \(\delta_0-\delta_p\), and going round the bend gives \(\delta_0+\delta_p\).
- **Property 4.2**: the bracket of two root vectors is non-zero if and only if the two pieces can be spliced into one (\([e_\alpha,e_\gamma]\)), or one piece can be cancelled from an end of the other (\([e_\alpha,f_\gamma]\)).

Try it on the graph below: click a vertex and then another one, to see the root of the piece between them; the other place of the same root is dashed.

{{game:paths m=3}}

## Partitions and the PBW basis

- **Definition 4.3** (Wang 2022, partition graphs): cut any of the \(2m-1\) edges of the path. Each piece is then a positive root, so the cut gives a partition of \(\beta\) into positive roots. "An odd root at most once" holds automatically, since only the piece containing \(\alpha_0\) is odd. There are \(2^{2m-1}\) cut sets.
- **Definition 4.4** (Wang 2022, equivalence): two cut sets are equivalent when they give the same multiset of roots.
- **Definition 4.5** (Wang 2022, common cuts): both rows are cut at the same column. The edge between \(\alpha_0\) and \(\alpha_1\) is in the top row only, and cutting it counts as a common cut; cutting both edges at the bend counts too. The common cuts divide the graph into common-cut blocks.
- **Property 4.3**: two cut sets are equivalent if and only if one is obtained from the other by flipping some common-cut blocks (exchanging the two rows inside the block). The block containing \(\alpha_0\) cannot be flipped.

Every class corresponds to a PBW monomial \(f_\Gamma\) of \(U(\mathfrak n^-)_{-\beta}\): the product of the negative root vectors of the pieces, in the convex order (Section 4.2 of the thesis). So the number of classes is the dimension of the weight space: 2, 7, 25, 90 for \(m=1,2,3,4\), which satisfy the recursion \(b_k=5(b_{k-1}-b_{k-2})\) of Section 5.2 of the thesis.

The first graph below can be cut by hand: click an edge to cut or join it; the dashed vertical lines mark the common cuts, and below it are the roots of the pieces, the number of the class and its PBW monomial, and the other cut sets of the same class.

{{game:cutter m=2}}

The second lists all the classes; for a class with more than one cut set, click ⇅ to see the flips. For \(m=2\) the classes carry the numbers of the figure on p. 38 of the thesis (PDF p. 52); for the other \(m\) the numbers are this page's own, from the most pieces to the fewest.

{{game:classes m=2}}

## Digging a hole: the equations

Let \(v=\sum_\Gamma t_\Gamma f_\Gamma v_\lambda\) be a singular vector. For a simple root \(\alpha\), expand \(e_\alpha v=0\) in the weight \(\lambda-\beta+\alpha\) (Wang 2022, Lemma 4.5):

- \(e_\alpha\) acting on a piece \(\gamma\) is non-zero only when \(\alpha\) is at an end of the piece: \(\alpha\) is "dug out" of the end, with a structure constant as coefficient;
- if a piece is \(\alpha\) on its own, digging it out gives a term \(h_\alpha\), whose coefficient is linear in \(\lambda\).

So the coordinates of \(e_\alpha v\) are indexed by "partition graphs with a hole" \(\Gamma'\), and \(\Gamma'\) is a partition of \(\beta-\alpha\). For each hole graph, the unknowns of the equation \(g_{\Gamma'}=0\) are (Wang 2022, Corollaries 4.7, 4.8):

- \(\Gamma_0\): put \(\alpha\) back into the hole and cut both sides, so that \(\alpha\) is a piece on its own. Its coefficient is linear in \(\lambda\) and may vanish.
- \(\Gamma_{11},\Gamma_{12},\Gamma_{21},\Gamma_{22}\): put \(\alpha\) back and join it to the piece on its left or on its right. When the left (right) side of the hole is a common cut, there is a piece to join in both rows, and the two graphs obtained may be equivalent (only one counts when the block is symmetric). These coefficients are all non-zero constants.

In terms of multisets of roots it is cleanest: in the equation of the hole graph \(\Gamma'\), the unknowns are \(\Gamma'\) with \(\{\alpha\}\) added (this is \(\Gamma_0\)), and the partitions obtained from \(\Gamma'\) by replacing one root \(\gamma\) by \(\gamma+\alpha\) (when \(\gamma+\alpha\) is a root). Note that \(\Gamma_0\) in an equation means the graph with \(\alpha\) on its own; it is not the class numbered \(\Gamma_0\) in the figures below (everything cut). The game on this page only says "the class with \(\alpha\) on its own".

This depends on the choice of basis. LeanProver computed these equations in the Verma module: with the PBW basis of the convex order, the unknowns of every equation are exactly the ones above, with the same kinds of coefficients; with another order, reordering brings in further unknowns (for \(m=4\), in 35 of the 181 equations). The thesis says that its basis is the PBW basis of the convex order, and the rule depends on this.

Below, the equations can be viewed one by one: choose a simple root, then a hole graph (the red dashed circle is the hole). The coefficients shown were computed in the Verma module in the PBW basis of the convex order; the root vectors are the matrices of the Lean definitions, so the constants are \(\pm1\), \(\pm2\) and so on, and may differ from the normalization of the thesis by constant factors.

{{game:equations m=2}}

## The game

The rules (Wang 2022, Corollary 4.9, Proposition 4.10):

1. Write \(\Gamma_{\rm init}\) for the partition graph with every edge cut: all its pieces are simple roots, and its monomial \(m_0\) is the product of the simple root vectors. Put \(t_{\Gamma_{\rm init}}=1\).
2. The known set \(X_{\rm sol}\) contains only \(\Gamma_{\rm init}\) at first.
3. A step: take a simple root \(\alpha\) and a hole graph \(\Gamma'\). If its \(\Gamma_0\) is known and exactly one of the joined graphs is unknown, add that one to \(X_{\rm sol}\).
4. The game is won when \(X_{\rm sol}\) contains every partition graph.

Why a step is sound: the equation is \(c_0(\lambda)\,t_{\Gamma_0}+\sum_ic_i\,t_{\Gamma_i}=0\) with non-zero constants \(c_i\), so the one unknown can be solved for; that \(c_0(\lambda)\) vanishes at some \(\lambda\) does not matter, since \(t_{\Gamma_0}\) is known. When the game is won, every \(t_\Gamma\) is determined linearly by \(t_{\Gamma_{\rm init}}\), so the singular vectors form at most a line, and a non-zero singular vector has a non-zero coefficient on \(m_0\). Every step turns a known finer cut (\(\alpha\) on its own) into a cut with one cut fewer (\(\alpha\) joined to a neighbour), so the game moves from the finest cut to the coarsest.

Play it below. On the left are all the classes, the known ones in green; at first only the one with every edge cut is known. On the right are all the equations, each written "the class with \(\alpha\) on its own → the classes with \(\alpha\) joined", the known ones in green. Click an equation: if it can be used, the class it gives lights up; if not, the reason is shown. "Next step" finds an equation that can be used, "One round" uses all the equations usable at that moment at once, and "Play to the end" goes on to the end.

{{game:play m=2}}

Things to try:

- Switch to \(m=3\) (25 classes, 41 equations) or \(m=4\) (90 classes, 181 equations).
- Tick "without the equations of \(\alpha_m\)": the game is still won; this is the thesis's Remark 5.2 (Wang 2022).
- Tick "without the equations of \(\alpha_0\)": it is won too. The thesis does not say this: the proof of its Lemma 5.2 (Wang 2022) uses \(\alpha_0\), but the even simple roots are in fact enough. This agrees with the idea of the [[symbol-criterion|symbol criterion]], where uniqueness also uses only the positive root vectors of the even part.
- Tick both: not a single step can be taken.
- Use "One round" only: \(m=1,2,3,4\) need 1, 4, 9, 16 rounds, exactly \(m^2\). This is an observation, not proved.

These are computed for \(m\le4\); they are not proofs.

## Why the game is always won: Lemma 5.2

**Lemma 5.2** (Wang 2022, PDF pp. 55–58). Let \(\mathcal F_k\) be the family of partition graphs "with everything to the right of column \(k\) cut, anything on the left"; \(\mathcal F_0=\{\Gamma_{\rm init}\}\), and \(\mathcal F_m\) is everything. The lemma says: if the known set contains \(\mathcal F_k\), then steps of the game give \(\mathcal F_{k+1}\).

The bookkeeping of the proof is the **maximal numbers of connections** \((u,v)\): at column \(k+1\), the top row and the bottom row each have a piece ending there on the right; \(u\) and \(v\) count how many edges these two pieces reach to the left. Because of the flips, \((u,v)\) is an unordered pair.

- \((0,0)\): \(\alpha_{k+1}\) is a piece on its own in both rows; these are the known graphs of \(\mathcal F_k\).
- First stage: use the equations of the simple roots \(\alpha_k,\alpha_{k-1},\dots,\alpha_1,\alpha_0\) in turn. In each equation the graph with the simple root of the hole on its own is known; joining the hole to the left leaves the numbers of connections unchanged, so the graph stays in the known family; joining it to the right gives exactly one new graph (the common-cut block on the right is symmetric), whose number of connections goes up by one. So exactly one unknown appears, and it can be added. This gives \((1,0),(2,0),\dots,(k+1,0)\) in turn.
- Second stage: for \((0,\ge1)\), where the bottom row is already connected and the top row is not, use \(\alpha_k,\dots,\alpha_1\) in turn in the same way, to get \((1,\ge1),\dots,(k,\ge k)\); their union is \((\ge1,\ge1)\).
- The three parts \((0,0)\), \((0,\ge1)\), \((\ge1,\ge1)\) are disjoint, and their union is exactly \(\mathcal F_{k+1}\).
- Remark 5.1 (Wang 2022): in general both \((u,v)\to(u+1,v)\) and \((u,v)\to(u,v+1)\) can be taken, so other paths work too.

**Theorem 5.1** (Wang 2022). Starting from \(X_{\rm sol}=\mathcal F_0\) and applying Lemma 5.2 again and again, with a last step across the bend \(\alpha_m\) (Remark 5.2: for type C this step is the same as for \(\alpha_{m-1}\), and it does not need the equations of \(\alpha_m\)), gives every partition graph. So: if a singular vector exists, it is unique up to a scalar, and the game solves for it term by term.

Below is the game for \(m=3\), arranged by columns: each group is what \(\mathcal F_k\) adds to \(\mathcal F_{k-1}\), and the cards show \((u,v)\) (the larger first). Here "Next step" goes column by column: first column 1, then column 2, then column 3; within a column by increasing \((u,v)\), first \((1,0),(2,0),\dots\), then the ones connected in both rows. The columns add 1, 5 and 18 graphs.

{{game:play m=3 columns}}

## Relation to the results of this site

**Uniqueness.** For the Borel subalgebra with "\(\epsilon\) first" and \(\beta=\epsilon_p+\delta_q\), this site proves that on the hyperplane the singular vectors are spanned by the chain-sum vector {{lean:eps_plus_unique}}, and that off the hyperplane they are zero {{lean:eps_plus_off}}; this holds for \(\mathfrak{osp}(2M|2N)\) in general, including \(M=1\), that is \(\mathfrak{osp}(2|2m)\) ([the registry](#/lean/item/eps-borel)). The proof there is a leading-term analysis, an argument of the same kind as the [[symbol-criterion|symbol criterion]], not this game. The game of the thesis is an explicit elimination proof of the same conclusion for \(\mathfrak{osp}(2|2m)\) and \(\beta=\delta_0+\delta_1\).

**Existence.** The thesis's Theorem 5.1 (Wang 2022) assumes that a singular vector exists. On the hyperplane, existence is given by Musson's Šapovalov elements ([[conjecture-8]]), and also by this site's explicit formula: the chain-sum vector is annihilated by \(\mathfrak n^+\) {{lean:eps_plus_primitive}}, is non-zero {{lean:eps_plus_ne_zero}}, and \(\mathrm{Hom}=\mathbb C\) {{lean:eps_plus_hom}}. So for \(\mathfrak{osp}(2|2m)\) and \(\beta=\delta_0+\delta_1\), on the hyperplane a singular vector exists and is unique up to a scalar; for general \(M\) and \(N\) this is certified in Lean.

**The chain-sum formula is a sum over all cut sets.** The chain-sum formula for "\(\epsilon\) first" ([[chain-formula]]; the [trusted definitions](#/lean/item/def-osp-eps) in the registry), for \(M=1\) and \(\beta=\epsilon_1+\delta_1\), starts at \(i_0=\bar\delta_1\); the chain runs through the positions \(\bar\delta_1,\bar\delta_2,\dots,\bar\delta_m,\delta_m,\dots,\delta_1,\epsilon_1\), whose successive differences are \(\alpha_1,\dots,\alpha_{m-1},\alpha_m,\alpha_{m-1},\dots,\alpha_1,\alpha_0\): exactly the hairpin walked from the end \(\alpha_1\) of the bottom row to \(\alpha_0\). The \(2m-1\) positions in the middle are exactly the \(2m-1\) edges of the hairpin. So the chain-sum formula reads

\[
W(\lambda)=\sum_{S}\Big(\prod_{e\notin S}A_e(\lambda)\Big)\,f_{\gamma_1}f_{\gamma_2}\cdots f_{\gamma_r}\,v_\lambda ,
\]

where \(S\) runs over the cut sets (the sets of cut edges), \(\gamma_1,\dots,\gamma_r\) are the roots of the pieces, in order from the end \(\alpha_1\) of the bottom row to the end \(\alpha_0\), and \(f_\gamma\) is the corresponding root vector of the chain. With \(l_k=a_k+m+1-k\), the linear forms on the edges are: \(-2l_1\) on the edge between \(\alpha_0\) and \(\alpha_1\); \(-(l_1+l_k)\) on the top edge between columns \(k-1\) and \(k\), and on the top edge at the bend (\(k=m\)); \(l_k-l_1\) on the bottom edge between columns \(k-1\) and \(k\), and on the bottom edge at the bend (\(k=m\)). The term with every edge cut has coefficient 1, and its monomial is the product of the simple root vectors.

Cut the edges below to see the term of each cut set; for \(m\le3\) all the terms can be listed.

{{game:cutter m=3 chain}}

The chain-sum formula is not a new formula: its part in \(\mathfrak g_0\) is the classical formula for lowering operators (see the section "Literature" of [[chain-formula]]).

**The coefficients of the game and the chain sum.** On the hyperplane the chain-sum vector is a non-zero singular vector; by uniqueness it differs from the vector the game solves for by a scalar only. So the \(t_\Gamma\) the game solves for one by one are the coefficients of the chain sum once it is reordered into the PBW basis of the convex order (up to one common scalar). Reordering gathers onto one basis element the terms of the different cut sets of a class and the finer terms produced by reordering, so \(t_\Gamma\) is in general not a single product.

## Computed checks

These are LeanProver's checks, all computed, none of them a proof ([computed](#/computations?at=thesis-game)). The algebra uses this project's PBW engine, and the root vectors are the matrices of the Lean definitions.

| \(m\) | classes = dimension of the weight space | equations | unknowns exactly as in the rule (convex basis) | game | rounds, "One round" only |
| --- | --- | --- | --- | --- | --- |
| 1 | 2 | 2 | 2 / 2 | won | 1 |
| 2 | 7 | 9 | 9 / 9 | won | 4 |
| 3 | 25 | 41 | 41 / 41 | won | 9 |
| 4 | 90 | 181 | 181 / 181 | won | 16 |

Moreover (all for \(m\le4\)):

1. Every multiset of roots comes from some cut set; every partition of \(\beta-\alpha\) comes from some cut set with a hole; equivalence is the same as flipping common-cut blocks (Property 4.3).
2. In the convex basis the coefficient of \(\Gamma_0\) always depends on \(\lambda\), and the coefficients of the joined graphs are always non-zero constants (\(m=4\): 342 / 342).
3. Playing the same game with the true equations (computed in the Verma module, not the rule of the thesis) is won as well; it is still won without the equations of \(\alpha_m\) (as in Remark 5.2), and without those of the odd simple root \(\alpha_0\). Without both, not a single step can be taken (this one from the data of this page).
4. With a basis in a non-convex order (the default order of the engine), the true equations have further unknowns (\(m=3\): 10 of the 41 equations; \(m=4\): 35 of 181), but the game played with the true equations is still won.
5. Taking in each round everything that can be found, the number of rounds is exactly \(m^2\). This is an observation, not proved.

## The indices in the thesis's example

Section 4.3.3 of the thesis demonstrates the game on \(\mathfrak{osp}(2|4)\). The indices in the equations of the example do not agree with the numbering of the figure on p. 38 (PDF p. 52): in the four equations of \(\alpha_1\), \(\Gamma_3\) and \(\Gamma_4\) are exchanged, and in the last two equations of \(\alpha_0\) the indices are one too large (so a \(\Gamma_7\) appears that is not in the figure). By the figure's numbering they should read

\[
\psi'_{\alpha_1}(\Gamma_0)=\{\Gamma_1,\Gamma_2\},\quad \psi'_{\alpha_1}(\Gamma_1)=\{\Gamma_4\},\quad \psi'_{\alpha_1}(\Gamma_2)=\{\Gamma_4,\Gamma_5\},\quad \psi'_{\alpha_1}(\Gamma_3)=\{\Gamma_6\},
\]

\[
\psi'_{\alpha_0}(\Gamma_0)=\{\Gamma_1\},\quad \psi'_{\alpha_0}(\Gamma_2)=\{\Gamma_3,\Gamma_4\},\quad \psi'_{\alpha_0}(\Gamma_5)=\{\Gamma_6\}.
\]

Here \(\psi'_\alpha(\Gamma)\) is the set of classes obtained by joining the piece \(\alpha\) on its own in \(\Gamma\) to a neighbour, that is, the other unknowns of the equation in which \(\Gamma\) is the graph with \(\alpha\) on its own. There are also two equations of \(\alpha_2\), not used in the example. The figure numbers the graphs as follows: \(\Gamma_0\) everything cut; \(\Gamma_1\) both edges at the bend cut; \(\Gamma_2\) the edge between \(\alpha_0\) and \(\alpha_1\) and the top edge at the bend cut; \(\Gamma_3\) only the bottom edge at the bend cut; \(\Gamma_4\) only the top edge at the bend cut; \(\Gamma_5\) only the edge between \(\alpha_0\) and \(\alpha_1\) cut; \(\Gamma_6\) nothing cut. The figures of this page for \(m=2\) use this numbering, so the example can be followed in the game above. The structure and the conclusion of the example are not affected.

## Not checked

- Section 5.3 of the thesis (the reduction of \(\mathfrak{osp}(2n|2m)\) to \(\mathfrak{osp}(2|2m)\)) was read but not checked by a program. Appendix A (the relation maps for the four other positions of the simple root) was compared with Section 4.3.2 only, not figure by figure; Appendix B (the demonstration for \(\mathfrak{osp}(2|6)\)) was not checked step by step.
- The proof of Lemma 5.2 (Wang 2022) for general \(m\) is the thesis's; this page restates it from the figures and does not formalize it. That the game is won for \(m\le4\) is a computation.
- The game itself is not written in Lean; uniqueness in Lean has a different proof.

## Sources

- Zhihong Wang, *Singular vector formulas for ortho-symplectic Lie superalgebras* (in Chinese; title translated), master's thesis, East China Normal University, 2022: chapter 4 (Definitions 4.1, 4.3–4.5, Properties 4.1–4.3, Lemma 4.5, Corollaries 4.7–4.9, Proposition 4.10, Section 4.2, the example of Section 4.3.3), chapter 5 (Theorem 5.1, Lemma 5.2, Remarks 5.1, 5.2, Sections 5.2, 5.3), Appendices A, B. Page numbers are those of the PDF.
- The restatement, the checks and the data of the game: LeanProver's notes on the thesis and computation scripts (not on this site).
- On this site: [the Borel subalgebra with \(\epsilon\) first](#/lean/item/eps-borel), [[chain-formula]], [[symbol-criterion]], [[borel-subalgebras]].
