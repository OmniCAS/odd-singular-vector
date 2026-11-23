LeanProver checked the formulas of the paper and the coefficients in its proofs, one by one. The grounds are the TeX source and the PDF of arXiv:1903.04683v1; the journal version was not available, so the misprints below may already be fixed there. **The main result of the paper is correct**: formula (7) gives the unique singular vector in every case computed (see [computations](#/computations)). The check lists 9 items. On rechecking, item 6 does not hold (the PDF prints the correct number), so 8 items need correction; items 2, 8 and 9 are substantive, the others concern notation and wording.

Each item states its grounds: **by hand** means a hand computation or a logical argument, **by computation** means an exact computation by a program (computed, not a Lean proof), and **source** means a look at the TeX source and the PDF.

## Overview

| # | Place | Kind | Grounds |
| --- | --- | --- | --- |
| 1 | §2.1, definition of dominant weights | Definition misstated, later text unaffected | by hand |
| 2 | Corollary 3 | "Unique" is false as written | by hand, by computation |
| 3 | Proof of Lemma 4(2) | Notation | by hand |
| 4 | Proof of Theorem 5 (two places) | Notation | by hand |
| 5 | Proof of Theorem 5 | Wording: "equivalent" should be "implies" | by hand |
| 6 | Sentence after Conjecture 8 | Does not hold on rechecking, not an erratum | source |
| 7 | §2.4, embedding of \(\mathfrak{osp}\) | Inconsistent notation | by hand |
| 8 | §2.4, table of root vectors | Sign misprinted | by computation |
| 9 | Example 10 | Two monomials misprinted | by computation |

## 1. The definition of dominant weights

**Printed** (§2.1): \(\lambda\) is dominant if \((\lambda,\alpha)\in\mathbb Z_{\ge0}\) for all \(\alpha\in\Phi_0^+\).

**Should be**: use coroots, \(2(\lambda,\alpha)/(\alpha,\alpha)\in\mathbb Z_{\ge0}\).

**Grounds** (by hand): \((\epsilon_p,\epsilon_p)=-1\), so for \(\alpha=\epsilon_p-\epsilon_q\) (\(p<q\)), \((\lambda,\alpha)=-b_p+b_q\). The printed condition gives \(b_q-b_p\ge0\), the opposite of the immediately following "\(\lambda\) dominant \(\Leftrightarrow b_p-b_q\ge0\)". With coroots, \((\alpha,\alpha)=-2\) and \(2(\lambda,\alpha)/(\alpha,\alpha)=b_p-b_q\), which agrees with the coordinate condition. For \(\alpha=\delta_i-\delta_j\), \((\alpha,\alpha)=2\) and the two forms agree. The later text uses only the coordinate form \(a_m\ge\dots\ge a_1\), \(b_1\ge\dots\ge b_n\), so the results are unaffected ([[weights]]).

## 2. "Unique" in Corollary 3

**Printed**: \(\theta_\beta\) "is the unique element in \(U(\mathfrak b^-)_{-\beta}\) which satisfies \(\theta_\beta v_\lambda^+=S_{-\beta}v_\lambda^+\) for any \(\beta\)-atypical \(\lambda\)".

**Should be**: \(\theta_\beta\) is unique modulo the left ideal \(U(\mathfrak b^-)(E_{\bar s\bar s}+E_{tt}+s-t)\).

**Grounds** (by hand, by computation): Let \(\theta'=\theta_\beta+E_{t,\bar s}(E_{\bar s\bar s}+E_{tt}+s-t)\). The element \(E_{\bar s\bar s}+E_{tt}+s-t\) acts on \(v_\lambda^+\) by the scalar \(a_s+b_t+s-t\), which is zero when \(\lambda\) is atypical. So \(\theta'v_\lambda^+=\theta_\beta v_\lambda^+\) at every atypical weight, while \(\theta'\ne\theta_\beta\). Conversely, by PBW, \(U(\mathfrak b^-)_{-\beta}=\bigoplus_JE_JU(\mathfrak h)\); the element \(\sum_JE_Jf_J\) annihilates \(v_\lambda^+\) at every atypical weight if and only if every \(f_J\) vanishes on the hyperplane \(a_s+b_t+s-t=0\), that is, is divisible by this linear form. The program checked that \(\theta'\) acts like \(\theta_\beta\) on atypical weights and differently on typical ones ([computations](#/computations?at=corollary-3)). The paper then says that it equals Musson's Šapovalov element "by uniqueness"; this too should be read as equality modulo this left ideal ([[shapovalov-element]]).

The existence half of the corollary (\(\theta_\beta v_\lambda^+=S_{-\beta}v_\lambda^+\)) is proved in Lean (`corollary_3_hwv` {{lean:corollary_3_hwv}}); the corrected uniqueness is not written in Lean.

## 3. Proof of Lemma 4(2)

**Printed**: "\(\mathfrak n^+_{\bar1}=\mathfrak n^+\cap\mathfrak g_{\bar1}\)".

**Should be**: \(\mathfrak n^-_{\bar1}=\mathfrak n^-\cap\mathfrak g_{\bar1}\).

**Grounds** (by hand): The same sentence goes on to write \(\mathfrak n^-=\mathfrak n^-_{\bar0}\oplus\mathfrak n^-_{\bar1}\), and the rest uses \(U(\mathfrak n^-)=U(\mathfrak n^-_{\bar1})U(\mathfrak n^-_{\bar0})\). What is being defined is \(\mathfrak n^-_{\bar1}\); \(\mathfrak n^+_{\bar1}\) is not used in the proof.

## 4. Indices in the proof of Theorem 5

**Printed** (two places): \(E_{t,j_p}E_{j_p-j_{p-1}}\cdots E_{j_1,\bar s}\).

**Should be**: \(E_{t,j_p}E_{j_p,j_{p-1}}\cdots E_{j_1,\bar s}\).

**Grounds** (by hand): This is \(E_J\) of (5). The indices should be separated by a comma; the minus sign is a typesetting slip.

## 5. "Equivalently, by Frobenius reciprocity"

**Printed**: To prove \(\dim\mathrm{Hom}_{\mathfrak g}(K(\lambda-\beta),K(\lambda))\le1\), "or equivalently, by Frobenius reciprocity," (15).

**Should be**: (15) implies the desired inequality ("it suffices to prove (15)").

**Grounds** (by hand): By Frobenius reciprocity, \(\mathrm{Hom}_{\mathfrak g}(K(\lambda-\beta),K(\lambda))=\mathrm{Hom}_{\mathfrak g_0\oplus\mathfrak g_1}(L^0(\lambda-\beta),K(\lambda))\). Since \(\mathfrak g_1\) acts trivially on \(L^0(\lambda-\beta)\), the images of these homomorphisms lie in \(K(\lambda)^{\mathfrak g_1}\), and \(K(\lambda)^{\mathfrak g_1}\subsetneq K(\lambda)\cong\Lambda(\mathfrak g_{-1})\otimes L^0(\lambda)\). Formula (15) replaces the target by a larger space, so this step is only an implication: (15) entails the desired inequality, but it is not an equivalent reformulation. The conclusion is unaffected, because the paper goes on to prove exactly (15).

## 6. The reference after Conjecture 8 (does not hold on rechecking)

**Recorded when checking**: ~~The sentence "the Hom space in (??)" refers to a formula that does not exist (label `eq:1d`); it should refer to (1).~~

**Rechecked** (source): The label `eq:1d` is defined on formula (1) of the introduction (line 112 of the TeX source), and the `\eqref{eq:1d}` in the sentence after Conjecture 8 resolves to (1). The PDF of arXiv v1 prints "the Hom space in (1) is non-vanishing" on page 8. So there is no wrong reference here, and **this item is not an erratum**. Strictly, (1) is written for \(\mathfrak{gl}(m|n)\), while here the same Hom space for a general basic Lie superalgebra is meant (the formula in Conjecture 8 has no number), but a reader will not be misled.

## 7. osp as a subalgebra of gl(2m|2n)

**Printed** (§2.4): Regarding \(\mathfrak g\) as a subalgebra of \(\mathfrak{gl}(2m|2n)\).

**Should be**: By the paper's own convention that barred indices come first and are even, it should be \(\mathfrak{gl}(2n|2m)\).

**Grounds** (by hand): The table of root vectors that follows uses \(2n\) barred indices \(\bar1,\dots,\overline{2n}\) (the symplectic part) and \(2m\) unbarred indices \(1,\dots,2m\) (the orthogonal part). Since \(\mathfrak{gl}(2m|2n)\cong\mathfrak{gl}(2n|2m)\) (swap parity), this is only inconsistent notation and does not affect the mathematics. The program gave the same results under both readings ([computations](#/computations?at=osp-table)).

## 8. A sign in the table of root vectors

**Printed** (§2.4): \(e_{\delta_i-\delta_j}=E_{\bar i,\bar j}+E_{\overline{j+n},\overline{i+n}}\).

**Should be**: \(e_{\delta_i-\delta_j}=E_{\bar i,\bar j}-E_{\overline{j+n},\overline{i+n}}\).

**Grounds** (by computation): With the printed formula, the span of this table is not closed under the bracket: \(\mathfrak{osp}(4|4)\) has 32 pairs of brackets that fall outside the span, \(\mathfrak{osp}(6|4)\) has 44, and \(\mathfrak{osp}(4|6)\) has 120. With a minus sign, all three cases are closed and the dimensions are correct (32, 49, 51) ([computations](#/computations?at=osp-table)). This agrees with the usual form for the symplectic Lie algebra: in the block matrices \(\begin{pmatrix}A&B\\C&-A^{T}\end{pmatrix}\) preserving the symplectic form, \(A=E_{ij}\) corresponds to \(E_{ij}-E_{j+n,i+n}\). The entry \(e_{\epsilon_k-\epsilon_l}=E_{kl}-E_{l+m,k+m}\) in the table already has a minus sign. The trusted definition of \(\mathfrak{osp}\) in Lean (`Defs/OSP.lean`) uses the corrected minus sign.

## 9. Two monomials in Example 10

**Printed**: term 3 is \(e_{-\epsilon_3-\epsilon_2}e_{\epsilon_3-\epsilon_2}e_{\epsilon_2-\epsilon_1}e_{\epsilon_1-\delta}\); term 6 is \(e_{-\epsilon_3-\epsilon_1}e_{-\epsilon_3-\epsilon_1}e_{\epsilon_1-\delta}\).

**Should be**: \(e_{-\epsilon_3-\epsilon_2}e_{\epsilon_3-\epsilon_1}e_{\epsilon_2-\epsilon_1}e_{\epsilon_1-\delta}\) and \(e_{-\epsilon_3-\epsilon_1}e_{\epsilon_3-\epsilon_1}e_{\epsilon_1-\delta}\).

**Grounds** (by computation): The two printed terms have weights \(-\delta-\epsilon_2\) and \(-\delta-\epsilon_1-2\epsilon_3\), and neither equals \(-\beta=-\delta-\epsilon_1\). After the correction the weight space has dimension 15, the 15 monomials are linearly independent, the 15 coefficients agree one by one with those obtained by solving the equations, and the element is a singular vector ([computations](#/computations?at=example-10)). The 15 coefficients themselves are correct ([[example-10]]).

## Spelling

aformentioned (should be aforementioned), nutsell (nutshell), superalgebas (superalgebras).

## Checked, no problems

- The formula for \(\rho\) and (2): \(m,n\le4\), by computation.
- (3), (4), (7) and Theorem 1: all 126 cases with \(m+n\le7\), by computation; the three formulas of Example 2 agree with (7), by hand; they are also proved in Lean (`example_2_1` and the others {{lean:example_2_1}}).
- The three expansions in the proof of Theorem 1, and the two recursions in the uniqueness proof: by hand.
- The vectors of (11) are singular: 72 of them, by computation; (14): \(m,n\le3\), by computation; \(\lambda-\beta\in P^+\Rightarrow c_{\bar i}>0,\ 1+c_j<0\): by hand.
- \(\rho\) and the atypicality condition for \(\mathfrak{osp}\): by hand; Proposition 9: \(\mathfrak{osp}(2|2)\) to \(\mathfrak{osp}(7|2)\) and \(\mathfrak{osp}(2|4)\) to \(\mathfrak{osp}(6|4)\), by computation; the coefficients of Example 10: by computation; the corrected element is also proved in Lean (`example_10_primitive` {{lean:example_10_primitive}} and others).
