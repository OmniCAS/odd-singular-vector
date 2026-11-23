## Statement

This section gives an **explicit formula** for the odd singular vectors of \(\mathfrak{osp}\), certified in Lean. The formula is not in the paper: LeanProver derived it from a product of Casimir elements while formalizing [[conjecture-8]]; its \(\mathfrak g_0\) part is classical (see “Literature” below). For \(\mathfrak{osp}(2m+1|2n)\) and \(\mathfrak{osp}(2m|2n)\) (the Borel subalgebra of §2.4 of the paper, \(\delta\) first) it is one and the same expression for three kinds of odd positive roots: \(\beta=\delta_s+\epsilon_t\), \(\delta_s-\epsilon_t\) and \(\delta_s\). The root \(\delta_s\) exists only in \(\mathfrak{osp}(2m+1|2n)\), and it is not isotropic.

**Basis and root vectors.** Name the basis vectors of the natural representation \(V\) by their weights: \(\delta_i\), \(\epsilon_k\), and \(\bar\delta_i\), \(\bar\epsilon_k\) of the opposite weights; \(\mathfrak{osp}(2m+1|2n)\) also has the vector \((0)\) of weight \(0\). Order them as

\[
\delta_n<\dots<\delta_1<\epsilon_1<\dots<\epsilon_m<(0)<\bar\epsilon_m<\dots<\bar\epsilon_1<\bar\delta_1<\dots<\bar\delta_n .
\]

For two basis vectors \(x,y\), \(F_{x,y}\in\mathfrak{osp}\) is the element with matrix \(E_{x,y}-\theta_{x,y}E_{\bar y,\bar x}\) (\(\theta_{x,y}=\pm1\) is fixed by the bilinear form; each \(F_{x,y}\) is written in the generators of [[osp]] in the [trusted definitions](#/lean/item/def-osp-chain)). It has weight \(\mathrm{wt}(x)-\mathrm{wt}(y)\), and it is a positive root vector when \(x\) comes before \(y\), a negative one when \(x\) comes after \(y\). For \(x\) in the \(\epsilon\) block, \(F_{x,\bar x}=0\).

**Starting point and the two chains.** Choose the starting vector \(i_0\): \(i_0=\bar\epsilon_t\) for \(\beta=\delta_s+\epsilon_t\), \(i_0=\epsilon_t\) for \(\beta=\delta_s-\epsilon_t\), \(i_0=(0)\) for \(\beta=\delta_s\). Then \(F_{i_0,\delta_s}\) is the root vector of \(-\beta\). Let

- \(R\) be the basis vectors of the \(\epsilon\) block (\(\epsilon_1,\dots,\epsilon_m,(0),\bar\epsilon_m,\dots,\bar\epsilon_1\)) that come before \(i_0\);
- \(C=\{\delta_{s-1},\dots,\delta_1\}\) be the \(\delta\)'s that come after \(\delta_s\).

**Linear forms.** Write \(\lambda=(a_n,\dots,a_1\mid b_1,\dots,b_m)\) and \(l_k=b_k+\rho_k\), where \(\rho_k=m-k\) (\(\mathfrak{osp}(2m|2n)\)) or \(m-k+\tfrac12\) (\(\mathfrak{osp}(2m+1|2n)\)) is the \(\epsilon\) coordinate of \(\rho\). Put \(\ell(\epsilon_k)=l_k\), \(\ell(\bar\epsilon_k)=-l_k\), \(\ell((0))=-\tfrac12\), and

\[
A(x)=\ell(i_0)-\ell(x)\quad(x\in R),\qquad B(\delta_j)=a_s-a_j+(s-j)\quad(\delta_j\in C).
\]

Equivalently \(A(x)=\tfrac12\big(|l+\mathrm{wt}(i_0)|^2-|l+\mathrm{wt}(x)|^2\big)\), where \(|\cdot|\) is the standard norm on the \(\epsilon\) coordinates. For example, for \(\beta=\delta_s+\epsilon_t\):

| \(x\) | \(\epsilon_t\) | \(\epsilon_k\) (\(k\ne t\)) | \((0)\) | \(\bar\epsilon_k\) (\(k>t\)) |
| --- | --- | --- | --- | --- |
| \(A(x)\) | \(-2l_t\) | \(-(l_t+l_k)\) | \(\tfrac12-l_t\) | \(l_k-l_t\) |

**The formula.** For \(I\subseteq R\), list \(I\) backwards in the order, \(I=\{x_1>x_2>\dots>x_a\}\), and put \(x_0=i_0\); for \(J\subseteq C\) write \(J=\{k_1<\dots<k_b\}\) and put \(k_0=\delta_s\). Let

\[
W=\sum_{I\subseteq R}\ \sum_{J\subseteq C}\ \prod_{x\in R\setminus I}A(x)\prod_{k\in C\setminus J}B(k)\cdot F_{x_0,x_1}\cdots F_{x_{a-1},x_a}\cdot F_{k_1,k_0}\cdots F_{k_b,k_{b-1}}\cdot F_{x_a,k_b}.
\]

Each term is a product of three pieces: a chain in the \(\epsilon\) block going back from \(i_0\), a chain in the \(\delta\) block going forward from \(\delta_s\), and one odd root vector joining the ends of the two chains. The coefficient is the product of the linear forms at the positions the chains skip.

**Theorem** (proved in Lean, certified by comparator). For the three kinds of roots above and every weight \(\lambda\):

1. **Weight and annihilation.** \(Wv_\lambda^+\) has weight \(\lambda-\beta\); if \(2(\lambda+\rho,\beta)=(\beta,\beta)\), it is annihilated by \(\mathfrak n^+\).
2. **Where it vanishes.** For \(\delta_s-\epsilon_t\), for \(\delta_s\), and for \(\delta_s+\epsilon_t\) in \(\mathfrak{osp}(2m+1|2n)\), \(Wv_\lambda^+\ne0\) for every \(\lambda\). For \(\delta_s+\epsilon_t\) in \(\mathfrak{osp}(2m|2n)\), \(Wv_\lambda^+=0\) if and only if \(l_t=0\).
3. **Spanning.** If \(2(\lambda+\rho,\beta)=(\beta,\beta)\) and \(Wv_\lambda^+\ne0\), every vector of \(M(\lambda)\) of weight \(\lambda-\beta\) annihilated by \(\mathfrak n^+\) is a multiple of \(Wv_\lambda^+\).
4. **The derivative at \(l_t=0\).** For \(\delta_s+\epsilon_t\) in \(\mathfrak{osp}(2m|2n)\): along the line \(\lambda+\tau\beta\) (which stays in the hyperplane), \(A(x)\) becomes \(A(x)+\tau A'(x)\) with \(A'(\epsilon_t)=-2\) and \(A'(x)=-1\) otherwise, and \(B(k)\) becomes \(B(k)+\tau\). Replacing the coefficient of each term of \(W\) by its derivative in \(\tau\) at \(0\) gives \(W'\) (Lean proves that \(W'\) is indeed the linear term of \(W(\lambda+\tau\beta)\)). \(W'v_\lambda^+\) is non-zero for every \(\lambda\); if \(\lambda\) is atypical and \(l_t=0\), it is a singular vector of weight \(\lambda-\beta\), and it spans.

So at every weight of the hyperplane there is an explicit spanning singular vector: \(Wv_\lambda^+\) in general, replaced by \(W'v_\lambda^+\) only for \(\delta_s+\epsilon_t\) in \(\mathfrak{osp}(2m|2n)\) on \(l_t=0\). The roots \(\beta=\delta_s\pm\epsilon_t\) are isotropic, \((\beta,\beta)=0\), and the condition is the atypicality condition \((\lambda+\rho,\beta)=0\); for \(\beta=\delta_s\) the condition is \(a_s+s-m-1=0\), and then also \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\) (including \(m=0\), that is \(\mathfrak{osp}(1|2n)\)). Where \(l_t\ne0\), \(W'v_\lambda^+\) is in general not a singular vector; there \(Wv_\lambda^+\) itself is used.

## Example

\(\mathfrak{osp}(3|2)\) (\(m=n=1\)), \(\beta=\delta_1+\epsilon_1\), \(\lambda=(a\mid b_1)\). The atypicality condition is \(a=b_1+1\). Here \(i_0=\bar\epsilon_1\), \(R=\{\epsilon_1,(0)\}\), \(C=\varnothing\), \(l_1=b_1+\tfrac12\), \(A(\epsilon_1)=-2l_1\), \(A((0))=\tfrac12-l_1\). Of the four subsets \(I\), the term of \(I=\{\epsilon_1\}\) contains \(F_{\bar\epsilon_1,\epsilon_1}=0\), so

\[
W=F_{\bar\epsilon_1,(0)}F_{(0),\epsilon_1}F_{\epsilon_1,\delta_1}-2l_1\,F_{\bar\epsilon_1,(0)}F_{(0),\delta_1}+l_1(2l_1-1)\,F_{\bar\epsilon_1,\delta_1}.
\]

The first term is the product of three simple root vectors; the last is \(f_\beta=F_{\bar\epsilon_1,\delta_1}\) itself. This is a case of \(\mathfrak{osp}(2m+1|2n)\), so \(Wv_\lambda^+\) is non-zero for every \(\lambda\), and on \(a=b_1+1\) it is the unique singular vector. This hand expansion agrees with a literal transcription of the Lean definition at 12 random weights (computed).

The root \(\delta_1+\epsilon_1\) of \(\mathfrak{osp}(6|2)\) is [[example-10]]: \(R\) has 5 basis vectors, \(W\) is a sum over \(2^5\) subsets, and the terms containing some \(F_{x,\bar x}\) are zero. The coefficient of the \(f_\beta\) term is \(\prod_{x\in R}A(x)=-2l_1\,(l_1+l_2)(l_1+l_3)(l_1-l_2)(l_1-l_3)\); with \(l_1=b_1+2\), \(l_2=b_2+1\), \(l_3=b_3\), after removing \(-2l_1\) this is exactly the coefficient \((b_1-b_2+1)(b_1+b_2+3)(b_1-b_3+2)(b_1+b_3+2)\) of the 15th term of Example 10. This is a case of \(\mathfrak{osp}(2m|2n)\): \(Wv_\lambda^+\) vanishes exactly on \(l_1=b_1+2=0\), where the singular vector is given by \(W'v_\lambda^+\); on the rest of the hyperplane \(Wv_\lambda^+\) spans the singular vectors, and Lean proves that the chain-sum vector is exactly \(-2(b_1+2)=-2l_1\) times the corrected element of Example 10, for every \(\lambda\) (`example_10_chain` {{lean:example_10_chain}}). Why \(-2l_1\) is removed is explained under “The leading coefficient” below.

## Intuition

Grade by the \(\delta\) degree: \(\mathfrak g_0=\mathfrak{gl}(n)\oplus\mathfrak{so}\) is even, and the vectors of weight \(\lambda-\beta\) all lie in \(\mathfrak g_{-1}\otimes M_0(\lambda)\) (\(M_0\) is the Verma module of \(\mathfrak g_0\)). The two Casimir elements \(\Omega_{\mathfrak{so}}\), \(\Omega_{\mathfrak{gl}}\) are triangular on the \(F_{x,k}v_\lambda^+\): applying one of them only adds terms in which a chain is one step longer. The product \(\prod_{x\in R}(\Omega_{\mathfrak{so}}-c_x)\prod_{k\in C}(\Omega_{\mathfrak{gl}}-c_k)\) pushes \(f_\beta v_\lambda^+\) into a joint eigenspace of the two Casimir elements, and expanding it gives the chain sum; the differences of scalars \(c_{i_0}-c_x\), \(c_{\delta_s}-c_k\) simplify to multiples of \(A(x)\), \(B(k)\). The product is annihilated by the positive part of \(\mathfrak g_0\) for every \(\lambda\); on the hyperplane, the Casimir element of \(\mathfrak{osp}\) shows that the odd positive root vectors annihilate it too.

The Lean proof of existence in [[conjecture-8]] uses the same product. There it is only shown to be annihilated by \(\mathfrak n^+\), and a limit along a line is taken where it vanishes; the chain-sum formula expands the product explicitly.

## Relation to the formulas of the paper

- **\(\delta_s-\epsilon_t\).** Here \(R=\{\epsilon_1,\dots,\epsilon_{t-1}\}\) and \(A(\epsilon_k)=l_t-l_k=b_t-b_k-(t-k)\), which is the \(c_k\) of formula (7) at the \(\epsilon\) positions. At the \(\delta\) positions, however, \(B(k)\) differs from the paper's \(c_k\) by \(1\), and the paper writes the chain of \(\mathfrak{gl}(n)\) to the right of the odd root vector, here it is on the left; so \(W\) and the \(S_{-\beta}\) of [[proposition-9]] are not the same expression term by term. But on the hyperplane \(Wv_\lambda^+\) never vanishes and spans the singular vectors (certified in Lean), so the two give the same line. The term-by-term conversion has not been done.
- **\(\delta_s+\epsilon_t\).** The paper gives only one example, [[example-10]], and says that the formula does not generalize easily. Written in PBW monomials, the coefficients are indeed not all products of linear factors (the coefficient of the 5th term of Example 10 is an irreducible quadratic). The chain sum is written differently: products of root vectors along chains are not PBW monomials, and in this form the coefficients are products of linear forms. Expanding in PBW monomials, each PBW coefficient is an integer combination of such products, and in general no longer a product.

## Not written in Lean

The following have a proof on paper (a proof draft by LeanProver, refereed by another model instance, not checked by a human) and are not written in Lean:

- **The leading coefficient.** Let \(c_0\) be the coefficient in \(W\) of the PBW monomial with the most letters (the product of the simple root vectors). Then \(c_0=\pm1\), with one exception: for \(\mathfrak{osp}(2m|2n)\) and \(\beta=\delta_s+\epsilon_t\), \(c_0=\pm2l_t\). The \(-2l_1\) removed in Example 10 is this \(c_0\) (up to sign). (That the vector divided by \(2l_t\) is a polynomial family that vanishes nowhere is certified; see the Lean items below.)
- **The \(f_\beta\) term.** Order the PBW monomials with the odd letter rightmost (the order of the SageMath experiments and cases). Every non-empty chain lies in \(U(\mathfrak n_0^-)F_{x_a,k_b}v_\lambda^+\), so \(f_\beta v_\lambda^+\) comes only from the empty chains, with coefficient \(\prod_RA\prod_CB\) in \(W\). Divided by \(c_0\), this is the product of [guess C1](#/exp/fbeta-coefficient) (up to a constant). In another PBW order this coefficient changes.

## Evidence and scope

- Lean, the Borel subalgebra with \(\delta\) first, 26 statements in all, for \(\mathfrak{osp}(2M+1|2N)\) and \(\mathfrak{osp}(2M|2N)\) and all \(M,N\):
  - weight, annihilation, and “no \(A\), \(B\) vanishes \(\Rightarrow\) non-zero”: `chain_plus_weight` {{lean:chain_plus_weight}}, `chain_plus_primitive` {{lean:chain_plus_primitive}}, `chain_plus_singular` {{lean:chain_plus_singular}}, `chain_minus_weight` {{lean:chain_minus_weight}}, `chain_minus_primitive` {{lean:chain_minus_primitive}}, `chain_minus_singular` {{lean:chain_minus_singular}}, `chain_zero_weight` {{lean:chain_zero_weight}}, `chain_zero_primitive` {{lean:chain_zero_primitive}}, `chain_zero_singular` {{lean:chain_zero_singular}} (the four steps of the proof are in the [formalization item](#/lean/item/chain-formula));
  - where it vanishes: `chain_plus_ne_zero_odd` {{lean:chain_plus_ne_zero_odd}}, `chain_plus_eq_zero_iff_even` {{lean:chain_plus_eq_zero_iff_even}}, `chain_minus_ne_zero` {{lean:chain_minus_ne_zero}}, `chain_zero_ne_zero` {{lean:chain_zero_ne_zero}} (the proof takes the leading term in the model, see the [formalization item](#/lean/item/chain-zero));
  - spanning: `chain_plus_unique` {{lean:chain_plus_unique}}, `chain_minus_unique` {{lean:chain_minus_unique}}, `chain_zero_unique` {{lean:chain_zero_unique}}, and Hom for \(\delta_s\): `hom_delta` {{lean:hom_delta}}; with \(m=0\) included, `chain_zero_unique_all` {{lean:chain_zero_unique_all}} and `hom_delta_all` {{lean:hom_delta_all}} ([formalization item](#/lean/item/chain-unique));
  - the derivative at \(l_t=0\): `dchain_plus_derivative` {{lean:dchain_plus_derivative}}, `dchain_plus_ne_zero` {{lean:dchain_plus_ne_zero}}, `dchain_plus_weight` {{lean:dchain_plus_weight}}, `dchain_plus_primitive` {{lean:dchain_plus_primitive}}, `dchain_plus_singular` {{lean:dchain_plus_singular}}, `dchain_plus_unique` {{lean:dchain_plus_unique}} ([formalization item](#/lean/item/chain-deriv));
  - division by \(2l_t\): for \(\delta_s+\epsilon_t\) in \(\mathfrak{osp}(2M|2N)\) the chain-sum vector is \(2l_t\,v(\lambda)\), where \(v(\lambda)\) has coefficients polynomial in \(\lambda\), is non-zero for every \(\lambda\), and on \(l_t=0\) is half the derivative: `chain_plus_div_even` {{lean:chain_plus_div_even}} ([formalization item](#/lean/item/chain-div)). So \(v(\lambda)\) is a spanning singular vector at every \(\beta\)-atypical weight.
- Lean, Example 10 (\(\mathfrak{osp}(6|2)\), \(\delta_1+\epsilon_1\), with two monomials corrected), 5 more statements: for every \(\lambda\) the chain-sum vector is \(-2(b_1+2)\) times it, `example_10_chain` {{lean:example_10_chain}} ([formalization item](#/lean/item/ex-10)).
- Lean, the Borel subalgebra with \(\epsilon\) first (\(\mathfrak{osp}(2M|2N)\), \(M,N\ge1\), \(\beta=\epsilon_p\pm\delta_q\); for \(M=1\) this is the distinguished Borel subalgebra of \(C(N+1)\)), 14 more statements, with a second set of [trusted definitions](#/lean/item/def-osp-eps) (in those files \(\delta_q\) is the position \(q-1\), unlike the files above):
  - weight: `eps_plus_weight` {{lean:eps_plus_weight}}, `eps_minus_weight` {{lean:eps_minus_weight}}; annihilated by \(\mathfrak n^+\): `eps_plus_primitive` {{lean:eps_plus_primitive}}, `eps_minus_primitive` {{lean:eps_minus_primitive}}; nowhere zero: `eps_plus_ne_zero` {{lean:eps_plus_ne_zero}}, `eps_minus_ne_zero` {{lean:eps_minus_ne_zero}};
  - spanning and \(\mathrm{Hom}=\mathbb C\): `eps_plus_unique` {{lean:eps_plus_unique}}, `eps_minus_unique` {{lean:eps_minus_unique}}, `eps_plus_hom` {{lean:eps_plus_hom}}, `eps_minus_hom` {{lean:eps_minus_hom}}; zero off the hyperplane: `eps_plus_off` {{lean:eps_plus_off}}, `eps_minus_off` {{lean:eps_minus_off}}, `eps_hom_plus_off` {{lean:eps_hom_plus_off}}, `eps_hom_minus_off` {{lean:eps_hom_minus_off}} ([formalization item](#/lean/item/eps-borel));
  - for \(\beta=\epsilon_p-\delta_q\) this vector is term by term equal to formula (7) in the Levi subalgebra \(\mathfrak{gl}(m|n)\): this is computed (with a reason on paper), not written in Lean.
- The trusted definitions were checked by a program (not a proof): `Defs/OSPChain.lean` transcribed literally into Python; in 152 cases with \(N+M\le4\), the vector is annihilated by \(\mathfrak n^+\) on the hyperplane, has the right weight, and is proportional to the singular vector obtained by solving the linear system. The 15 cases where the vector is zero are all \(\mathfrak{osp}(2M|2N)\), \(\delta_s+\epsilon_t\), with \(l_t=0\).
- Worked examples (computed, not proved): six small cases written out step by step as \(W(\lambda)=\dots=c_0\,v\) and compared coefficient by coefficient with the singular vector SageMath solves for directly, including the 15 coefficients of Example 10; see [the worked examples](#/worked).

## Literature

The formula is not in the paper of Liu–Luo–Wang: after Proposition 9 the paper says that the formula does not generalize easily to \(\delta_s+\epsilon_t\), and at the end it leaves the general closed formula as a problem. But the \(\mathfrak g_0\) part of the formula is classical: the chain sum in the \(\epsilon\) block is the formula for the lowering operators of the Mickelsson–Zhelobenko algebras (formula (3.8) of Molev's survey [arXiv:math/0211289](https://arxiv.org/abs/math/0211289), one expression for types B, C, D), the \(\delta\) block is the analogous formula for \(\mathfrak{gl}\) (formulas (2.16)–(2.17) of the same survey), and the linear forms \(A\), \(B\) match the denominators there; the product of Casimir elements is the projection given by the characteristic identities (Proposition 2.16 of the same survey). So it should not be called a new formula.

A limited search found no general statement identifying this vector as the singular vector of \(\mathfrak{osp}\) for \(\delta_s+\epsilon_t\). The closest is Su–Zhang ([arXiv:0911.0735](https://arxiv.org/abs/0911.0735), generalised Verma modules of \(\mathfrak{osp}(k|2)\)): inside the proof of a lemma they write a vector of the same kind for \(\mathfrak{osp}(2m+1|2)\) and \(\delta+\epsilon_1\); its coefficients have not yet been matched with the ones here term by term.

For the non-isotropic roots \(\delta_s\) (\(\mathfrak{osp}(2m+1|2n)\), distinguished Borel) there is also Sale 2017 ([arXiv:1710.09966](https://arxiv.org/abs/1710.09966)): it already gives existence and an explicit formula for the singular vector, without settling whether the space of homomorphisms is one-dimensional. The one-dimensionality certified here (every \(m\ge0\)) is not there; the two formulas have not been compared term by term.

## Role in the paper

§2.4 of the paper gives a formula only for \(\delta_s-\epsilon_t\) (Proposition 9), for \(\delta_s+\epsilon_t\) only Example 10, and it leaves the general closed formula as a problem. The chain-sum formula writes the singular vectors for both kinds of roots of \(\mathfrak{osp}\) (and for \(\delta_s\)) in one way; for \(\delta_s+\epsilon_t\) it is the unique singular vector of Conjecture 8 (for \(\mathfrak{osp}(2m|2n)\) on \(l_t=0\), replaced by its derivative along \(\beta\)).

## Sources

- LeanProver's formalization: `lean/OddSingularVector/Defs/OSPChain.lean` (definitions), `ChainFormula.lean` and the other `Chain*` files in `lean/OddSingularVector/OSP/` (proofs).
- Molev, *Gelfand–Tsetlin bases for classical Lie algebras*, arXiv:math/0211289, (2.16)–(2.17), (3.8), Proposition 2.16.
- Su–Zhang, *Generalised Verma modules for the orthosymplectic Lie superalgebra osp(k|2)*, arXiv:0911.0735.
- Notation as in LLW 2019 §2.4.
