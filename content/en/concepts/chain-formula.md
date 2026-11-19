## Statement

The formula of this section is **not in the paper**. LeanProver found it while formalizing [[conjecture-8]]; it has not been compared with the literature. For \(\mathfrak{osp}(2m+1|2n)\) and \(\mathfrak{osp}(2m|2n)\) (the Borel subalgebra of §2.4 of the paper, \(\delta\) first) it is one and the same expression for three kinds of odd positive roots: \(\beta=\delta_s+\epsilon_t\), \(\delta_s-\epsilon_t\) and \(\delta_s\). The root \(\delta_s\) exists only in \(\mathfrak{osp}(2m+1|2n)\), and it is not isotropic.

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

1. \(Wv_\lambda^+\) has weight \(\lambda-\beta\);
2. if \(2(\lambda+\rho,\beta)=(\beta,\beta)\), then \(Wv_\lambda^+\) is annihilated by \(\mathfrak n^+\);
3. if moreover none of the \(A(x)\) (\(x\in R\)) and \(B(k)\) (\(k\in C\)) vanishes at \(\lambda\), then \(Wv_\lambda^+\ne0\), so it is a singular vector of weight \(\lambda-\beta\).

The roots \(\beta=\delta_s\pm\epsilon_t\) are isotropic, \((\beta,\beta)=0\), and condition 2 is the atypicality condition \((\lambda+\rho,\beta)=0\); for \(\beta=\delta_s\) the condition is \(a_s+s-m-1=0\). Condition 3 holds on a non-empty Zariski open subset of the hyperplane.

## Example

\(\mathfrak{osp}(3|2)\) (\(m=n=1\)), \(\beta=\delta_1+\epsilon_1\), \(\lambda=(a\mid b_1)\). The atypicality condition is \(a=b_1+1\). Here \(i_0=\bar\epsilon_1\), \(R=\{\epsilon_1,(0)\}\), \(C=\varnothing\), \(l_1=b_1+\tfrac12\), \(A(\epsilon_1)=-2l_1\), \(A((0))=\tfrac12-l_1\). Of the four subsets \(I\), the term of \(I=\{\epsilon_1\}\) contains \(F_{\bar\epsilon_1,\epsilon_1}=0\), so

\[
W=F_{\bar\epsilon_1,(0)}F_{(0),\epsilon_1}F_{\epsilon_1,\delta_1}-2l_1\,F_{\bar\epsilon_1,(0)}F_{(0),\delta_1}+l_1(2l_1-1)\,F_{\bar\epsilon_1,\delta_1}.
\]

The first term is the product of three simple root vectors; the last is \(f_\beta=F_{\bar\epsilon_1,\delta_1}\) itself. This hand expansion agrees with a literal transcription of the Lean definition at 12 random weights (computed).

The root \(\delta_1+\epsilon_1\) of \(\mathfrak{osp}(6|2)\) is [[example-10]]: \(R\) has 5 basis vectors, \(W\) is a sum over \(2^5\) subsets, and the terms containing some \(F_{x,\bar x}\) are zero. The coefficient of the \(f_\beta\) term is \(\prod_{x\in R}A(x)=-2l_1\,(l_1+l_2)(l_1+l_3)(l_1-l_2)(l_1-l_3)\); with \(l_1=b_1+2\), \(l_2=b_2+1\), \(l_3=b_3\), after removing \(-2l_1\) this is exactly the coefficient \((b_1-b_2+1)(b_1+b_2+3)(b_1-b_3+2)(b_1+b_3+2)\) of the 15th term of Example 10. Why \(-2l_1\) is removed is explained under “Not written in Lean” below.

## Intuition

Grade by the \(\delta\) degree: \(\mathfrak g_0=\mathfrak{gl}(n)\oplus\mathfrak{so}\) is even, and the vectors of weight \(\lambda-\beta\) all lie in \(\mathfrak g_{-1}\otimes M_0(\lambda)\) (\(M_0\) is the Verma module of \(\mathfrak g_0\)). The two Casimir elements \(\Omega_{\mathfrak{so}}\), \(\Omega_{\mathfrak{gl}}\) are triangular on the \(F_{x,k}v_\lambda^+\): applying one of them only adds terms in which a chain is one step longer. The product \(\prod_{x\in R}(\Omega_{\mathfrak{so}}-c_x)\prod_{k\in C}(\Omega_{\mathfrak{gl}}-c_k)\) pushes \(f_\beta v_\lambda^+\) into a joint eigenspace of the two Casimir elements, and expanding it gives the chain sum; the differences of scalars \(c_{i_0}-c_x\), \(c_{\delta_s}-c_k\) simplify to multiples of \(A(x)\), \(B(k)\). The product is annihilated by the positive part of \(\mathfrak g_0\) for every \(\lambda\); on the hyperplane, the Casimir element of \(\mathfrak{osp}\) shows that the odd positive root vectors annihilate it too.

The Lean proof of existence in [[conjecture-8]] uses the same product. There it is only shown to be annihilated by \(\mathfrak n^+\), and a limit along a line is taken where it vanishes; the chain-sum formula expands the product explicitly.

## Relation to the formulas of the paper

- **\(\delta_s-\epsilon_t\).** Here \(R=\{\epsilon_1,\dots,\epsilon_{t-1}\}\) and \(A(\epsilon_k)=l_t-l_k=b_t-b_k-(t-k)\), which is the \(c_k\) of formula (7) at the \(\epsilon\) positions. At the \(\delta\) positions, however, \(B(k)\) differs from the paper's \(c_k\) by \(1\), and the paper writes the chain of \(\mathfrak{gl}(n)\) to the right of the odd root vector, here it is on the left; so \(W\) and the \(S_{-\beta}\) of [[proposition-9]] are not the same expression term by term. Both give singular vectors, so by the uniqueness in Proposition 9 (certified in Lean) the two vectors are proportional wherever \(Wv_\lambda^+\ne0\). The term-by-term conversion has not been done.
- **\(\delta_s+\epsilon_t\).** The paper gives only one example, [[example-10]], and says that the formula does not generalize easily. Written in PBW monomials, the coefficients are indeed not all products of linear factors (the coefficient of the 5th term of Example 10 is an irreducible quadratic). The chain sum is written differently: products of root vectors along chains are not PBW monomials, and in this form the coefficients are products of linear forms. Expanding in PBW monomials, each PBW coefficient is an integer combination of such products, and in general no longer a product.

## Not written in Lean

Lean proves only “no \(A\), \(B\) vanishes \(\Rightarrow\) non-zero”. The following have a proof on paper (a proof draft by LeanProver, refereed by another model instance, not checked by a human) and are not written in Lean:

- **Exactly where it vanishes.** Let \(c_0\) be the coefficient in \(W\) of the PBW monomial with the most letters (the product of the simple root vectors). Then \(c_0=\pm1\), with one exception: for \(\mathfrak{osp}(2m|2n)\) and \(\beta=\delta_s+\epsilon_t\), \(c_0=\pm2l_t\). In that case \(W\) vanishes exactly on \(l_t=0\), and \(W/c_0\) still has polynomial coefficients and is non-zero for every \(\lambda\). In all other cases \(W\) is non-zero for every \(\lambda\). The \(-2l_1\) removed in Example 10 is this \(c_0\) (up to sign).
- **The \(f_\beta\) term.** Order the PBW monomials with the odd letter rightmost (the order of the SageMath experiments and cases). Every non-empty chain lies in \(U(\mathfrak n_0^-)F_{x_a,k_b}v_\lambda^+\), so \(f_\beta v_\lambda^+\) comes only from the empty chains, with coefficient \(\prod_RA\prod_CB\) in \(W\). Divided by \(c_0\), this is the product of [guess C1](#/exp/fbeta-coefficient) (up to a constant). In another PBW order this coefficient changes.
- **Uniqueness for \(\delta_s\)**, and the analogous formula for the Borel subalgebra with \(\epsilon\) first (for example the distinguished Borel of \(\mathfrak{osp}(2|2n)\)); the proof on paper covers this Borel for \(\mathfrak{osp}(2m|2n)\) as well.

## Evidence and scope

- Lean: nine statements `chain_plus_weight` {{lean:chain_plus_weight}}, `chain_plus_primitive` {{lean:chain_plus_primitive}}, `chain_plus_singular` {{lean:chain_plus_singular}}, `chain_minus_weight` {{lean:chain_minus_weight}}, `chain_minus_primitive` {{lean:chain_minus_primitive}}, `chain_minus_singular` {{lean:chain_minus_singular}}, `chain_zero_weight` {{lean:chain_zero_weight}}, `chain_zero_primitive` {{lean:chain_zero_primitive}}, `chain_zero_singular` {{lean:chain_zero_singular}}, for \(\mathfrak{osp}(2M+1|2N)\) and \(\mathfrak{osp}(2M|2N)\) and all \(M,N\). The four steps of the proof are in the [formalization item](#/lean/item/chain-formula).
- The trusted definitions were checked by a program (not a proof): `Defs/OSPChain.lean` transcribed literally into Python; in 152 cases with \(N+M\le4\), the vector is annihilated by \(\mathfrak n^+\) on the hyperplane, has the right weight, and is proportional to the singular vector obtained by solving the linear system. The 15 cases where the vector is zero are all \(\mathfrak{osp}(2M|2N)\), \(\delta_s+\epsilon_t\), with \(l_t=0\).

## Role in the paper

§2.4 of the paper gives a formula only for \(\delta_s-\epsilon_t\) (Proposition 9), and for \(\delta_s+\epsilon_t\) only Example 10. The chain-sum formula writes the singular vectors for both kinds of roots of \(\mathfrak{osp}\) (and for \(\delta_s\)) in one way; for \(\delta_s+\epsilon_t\) it is an explicit expression for the image of the homomorphism of Conjecture 8 (where it does not vanish). It is a result of this repository, not of the paper.

## Sources

- LeanProver's formalization: `lean/OddSingularVector/Defs/OSPChain.lean` (definitions), `lean/OddSingularVector/OSP/ChainFormula.lean` (proof).
- Notation as in LLW 2019 §2.4.
