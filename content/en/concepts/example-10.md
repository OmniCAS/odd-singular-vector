## Content

**Example 10** (LLW 2019). \(\mathfrak g=\mathfrak{osp}(6|2)\), \(\rho=(-2\mid2,1,0)\), \(\beta=\delta_1+\epsilon_1\), and \(\lambda=(a\mid b_1,b_2,b_3)\) satisfies \(a=b_1+4\), that is, \((\lambda+\rho,\beta)=0\). The paper writes down an element \(S_{-\beta}\) with 15 terms. Each term is a product of several negative root vectors \(e_\alpha\) times a polynomial in \(b\). For example, the leading term is \(e_{\epsilon_3-\epsilon_2}e_{-\epsilon_3-\epsilon_2}e_{\epsilon_2-\epsilon_1}^2e_{\epsilon_1-\delta}\) (coefficient 1), and the last term is

\[
(b_1-b_2+1)(b_1+b_2+3)(b_1-b_3+2)(b_1+b_3+2)\,e_{-\epsilon_1-\delta},
\]

and the paper says that direct computation shows \(S_{-\beta}v_\lambda^+\) is the unique singular vector (up to a scalar).

## What the check found

- The third term is printed as \(e_{-\epsilon_3-\epsilon_2}e_{\epsilon_3-\epsilon_2}e_{\epsilon_2-\epsilon_1}e_{\epsilon_1-\delta}\), whose weight is \(-\delta-\epsilon_2\), not \(-\beta\). It should be \(e_{-\epsilon_3-\epsilon_2}e_{\epsilon_3-\epsilon_1}e_{\epsilon_2-\epsilon_1}e_{\epsilon_1-\delta}\).
- The sixth term is printed as \(e_{-\epsilon_3-\epsilon_1}e_{-\epsilon_3-\epsilon_1}e_{\epsilon_1-\delta}\), whose weight is \(-\delta-\epsilon_1-2\epsilon_3\). It should be \(e_{-\epsilon_3-\epsilon_1}e_{\epsilon_3-\epsilon_1}e_{\epsilon_1-\delta}\).
- After the corrections: the weight space is 15-dimensional, the 15 monomials are linearly independent, the 15 coefficients agree one by one with those obtained by solving the equations, the element is a singular vector, and on the hyperplane the space of singular vectors is exactly one-dimensional ([computation](#/computations?at=example-10), [Erratum 9](#/errata)).
- The SageMath recomputation, with another implementation and root vectors built directly from the matrices of §2.4, reaches the same conclusion, and by trying every repair that changes a single factor it finds that the repair above is unique ([experiment](#/exp/example-10), computed). The 15 terms written in the Lean generators are on a [case page](#/case/osp6-2-d1pe1).

## Intuition

Roots of type \(\delta+\epsilon\) do not lie in a Levi subalgebra of type \(\mathfrak{gl}\), and written in PBW monomials the chain structure of formula (7) is gone: some coefficients are no longer products of linear factors. For example, the coefficient \(-\big[(b_1-b_2)(b_1+b_2+3)+(b_2-b_3+2)(b_2+b_3+2)\big]\) of the fifth term is an irreducible quadratic. This is why the paper says the formula is "not easy to generalize" to such roots. The [[chain-formula]], which is not in the paper, is written differently: the chains start at \(\bar\epsilon_1\) and go back through both halves of the \(\epsilon\) block (the \(\bar\epsilon_k\) and the \(\epsilon_k\)); products of root vectors along chains are not PBW monomials, and in this form the coefficients are again products of linear forms.

## Role in the paper

An example supporting Conjecture 8, and the only example of type \(\delta+\epsilon\) in the paper. With the two misprinted monomials corrected, Example 10 itself is proved in Lean and certified: the vector has weight \(\lambda-\beta\), vanishes nowhere, and on the hyperplane is annihilated by \(\mathfrak n^+\) and spans the singular vectors (`example_10_primitive` {{lean:example_10_primitive}}, `example_10_unique` {{lean:example_10_unique}}, [formalization item](#/lean/item/ex-10)). One-dimensionality for this kind of root, `conjecture_8_plus` {{lean:conjecture_8_plus}}, is proved and certified by comparator, and \(\delta_1+\epsilon_1\) in \(\mathfrak{osp}(6|2)\) is one of its cases, so the paper's claim of uniqueness holds at every weight on the hyperplane; and this singular vector also has an explicit formula: the [[chain-formula]] writes it as a sum over \(2^5\) subsets, and Lean proves and certifies that on the hyperplane it vanishes exactly at \(l_1=b_1+2=0\) and spans the singular vectors elsewhere, and at \(l_1=0\) its derivative along \(\beta\) gives the singular vector; Lean also proves that for every \(\lambda\) the chain-sum vector is \(-2(b_1+2)\) times the corrected vector of Example 10 (`example_10_chain` {{lean:example_10_chain}}): the chain sum is expanded over its 32 subsets into the 15 PBW normal words, and the two sides agree word by word, so the 15 printed coefficients (with the two monomials corrected) are proved in Lean as well. [[osp-elimination]] extends it to more algebras and obtains uniqueness for every weight on the hyperplane; the SageMath experiments go to 50 algebras and 401 cases and give the full statement for every weight ([experiment](#/exp/conjecture-8); all of it computed). The coefficient of the last term \(f_\beta\) is a product of linear factors, and [conjecture C1](#/exp/fbeta-coefficient) generalizes it to a product formula; the chain-sum formula later gave a derivation of it on paper, not written in Lean ([[chain-formula]]).

## Sources

- LLW 2019 Example 10.
