This page substitutes six small cases into the [[chain-formula]], writes each one out step by step as \(W(\lambda)=\dots=c_0\,v\), and compares the result with the singular vector \(v_{\mathrm{Sage}}\) that SageMath finds by solving the linear system directly. Everything here is **computed** (exact arithmetic over \(\mathbb Q\) and \(\mathbb Q[\lambda]\)): demonstrations, not proofs. The page of each example ends with the names of the Lean targets for the general statements that are certified; for the proofs and the certification see [[chain-formula]] and [[conjecture-8]].

## How the two sides are computed

- **The formula side** (pure Python, no Sage): the subsets \((I,J)\) are enumerated one by one following `chainO` in the trusted Lean definitions `Defs/OSPChain.lean`. The linear forms \(A(x)\), \(B(k)\) are substituted as Lean writes them, and the letters \(F(x,y)\) are written as generators following `FO`; the matrices of the generators come from `Defs/OSP.lean`. The product along each chain is reordered into PBW normal form in \(U(\mathfrak n^-)\) (all letters are negative root vectors, so the reordering does not depend on \(\lambda\)), and the coefficients are polynomials in all coordinates of \(\lambda\). As a check, at two random rational weights the \(W\) written out this way equals a verbatim transcription of `chainO` and is annihilated by every positive generator. For \(\delta_s+\epsilon_t\) in type D the derivative \(\partial_\beta W\) along \(\beta\) is also written out, following `dchainO` in `Defs/OSPChainDeriv.lean`.
- **The direct side** (SageMath, passagemath 10.8.14, the rewrite of [SingularVector.sage](#/experiments)): it computes the brackets from the matrices and builds the Verma module itself; the hyperplane is solved from \(2(\lambda+\rho,\beta)=(\beta,\beta)\) with its own \(\rho\). On the weight space \(M(\lambda)_{\lambda-\beta}\) it solves the system “every simple root vector acts by zero”: with \(\lambda\) a symbolic parameter on the hyperplane, exactly, from the top PBW degree down, normalised so that \([v:m_0]=1\); and at one integral weight, as the kernel of a rational matrix.
- The two sides share only the matrices of the generators in `Defs/OSP.lean`, that is, the definition of the objects being compared. The PBW bases of the two sides were checked to be the same, root vector by root vector, and the equations of the hyperplane, obtained separately, agree.
- **PBW order**: even root vectors first, then by height, then by weight within the same parity; so the odd letter is always rightmost. \(m_0\) is the monomial that is the product of simple root vectors, and \(c_0=[W:m_0]\) is the coefficient of \(W\) on it.
- **Notation**: \(\lambda=(a_N,\dots,a_1\mid b_1,\dots,b_M)\), \(a_i=\lambda(h_{\delta_i})\), \(b_k=\lambda(h_{\epsilon_k})\); \(\bar x\) is the basis vector of weight opposite to \(x\), and \(0\) is the basis vector of weight zero of \(\mathfrak{osp}(2M+1|2N)\); \(f_\gamma\) is the generator of weight \(-\gamma\); \([x,y]\) is the superbracket.

## What “agree” means

On the hyperplane, every PBW coordinate of \(W(\lambda)\) equals \(c_0(\lambda)\) times the same coordinate of \(v_{\mathrm{Sage}}\), as an identity of polynomials in \(\lambda\). Moreover, at one integral weight the solutions of the system form a line and \(W(\lambda)\) is \(c_0(\lambda)\) times the solution vector; moving that weight slightly off the hyperplane leaves no solution. All six examples agree; no disagreement was found.

## Reproducing

The data are in `content/worked/` of the repository (its `README.md` describes the fields); they are made by three scripts in the project directory `projects/11-17-odd-singular-vector-formalization/`, not in this repository:

```bash
python3 scripts/worked/chain_side.py
playground/sage-venv/bin/python scripts/worked/sage_side.py
python3 scripts/worked/render.py
```

## Not done

- No worked examples for the Borel subalgebra with \(\epsilon\) first (for example \(\epsilon_1+\delta_1\) in \(\mathfrak{osp}(2|4)\)) or for the exceptional types (for example the product of Casimir elements for \(G(3)\)). The general results for the former are certified in Lean; among the latter \(D(2,1;\alpha)\) is certified in Lean, \(G(3)\) is certified except for the product formula, which has a proof on paper only, and \(F(4)\) has proofs on paper only; see [the state of each type](#/classification).
- Of the non-isotropic roots only \(\delta_1\) in \(\mathfrak{osp}(3|2)\) was done; \(\mathfrak{osp}(1|4)\) was not (the program on the SageMath side needs \(M\ge1\)). The general result for \(M=0\) is certified in Lean: `chain_zero_unique_all` {{lean:chain_zero_unique_all}}, `hom_delta_all` {{lean:hom_delta_all}}.
- The system is solved only with a symbolic parameter on the hyperplane and at one concrete weight; “no solution off the hyperplane” is checked at one point only.
- The reordering into PBW normal form shows only the merged result and the superbracket of every pair of letters out of order, not each step.
- A side observation (not one of the examples here): for \(\delta_s-\epsilon_t\), in the 48 pairs (algebra, root) with \(N+M\le5\), \(W(\lambda)=S_{-\beta}(\lambda)v_\lambda\) for **every** \(\lambda\), PBW coordinate by coordinate. The two are not the same sum of chains term by term; this is a computed observation only, not proved, and no term-by-term correspondence was looked for.
