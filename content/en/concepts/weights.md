## Definition

The paper writes a weight \(\lambda=a_m\delta_m+\dots+a_1\delta_1+b_1\epsilon_1+\dots+b_n\epsilon_n\) as

\[
\lambda=(a_m,\dots,a_1\mid b_1,\dots,b_n),\qquad a_i=\lambda(E_{\bar i\bar i}),\ b_j=\lambda(E_{jj}).
\]

- \(\lambda\) is **integral**: all \(a_i-a_j\) and \(b_p-b_q\) are integers.
- \(\lambda\) is **dominant**: \(a_m\ge a_{m-1}\ge\dots\ge a_1\) and \(b_1\ge b_2\ge\dots\ge b_n\).
- \(P^+\) is the set of dominant integral weights. The condition \(\lambda\in P^+\) is exactly the condition that \(\mathfrak g_0=\mathfrak{gl}(m)\oplus\mathfrak{gl}(n)\) has a finite-dimensional irreducible module \(L^0(\lambda)\) with highest weight \(\lambda\).

## Intuition

The weight \(\lambda\) is the eigenvalue of the diagonal elements \(E_{ii}\) on a highest weight vector. The dominant integral condition looks only at the even part: for \(\mathfrak{gl}(m)\) and \(\mathfrak{gl}(n)\) separately, the highest weight must decrease along the total order.

## Example

\(\mathfrak{gl}(2|1)\): \(\lambda=(a_2,a_1\mid b_1)\) is dominant integral if and only if \(a_2-a_1\in\mathbb Z_{\ge0}\); there is no restriction on \(b_1\).

## Common pitfalls

The paper's verbal definition is "\((\lambda,\alpha)\in\mathbb Z_{\ge0}\) for all \(\alpha\in\Phi_0^+\)". Since \((\epsilon_p,\epsilon_p)=-1\), for \(\alpha=\epsilon_p-\epsilon_q\) (\(p<q\)) this gives \(b_q-b_p\ge0\), which is opposite to the coordinate condition \(b_p-b_q\ge0\) stated right after it. One should use the coroot instead: \(2(\lambda,\alpha)/(\alpha,\alpha)\in\mathbb Z_{\ge0}\). The rest of the paper uses the coordinate form, so the results are not affected ([Erratum 1](#/errata)).

## Role in the paper

Theorem 5 requires both \(\lambda\) and \(\lambda-\beta\) to lie in \(P^+\). That \(\lambda-\beta\) is dominant implies \(c_{\bar i}>0\) and \(1+c_j<0\), which makes the coefficients in (14) non-zero. For example, \(a_s-1\ge a_{s-1}\) is \(c_{\overline{s-1}}=a_s-a_{s-1}\ge1\).

## Sources

- LLW 2019 §2.1.
