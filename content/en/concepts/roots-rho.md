## Definition

Let \(\delta_m,\dots,\delta_1,\epsilon_1,\dots,\epsilon_n\in\mathfrak h^*\) be the dual basis of \(E_{\bar m\bar m},\dots,E_{\bar1\bar1},E_{11},\dots,E_{nn}\). The symmetric bilinear form on \(\mathfrak h^*\) is

\[
(\delta_i,\delta_j)=\delta_{ij},\qquad(\epsilon_i,\epsilon_j)=-\delta_{ij},\qquad(\delta_i,\epsilon_j)=0 .
\]

- Simple roots: \(\delta_m-\delta_{m-1},\dots,\delta_2-\delta_1,\ \delta_1-\epsilon_1,\ \epsilon_1-\epsilon_2,\dots,\epsilon_{n-1}-\epsilon_n\); only \(\delta_1-\epsilon_1\) is odd.
- Even positive roots \(\delta_i-\delta_j\) (\(i>j\)) and \(\epsilon_p-\epsilon_q\) (\(p<q\)); odd positive roots \(\delta_i-\epsilon_p\).
- Root vectors: \(\mathfrak g_{\delta_i-\delta_j}=\mathbb CE_{\bar i\bar j}\), \(\mathfrak g_{\epsilon_p-\epsilon_q}=\mathbb CE_{pq}\), \(\mathfrak g_{\delta_i-\epsilon_p}=\mathbb CE_{\bar ip}\), \(\mathfrak g_{\epsilon_p-\delta_i}=\mathbb CE_{p\bar i}\).
- The Weyl vector

\[
\rho=\tfrac12\Big(\sum_{\alpha\in\Phi_0^+}\alpha-\sum_{\alpha\in\Phi_1^+}\alpha\Big)=\sum_{i=1}^m i\,\delta_i-\sum_{j=1}^n j\,\epsilon_j-\frac{m+n+1}{2}\,\mathbf 1_{m|n},\qquad \mathbf 1_{m|n}=\sum_i\delta_i-\sum_j\epsilon_j .
\]

## Intuition

An odd positive root \(\beta=\delta_i-\epsilon_p\) satisfies \((\beta,\beta)=1-1=0\): it is isotropic. Lie algebras have no such roots, and these roots produce the phenomenon of [[atypical]] weights. With this definition of \(\rho\), the Casimir element acts on \(M(\lambda)\) by \((\lambda+\rho,\lambda+\rho)-(\rho,\rho)\). Because \((\beta,\beta)=0\),

\[
(\lambda-\beta+\rho,\lambda-\beta+\rho)=(\lambda+\rho,\lambda+\rho)-2(\lambda+\rho,\beta),
\]

so \(\lambda\) and \(\lambda-\beta\) have the same Casimir value exactly when \((\lambda+\rho,\beta)=0\).

## Example

\(\mathfrak{gl}(1|1)\): the only positive root is \(\delta_1-\epsilon_1\) (odd), and the definition gives \(\rho=-\tfrac12(\delta_1-\epsilon_1)\). The formula gives \(\delta_1-\epsilon_1-\tfrac32(\delta_1-\epsilon_1)\), which agrees.

## Role in the paper

The vector \(\rho\) enters the atypicality condition (2), and so determines the constant terms of \(c_k\) in (3) and (4). The paper's formula for \(\rho\) and condition (2) have been checked by computation for \(m,n\le4\) ([computation](#/computations?at=rho-atypical)).

## Sources

- LLW 2019 §2.1.
