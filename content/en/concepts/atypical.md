## Definition

Let \(\beta\) be an odd positive root. A weight \(\lambda\) is called \(\beta\)-**atypical** if \((\lambda+\rho,\beta)=0\). For \(\beta=\delta_s-\epsilon_t\), substituting \(\rho\) and the bilinear form gives the paper's (2):

\[
\lambda\ \text{is}\ (\delta_s-\epsilon_t)\text{-atypical}\iff a_s+b_t+s-t=0 .
\]

## Intuition

Since \(\beta\) is isotropic, \((\lambda-\beta+\rho,\lambda-\beta+\rho)=(\lambda+\rho,\lambda+\rho)-2(\lambda+\rho,\beta)\). The Casimir element acts on \(M(\mu)\) by \((\mu+\rho,\mu+\rho)-(\rho,\rho)\). A non-zero homomorphism \(M(\lambda-\beta)\to M(\lambda)\) requires the two values to be equal, which is the atypicality condition. This kind of link does not come from the Weyl group; it is specific to the super case.

## Examples

- \(\mathfrak{gl}(1|1)\), \(\beta=\delta_1-\epsilon_1\): \(a_1+b_1=0\).
- \(\mathfrak{gl}(2|1)\), \(\beta=\delta_2-\epsilon_1\): \(a_2+b_1+1=0\).
- \(\mathfrak{gl}(2|2)\), \(\beta=\delta_2-\epsilon_2\): \(a_2+b_2=0\).

## Role in the paper

The atypicality condition is used only once in the proof of Theorem 1: when checking that the odd simple root vector \(E_{\bar11}\) annihilates \(S_{-\beta}v\), the scalar that appears is exactly \(a_s+b_t+s-t\). The Lean proof is the same: the scalar identities `kappa_step` and `kappa_last` are, at even simple roots, only linear identities among the \(c_k\), and the atypicality condition is used only where the odd simple root is involved ([[lean-recursion]]).

## In the formalization

`Atypical lam p q` is written with positions: \(\lambda_p+\lambda_q+(m-p)-(q-m+1)=0\), where \(s=m-p\) and \(t=q-m+1\). `shift lam p q` is \(\lambda-\beta\): subtract 1 at \(p\) and add 1 at \(q\).

## Sources

- LLW 2019 §2.1, LLW 2019 Eq. (2).
