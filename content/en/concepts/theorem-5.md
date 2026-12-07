## Statement

**Theorem 5** (LLW 2019). Let \(\beta\in\Phi_1^+\), \(\lambda\in P^+\), \(\lambda-\beta\in P^+\), and \((\lambda+\rho,\beta)=0\). Then \(S_{-\beta}v_\lambda^+\) is a singular vector of weight \(\lambda-\beta\) in the Kac module \(K(\lambda)\), unique up to a scalar. In particular

\[
\mathrm{Hom}_{\mathfrak g}\big(K(\lambda-\beta),K(\lambda)\big)=\mathbb C.\tag{13}
\]

## How the proof goes

1. Repeated reduction by Lemma 4(1) gives

\[
S_{-\beta}v\equiv\Big(\prod_{\bar s<i\le\bar1}c_i\Big)\Big(\prod_{1\le j<t}(1+c_j)\Big)E_{t,\bar s}v\pmod{J_\lambda}.\tag{14}
\]

2. That \(\lambda-\beta\in P^+\) implies \(c_{\bar i}>0\) and \(1+c_j<0\), so the coefficient is non-zero. Lemma 4(2) says \(E_{t,\bar s}v\notin J_\lambda\). Hence \(S_{-\beta}v\notin J_\lambda\supseteq I_\lambda\), it is non-zero in \(K(\lambda)\), and by Theorem 1 it is a singular vector.
3. Uniqueness reduces to

\[
\dim\mathrm{Hom}_{\mathfrak g_{\bar0}}\big(L^0(\lambda-\beta),\Lambda(\mathfrak g_{-1})\otimes L^0(\lambda)\big)\le1,\tag{15}
\]

which holds because the weight \(-\beta\) subspace of \(\Lambda(\mathfrak g_{-1})\) is one-dimensional. The paper says the desired inequality and (15) are "equivalent by Frobenius reciprocity"; in fact only one direction holds, that (15) implies the desired inequality ([Erratum 5](#/errata)).

## Example

Remark 7: \(\mathfrak{gl}(2|1)\), \(\beta=\delta_2-\epsilon_1\), \(b_1=-a_2-1\). The formula gives \(S_{-\beta}=E_{1\bar1}E_{\bar1\bar2}+c_{\bar1}E_{1\bar2}\). If \(a_1=a_2\), then \(c_{\bar1}=0\) and \(E_{\bar1\bar2}v\in I_\lambda\), so \(S_{-\beta}v\) is zero in \(K(\lambda)\). Here \(\lambda-\beta\) is not dominant, which shows that the condition \(\lambda-\beta\in P^+\) cannot be dropped. It is in fact necessary and sufficient: when \(\lambda-\beta\notin P^+\), \(K(\lambda)\) has no singular vector of this weight ([[kac-dominance]], proved on paper).

## Role in the paper

The second main theorem. Eq. (13) is a result of Serganova (Serganova 1996 Theorem 5.5), and plays a basic role in the Kazhdan–Lusztig theory of the category of finite-dimensional \(\mathfrak{gl}(m|n)\)-modules (Serganova 1996, Brundan 2003). Here a constructive proof is given (Remark 6).

## Another proof (the dimension part)

(13) has a short proof that does not use \(S_{-\beta}\) ([[kac-dominance]], proved on paper, a classical argument): the vectors of weight \(\lambda-\beta\) lie in \(\mathfrak g_{-1}\otimes L^0(\lambda)\), on which \(\mathfrak g_1\) acts as \(-\Omega_0\), where \(\Omega_0\) comes from the Casimir element of \(\mathfrak g_0\) and equals \(-(\lambda+\rho,\beta)\) on the vectors of weight \(\lambda-\beta\) annihilated by \(\mathfrak n_0^+\); \(\mathfrak g_{-1}\) is minuscule, so \(L^0(\lambda-\beta)\) occurs in \(\mathfrak g_{-1}\otimes L^0(\lambda)\) at most once, and exactly once when \(\lambda-\beta\in P^+\). The argument applies to \(\mathfrak{osp}(2|2n)\) as well, and shows that there is no singular vector of this weight when \(\lambda-\beta\notin P^+\) or \((\lambda+\rho,\beta)\ne0\). What it does not give is the half (14): that \(S_{-\beta}v\) is non-zero in \(K(\lambda)\).

## State in Lean

Not written in Lean, and not planned: both proofs need the finite-dimensional representation theory of \(\mathfrak g_0\), which the formalization does not have. Eq. (11), Eq. (14) and the conclusion of this theorem have been checked by computation in small cases ([computation](#/computations?at=kac-modules)); the dimension statement has also been checked in 4917 cases for \(\mathfrak{osp}(2|2n)\) and \(\mathfrak{gl}\) ([computation](#/computations?at=open-kac)).

## Sources

- LLW 2019 Theorem 5, LLW 2019 Eqs. (13)–(15), LLW 2019 Remark 6, LLW 2019 Remark 7.
- Serganova 1996 Theorem 5.5.
