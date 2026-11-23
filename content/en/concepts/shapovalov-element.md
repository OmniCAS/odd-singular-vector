## Statement

Replace the scalars of (3)(4) by elements of \(\mathbb C+\mathfrak h\subset U(\mathfrak h)\):

\[
C_{\overline{s-k}}=E_{\bar s\bar s}-E_{\overline{s-k},\overline{s-k}}+k-1,\qquad C_{t-k}=E_{tt}-E_{t-k,t-k}-k .
\]

**Corollary 3** (LLW 2019). The element

\[
\theta_\beta=\sum_{J\in\mathcal A}E_J\prod_{\bar s<k<t,\ k\notin J}C_k\ \in U(\mathfrak b^-)_{-\beta}
\]

satisfies \(\theta_\beta v_\lambda^+=S_{-\beta}v_\lambda^+\) for every \(\beta\)-atypical \(\lambda\), and hence is a Šapovalov element (\(\mathfrak b^-=\mathfrak n^-\oplus\mathfrak h\)).

## The uniqueness needs correcting

The paper also says that \(\theta_\beta\) is the **unique** element with this property. Taken literally, this is false. Let

\[
\theta'=\theta_\beta+E_{t,\bar s}\,\big(E_{\bar s\bar s}+E_{tt}+s-t\big).
\]

The element \(E_{\bar s\bar s}+E_{tt}+s-t\) acts on \(v_\lambda^+\) as multiplication by \(a_s+b_t+s-t\), which is zero when \(\lambda\) is atypical. So \(\theta'v_\lambda^+=\theta_\beta v_\lambda^+\), while \(\theta'\ne\theta_\beta\). The correct statement is that \(\theta_\beta\) is unique modulo the left ideal \(U(\mathfrak b^-)(E_{\bar s\bar s}+E_{tt}+s-t)\) ([Erratum 2](#/errata)).

Reason: by PBW, \(U(\mathfrak b^-)_{-\beta}=\bigoplus_JE_J\,U(\mathfrak h)\). An element \(\sum_JE_Jf_J\) annihilates \(v_\lambda^+\) at every atypical weight if and only if every polynomial \(f_J\) vanishes on the hyperplane \(a_s+b_t+s-t=0\), that is, is divisible by this linear form. Musson states the uniqueness of general Šapovalov elements in the same way (modulo a left ideal).

## Example

\(\mathfrak{gl}(2|1)\), \(\beta=\delta_2-\epsilon_1\): \(\theta_\beta=E_{1\bar1}E_{\bar1\bar2}+E_{1\bar2}(E_{\bar2\bar2}-E_{\bar1\bar1})\).

## Role in the paper

It turns formula (7) into an element independent of \(\lambda\). Musson gave another expression for odd Šapovalov elements, using non-commutative determinants (Musson 2017 Theorems 9.1, 9.2). The paper says "by uniqueness, the two agree". With the correction above, this should be read as agreeing modulo this left ideal.

## State in Lean

The existence half is proved and certified by comparator: \(\theta_\beta\) (with \(C_k\) obtained from \(c_k\) by replacing \(\lambda(E_{i,i})\) with \(E_{i,i}\)) satisfies \(\theta_\beta v_\lambda^+=S_{-\beta}v_\lambda^+\) for every weight (`corollary_3_hwv` {{lean:corollary_3_hwv}}), so for \(\beta\)-atypical \(\lambda\), \(\theta_\beta v_\lambda^+\) is a singular vector of weight \(\lambda-\beta\) (`corollary_3_singular` {{lean:corollary_3_singular}}; [formalization item](#/lean/item/cor-3)). The “unique” is false as written, and the corrected statement is not written in Lean; the counterexample \(\theta'\) has been checked by computation ([computation](#/computations?at=corollary-3)).

## Sources

- LLW 2019 Corollary 3.
- Musson 2017 (cited in the paper as [Mu17]), Musson 2013.
