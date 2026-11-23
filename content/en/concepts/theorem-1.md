## Statement

**Theorem 1** (LLW 2019). Let \(\beta=\delta_s-\epsilon_t\), and let \(\lambda\) be a \(\beta\)-atypical weight. Then \(S_{-\beta}v_\lambda^+\) is a singular vector of weight \(\lambda-\beta\) in \(M(\lambda)\), and it is unique up to a non-zero scalar. In particular

\[
\mathrm{Hom}_{\mathfrak g}\big(M(\lambda-\beta),M(\lambda)\big)=\mathbb C .\tag{1}
\]

## How the proof goes

**Singularity.** It is enough to check that the simple root vectors annihilate \(S_{-\beta}v\). For an even simple root vector \(E_{j-1,j}\), group \(\mathcal A\) into sets of four according to whether \(j-1\) and \(j\) lie in \(J\). The contribution of each group is one vector times a scalar, and the scalar is a linear identity among the \(c\), for example \(b_{j-1}-b_j+1-c_j+c_{j-1}=0\). For the odd simple root vector \(E_{\bar11}\), the scalar is exactly \(a_s+b_t+s-t\). This is the only place where atypicality is used.

**Uniqueness.** Let \(S'=\sum_Jz_JE_J\) be such that \(S'v\) is annihilated by \(\mathfrak n^+\). Subtract a multiple of \(S_{-\beta}\) so that the leading coefficient is zero ((8)), then use induction on \(|J|\), from large to small: the first position below \(t-1\) that is not in \(J\) gives a simple root vector. In the equation it gives, the coefficient of \(z_J\) is \(\pm1\), and the other \(z\) are already zero. This step reads off coefficients from a vector identity, and so tacitly assumes the PBW basis of \(M(\lambda)\) on the weight spaces of weight \(\lambda-\beta+\alpha\) (\(\alpha\) a simple root), that is, that the ordered monomials there are linearly independent.

## Example

\(\mathfrak{gl}(1|1)\): \(S_{-\beta}=E_{1\bar1}\), the weight space of weight \(\lambda-\beta\) is one-dimensional, and the statement is the computation on the page [[verma-module]].

## Role in the paper

The main theorem of the paper. A direct consequence is Corollary 3 ([[shapovalov-element]]). Theorem 5 descends it to Kac modules. Proposition 9 is the same formula in \(\mathfrak{osp}\).

## State in Lean

It is split into six statements, plus two off the hyperplane. Next to each is its current state, taken from the formalization list:

- `primitive_S_smul_hwv` {{lean:primitive_S_smul_hwv}}: when \(\lambda\) is atypical, \(S_{-\beta}v_\lambda^+\) is annihilated by \(\mathfrak n^+\).
- `hasWeight_S_smul_hwv` {{lean:hasWeight_S_smul_hwv}}: its weight is \(\lambda-\beta\) (for any \(\lambda\)).
- `hwv_ne_zero` {{lean:hwv_ne_zero}}: \(v_\lambda^+\ne0\).
- `theorem_1_singular` {{lean:theorem_1_singular}}: \(S_{-\beta}v_\lambda^+\ne0\), so it is a singular vector.
- `theorem_1_unique` {{lean:theorem_1_unique}}: uniqueness.
- `theorem_1_hom` {{lean:theorem_1_hom}}: formula (1).
- `theorem_1_off` {{lean:theorem_1_off}}, `theorem_1_hom_off` {{lean:theorem_1_hom_off}}: the other half, not in the paper. If \(\lambda\) is not \(\beta\)-atypical, \(M(\lambda)\) has no non-zero singular vector of weight \(\lambda-\beta\), and \(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=0\). The proof is the classical Casimir argument: \(\Omega=\sum_{i,j}(-1)^{|j|}E_{ij}E_{ji}\) is central, and its scalars on \(M(\lambda)\) and on a singular vector of weight \(\lambda-\beta\) differ by \(2(a_s+b_t+s-t)\). So for \(\mathfrak{gl}(m|n)\) the dichotomy is complete: exactly a line on the hyperplane, zero off it ([the registry](#/lean/item/thm-1-off)).

The first two are identities in \(U(\mathfrak{gl}(m|n))\). They do not need PBW, and the proof takes another route ([[lean-recursion]]). They alone cannot exclude \(S_{-\beta}v_\lambda^+=0\) (they hold trivially in the zero module). "Non-zero" needs a module in which the vector can be told apart from zero, that is, a concrete model of the Verma module. "Unique" and the Hom statement also use the "spanning" half of [[super-pbw|PBW]]: the weight spaces of \(M(\lambda)\) are spanned by ordered monomials, and a vector of weight \(\lambda-\beta\) is a combination of "chains". In the formalization these are the items [model](#/lean/item/model) and [spanning and weights](#/lean/item/span); uniqueness takes coefficients row by row in the model, the same triangular structure as the paper's induction on \(|J|\). In addition, the formula and the uniqueness have been checked in all 126 cases with \(m+n\le7\), and for all atypical weights in the integral weight box for \(m+n\le5\) ([[formula-checks]], computed).

## Sources

- LLW 2019 Theorem 1, LLW 2019 Eq. (1), LLW 2019 Eq. (8).
- Serganova 1996 Lemma 5.4 (an earlier indirect proof that the Hom space is non-zero, mentioned in the paper).
