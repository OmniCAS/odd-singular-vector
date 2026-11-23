/-
Trusted definitions for Corollary 3 of Liu–Luo–Wang (arXiv:1903.04683, §2.2), the odd Shapovalov element
of `gl(m|n)`, on top of `Defs/GL.lean`, which is not changed.

For the odd positive root `β = δ_s - ε_t` (positions `p < m ≤ q`, as in `Defs/GL.lean`) the paper defines

  `θ_β = ∑_{J} E_J ∏_{k ∉ J} C_k`,

the sum over the subsets `J` of the positions strictly between `p` and `q`, where `C_k` is the scalar
`c_k` of (3), (4) with `λ(E_{i,i})` replaced by the Cartan element `E_{i,i}`:

* `k < m` (the barred index `ī`): `C_k = E_{p,p} - E_{k,k} + (k - p - 1)`
  (the paper: `C_{\overline{s-1}} = E_{s̄,s̄} - E_{\overline{s-1},\overline{s-1}}`, …,
  `C_{1̄} = E_{s̄,s̄} - E_{1̄,1̄} + s - 2`);
* `k ≥ m` (the index `j`): `C_k = E_{q,q} - E_{k,k} - (q - k)`
  (the paper: `C_{t-1} = E_{t,t} - E_{t-1,t-1} - 1`, …, `C_1 = E_{t,t} - E_{1,1} - t + 1`).

* `cCart K p q k`: `C_k`, the element `cCoeff` of `Defs/GL.lean` with `lam i` replaced by `E K i i`;
* `thetaGL K p q`: `θ_β`. The `C_k` commute with each other; the product is taken along the increasing
  list of the positions in `Ioo p q \ J` (`List.prod`, since `U` is not commutative). It is placed to the
  right of `E_J`, as in the paper, so that `θ_β ∈ U(𝔟⁻)`.
-/
import OddSingularVector.Defs.GL

namespace OddSingularVector

universe u

section Shapovalov

variable (K : Type u) [Field K] {m n : ℕ}

/-- The Cartan element `C_k` of Corollary 3: `cCoeff` with `λ(E_{i,i})` replaced by `E_{i,i}`. -/
def cCart (p q k : Idx m n) : U K m n :=
  if (k : ℕ) < m then E K p p - E K k k + algebraMap K (U K m n) (((k : ℕ) : K) - ((p : ℕ) : K) - 1)
  else E K q q - E K k k - algebraMap K (U K m n) (((q : ℕ) : K) - ((k : ℕ) : K))

/-- **The odd Shapovalov element of Corollary 3**: `θ_β = ∑_J E_J ∏_{k ∉ J} C_k`. -/
def thetaGL (p q : Idx m n) : U K m n :=
  ∑ J ∈ (Finset.Ioo p q).powerset,
    EJ K p q J * (((Finset.Ioo p q \ J).sort (· ≤ ·)).map (cCart K p q)).prod

end Shapovalov

end OddSingularVector
