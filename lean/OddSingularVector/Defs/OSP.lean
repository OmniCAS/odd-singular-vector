/-
Trusted definitions for the ortho-symplectic Lie superalgebras: Section 2.4 of

  Jie Liu, Li Luo, Weiqiang Wang,
  *Odd singular vector formula for general linear Lie superalgebras*, arXiv:1903.04683.

This file and `OddSingularVector/Defs/GL.lean` contain everything that the statements about `osp`
in `Challenge/` depend on, besides Mathlib.

## The Lie superalgebra

`osp(2M|2N)` (`odd = false`) and `osp(2M+1|2N)` (`odd = true`) are given, as in the paper, by
explicit matrices: the root vectors and the Cartan elements. In the paper's notation `m = M` is the
number of the `ε_k` and `n = N` is the number of the `δ_i`.

*Positions.* As for `gl(N|M)`, a position `a : Idx N M` stands for one of the functionals
`δ_N, …, δ_1, ε_1, …, ε_M`, in this order: the position `a < N` is `δ_{N-a}`, the position `a ≥ N`
is `ε_{a-N+1}`. Write `ε_a` for the functional of the position `a`.

*The space.* The matrices act on the space with basis `IdxO N M = Option (Bool × Idx N M)`:
`some (false, a)` is a vector of weight `ε_a`, `some (true, a)` a vector of weight `-ε_a`, and `none`
a vector of weight `0`, used only when `odd = true`. In the paper's indices for `osp(2m|2n)`:
`ī ↦ some (false, δ_i)`, `\overline{i+n} ↦ some (true, δ_i)`, `k ↦ some (false, ε_k)`,
`k+m ↦ some (true, ε_k)`. The vectors of weight `±δ_i` are odd, the others are even.

*The generators* (`Gen`, `mat`), with `E_{x,y}` the matrix units:

* `T a b = E_{(0,a),(0,b)} + σ E_{(1,b),(1,a)}`, of weight `ε_a - ε_b`; `σ = 1` when `a` is a `δ` and
  `b` an `ε`, and `σ = -1` otherwise. These span a copy of `gl(N|M)`, and `T a a` are the Cartan
  elements: `T a a` has the eigenvalue `(ε_b)(T a a) = δ_{a,b}` on the vector of weight `ε_b`.
* `P a b = E_{(0,a),(1,b)} + τ E_{(0,b),(1,a)}`, of weight `ε_a + ε_b`; `τ = -1` when `a` and `b` are
  both `ε`, and `τ = 1` otherwise.
* `Q a b = E_{(1,a),(0,b)} + τ' E_{(1,b),(0,a)}`, of weight `-ε_a - ε_b`; `τ' = 1` when `a` and `b`
  are both `δ`, and `τ' = -1` otherwise.
* `Rp a = E_{(0,a),0} + ρ E_{0,(1,a)}`, of weight `ε_a`, with `ρ = 1` for a `δ` and `ρ = -1` for an
  `ε`; `Rm a = E_{(1,a),0} - E_{0,(0,a)}`, of weight `-ε_a`. Both are `0` when `odd = false`.

For `osp(2m|2n)` these are the root vectors printed in Section 2.4:
`e_{δ_i-δ_j}`, `e_{ε_k-ε_l}`, `e_{δ_i-ε_k}`, `e_{-δ_i+ε_k}` are the `T a b`;
`e_{δ_i+δ_j}`, `e_{ε_k+ε_l}`, `e_{δ_i+ε_k}` are `P a b` and `e_{2δ_i} = P a a / 2`;
`e_{-δ_i-δ_j}`, `e_{-ε_k-ε_l}`, `e_{-δ_i-ε_k}` are `Q a b` and `e_{-2δ_i} = Q a a / 2`.
One sign of the paper is corrected: `e_{δ_i-δ_j} = E_{ī,j̄} - E_{\overline{j+n},\overline{i+n}}`
(with the printed `+` the matrices do not span a Lie superalgebra). The root vectors of
`osp(2m+1|2n)` are not printed in the paper; `Rp`, `Rm` are the ones that preserve the same
bilinear form as the others.

The parity of a generator (`gpar`): `T a b`, `P a b`, `Q a b` are odd when exactly one of `a`, `b`
is a `δ`; `Rp a`, `Rm a` are odd when `a` is a `δ`.

## The enveloping algebra

`UO K odd N M` is the universal enveloping algebra of the Lie superalgebra `g` spanned by these
matrices: the free algebra on the symbols `Gen N M` modulo

* `lin`: every linear relation among the matrices (so the symbols span a copy of `g`), and
* `bracket`: `x y - (-1)^{|x||y|} y x = [x, y]`, where the super bracket
  `[x, y] = mat x * mat y - (-1)^{|x||y|} mat y * mat x` is computed with the matrices and written
  as a combination of the matrices of the generators.

No structure constant is typed in: the brackets are those of the matrices.

## Verma modules

The positive roots are those of the paper, `δ_i ± δ_j (i > j)`, `2δ_i`, `δ_i ± ε_k`,
`ε_k ± ε_l (k < l)`, and `δ_i`, `ε_k` when `odd = true`; the positive generators are the `T a b` with
`a < b`, all the `P a b`, and all the `Rp a` (`IsPos`). A weight `λ = ∑ a_i δ_i + ∑ b_k ε_k`
is the function `lam` on positions with `lam a = λ(T a a)`.

`VermaO odd lam`, `hwvO`, `IsPrimitiveO`, `IsSingularO`, `HasWeightO` are defined as for `gl(m|n)`.

## The formula of Proposition 9 and the conjecture

For `β = δ_s - ε_t`, given by positions `p < N ≤ q` as for `gl(N|M)`, the element `SO odd lam p q`
is the sum (7) with the same scalars `d_J` and with `E_{a,b}` replaced by `T a b = e_{ε_a-ε_b}`.
The atypicality condition `(λ + ρ, β) = 0` is `Atypical lam p q` of `Defs/GL.lean`, and
`λ - β` is `shift lam p q`.

For `β = δ_s + ε_t` the condition `(λ + ρ, β) = 0` reads `a_s - b_t + s + t - dim V_0 = 0`, with
`dim V_0 = 2M` or `2M + 1` (`AtypicalPlus`), and `λ - β` is `shiftPlus lam p q`.
-/
import OddSingularVector.Defs.GL
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace OddSingularVector

universe u v

/-- The basis of the space on which `osp` acts: `some (false, a)` has weight `ε_a`,
`some (true, a)` has weight `-ε_a`, and `none` has weight `0`. -/
abbrev IdxO (N M : ℕ) : Type := Option (Bool × Idx N M)

/-- The generators of `osp`: the symbols for the matrices `mat`. -/
inductive Gen (N M : ℕ) : Type
  | T (a b : Idx N M)
  | P (a b : Idx N M)
  | Q (a b : Idx N M)
  | Rp (a : Idx N M)
  | Rm (a : Idx N M)
  deriving DecidableEq

/-! ### The matrices and the enveloping algebra -/

section Enveloping

variable (K : Type u) [Field K] {N M : ℕ}

/-- The sign in `T a b`: `1` when `a` is a `δ` and `b` an `ε`, and `-1` otherwise. -/
def sigT (a b : Idx N M) : K := if (a : ℕ) < N ∧ N ≤ (b : ℕ) then 1 else -1

/-- The sign in `P a b`: `-1` when `a` and `b` are both `ε`, and `1` otherwise. -/
def tauP (a b : Idx N M) : K := if N ≤ (a : ℕ) ∧ N ≤ (b : ℕ) then -1 else 1

/-- The sign in `Q a b`: `1` when `a` and `b` are both `δ`, and `-1` otherwise. -/
def tauQ (a b : Idx N M) : K := if (a : ℕ) < N ∧ (b : ℕ) < N then 1 else -1

/-- The sign in `Rp a`: `1` for a `δ`, `-1` for an `ε`. -/
def rhoP (a : Idx N M) : K := if (a : ℕ) < N then 1 else -1

/-- The matrix of a generator. -/
def mat (odd : Bool) : Gen N M → Matrix (IdxO N M) (IdxO N M) K
  | .T a b => Matrix.single (some (false, a)) (some (false, b)) 1
      + sigT K a b • Matrix.single (some (true, b)) (some (true, a)) 1
  | .P a b => Matrix.single (some (false, a)) (some (true, b)) 1
      + tauP K a b • Matrix.single (some (false, b)) (some (true, a)) 1
  | .Q a b => Matrix.single (some (true, a)) (some (false, b)) 1
      + tauQ K a b • Matrix.single (some (true, b)) (some (false, a)) 1
  | .Rp a => if odd then Matrix.single (some (false, a)) none 1
      + rhoP K a • Matrix.single none (some (true, a)) 1 else 0
  | .Rm a => if odd then Matrix.single (some (true, a)) none 1
      - Matrix.single none (some (false, a)) 1 else 0

/-- The parity of a generator (`true` is odd). -/
def gpar : Gen N M → Bool
  | .T a b => decide ((a : ℕ) < N) != decide ((b : ℕ) < N)
  | .P a b => decide ((a : ℕ) < N) != decide ((b : ℕ) < N)
  | .Q a b => decide ((a : ℕ) < N) != decide ((b : ℕ) < N)
  | .Rp a => decide ((a : ℕ) < N)
  | .Rm a => decide ((a : ℕ) < N)

/-- The sign `(-1)^{|x||y|}`. -/
def sgO (x y : Gen N M) : K := if gpar x && gpar y then -1 else 1

/-- The defining relations of the enveloping algebra on the free algebra on the generators:
the linear relations among the matrices, and `x y - (-1)^{|x||y|} y x = [x, y]` with the super
bracket of the matrices. -/
inductive RelO (odd : Bool) (N M : ℕ) :
    FreeAlgebra K (Gen N M) → FreeAlgebra K (Gen N M) → Prop
  | lin (c : Gen N M →₀ K) :
      Finsupp.linearCombination K (mat K odd) c = 0 →
      RelO odd N M (Finsupp.linearCombination K (FreeAlgebra.ι K) c) 0
  | bracket (x y : Gen N M) (c : Gen N M →₀ K) :
      mat K odd x * mat K odd y - sgO K x y • (mat K odd y * mat K odd x)
        = Finsupp.linearCombination K (mat K odd) c →
      RelO odd N M
        (FreeAlgebra.ι K x * FreeAlgebra.ι K y
          - sgO K x y • (FreeAlgebra.ι K y * FreeAlgebra.ι K x))
        (Finsupp.linearCombination K (FreeAlgebra.ι K) c)

/-- The universal enveloping algebra of `osp(2M|2N)` (`odd = false`) or `osp(2M+1|2N)`
(`odd = true`). -/
def UO (odd : Bool) (N M : ℕ) : Type u := RingQuot (RelO K odd N M)

instance (odd : Bool) : Ring (UO K odd N M) :=
  inferInstanceAs (Ring (RingQuot (RelO K odd N M)))

instance (odd : Bool) : Algebra K (UO K odd N M) :=
  inferInstanceAs (Algebra K (RingQuot (RelO K odd N M)))

/-- A generator, as an element of the enveloping algebra. -/
def gen (odd : Bool) (x : Gen N M) : UO K odd N M :=
  RingQuot.mkAlgHom K (RelO K odd N M) (FreeAlgebra.ι K x)

end Enveloping

/-! ### Verma modules, primitive vectors, weights -/

section Verma

variable {K : Type u} [Field K] {N M : ℕ}

/-- The positive generators: the root vectors of the positive roots. -/
def IsPos : Gen N M → Prop
  | .T a b => a < b
  | .P _ _ => True
  | .Q _ _ => False
  | .Rp _ => True
  | .Rm _ => False

/-- The left ideal generated by the positive root vectors and by the `T a a - λ(T a a)`. -/
def vermaIdealO (odd : Bool) (lam : Idx N M → K) :
    Submodule (UO K odd N M) (UO K odd N M) :=
  Submodule.span (UO K odd N M)
    ({x | ∃ g : Gen N M, IsPos g ∧ x = gen K odd g} ∪
      {x | ∃ a : Idx N M, x = gen K odd (.T a a) - algebraMap K (UO K odd N M) (lam a)})

/-- The Verma module `M(λ)` of `osp`. -/
abbrev VermaO (odd : Bool) (lam : Idx N M → K) : Type u := UO K odd N M ⧸ vermaIdealO odd lam

/-- The highest weight vector of `M(λ)`. -/
def hwvO (odd : Bool) (lam : Idx N M → K) : VermaO odd lam := Submodule.Quotient.mk 1

end Verma

section Vectors

variable (K : Type u) [Field K] (odd : Bool) (N M : ℕ) {V : Type v} [AddCommGroup V]
  [Module (UO K odd N M) V]

/-- `v` is annihilated by `n⁺`: by all the positive root vectors. -/
def IsPrimitiveO (v : V) : Prop := ∀ g : Gen N M, IsPos g → gen K odd g • v = 0

/-- A singular vector: a non-zero vector annihilated by `n⁺`. -/
def IsSingularO (v : V) : Prop := v ≠ 0 ∧ IsPrimitiveO K odd N M v

variable {N M}

/-- `v` has weight `μ`: `T a a` acts on `v` by `μ(T a a)`. -/
def HasWeightO (mu : Idx N M → K) (v : V) : Prop :=
  ∀ a : Idx N M, gen K odd (.T a a) • v = algebraMap K (UO K odd N M) (mu a) • v

end Vectors

/-! ### The formula of Proposition 9; the roots `δ_s + ε_t` -/

section Formula

variable {K : Type u} [Field K] {N M : ℕ}

variable (K) in
/-- The product `T i₀ i₁ * T i₁ i₂ * ⋯` along a list of positions. -/
def chainProdO (odd : Bool) : List (Idx N M) → UO K odd N M
  | a :: b :: l => gen K odd (.T a b) * chainProdO odd (b :: l)
  | _ => 1

variable (K) in
/-- `e_J = e_{ε_t - ε_{j_p}} e_{ε_{j_p} - ε_{j_{p-1}}} ⋯ e_{ε_{j_1} - δ_s}`: the product along the
decreasing list `q, j_p, …, j_1, p`. -/
def EJO (odd : Bool) (p q : Idx N M) (J : Finset (Idx N M)) : UO K odd N M :=
  chainProdO K odd (q :: (J.sort (· ≥ ·) ++ [p]))

/-- The element `S_{-β} = ∑_J d_J e_J` of Proposition 9, `β = δ_s - ε_t`, with the scalars `d_J` of
formula (6). -/
def SO (odd : Bool) (lam : Idx N M → K) (p q : Idx N M) : UO K odd N M :=
  ∑ J ∈ (Finset.Ioo p q).powerset, dJ lam p q J • EJO K odd p q J

/-- `λ` is `β`-atypical for `β = δ_s + ε_t` (positions `p < N ≤ q`, `s = N - p`, `t = q - N + 1`):
`a_s - b_t + s + t - dim V_0 = 0`, where `dim V_0` is `2M` or `2M + 1`. -/
def AtypicalPlus (odd : Bool) (lam : Idx N M → K) (p q : Idx N M) : Prop :=
  lam p - lam q + ((N : K) - ((p : ℕ) : K)) + (((q : ℕ) : K) - (N : K) + 1)
    - (2 * (M : K) + (if odd then 1 else 0)) = 0

/-- The weight `λ - β` for `β = δ_s + ε_t`: subtract `1` at `p` and at `q`. -/
def shiftPlus (lam : Idx N M → K) (p q : Idx N M) : Idx N M → K :=
  fun i => lam i - (if i = p then 1 else 0) - (if i = q then 1 else 0)

end Formula

end OddSingularVector
