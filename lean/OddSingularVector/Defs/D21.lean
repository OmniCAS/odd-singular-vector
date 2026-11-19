/-
Trusted definitions for the exceptional Lie superalgebra `D(2,1;α)` with the Borel subalgebra
of the first row of Table 3 of the paper (`paper/main.tex`, Section 8): simple roots
`ε_1 - ε_2 - ε_3`, `2ε_2`, `2ε_3`.

This file contains everything that the statements of `Challenge/D21.lean` depend on, besides
Mathlib. It does not use the other files of `Defs/`.

## The Lie superalgebra

It is given by a basis (`GenD`) and the brackets of the basis elements (`brD`).

*The even part* is `sl(2) ⊕ sl(2) ⊕ sl(2)`. The copy number `i : Fin 3` belongs to `ε_{i+1}`
(`i = 0, 1, 2` stand for `ε_1, ε_2, ε_3`) and has the basis `E i`, `F i`, `H i` with
`[H i, E i] = 2 E i`, `[H i, F i] = -2 F i`, `[E i, F i] = H i`; different copies commute.

*The odd part* is `ℂ² ⊗ ℂ² ⊗ ℂ²`. On `ℂ²` take the basis `v₊`, `v₋` with `H v₊ = v₊`,
`H v₋ = -v₋`, `E v₋ = v₊`, `F v₊ = v₋`, `E v₊ = F v₋ = 0`, and write `v_true = v₊`,
`v_false = v₋`. The basis of the odd part is `V s = v_{s 0} ⊗ v_{s 1} ⊗ v_{s 2}`
(`s : Fin 3 → Bool`), and the copy `i` of `sl(2)` acts on the factor number `i`:
`[x, V s]` for `x = E i, F i, H i` is `x` applied to the `i`-th factor.

*The odd-odd brackets* are

  `[V s, V t] = ∑_i c_i (∏_{j ≠ i} ψ(s j, t j)) μ_i(s i, t i)`,

where `ψ` is the symplectic form on `ℂ²` with `ψ(v₊, v₋) = 1 = -ψ(v₋, v₊)` (`psiD`), `μ_i` is
the moment map of the copy `i`, `μ_i(u, w) = (z ↦ ψ(u, z) w + ψ(w, z) u)`, that is
`μ_i(v₊, v₊) = 2 E i`, `μ_i(v₋, v₋) = -2 F i`, `μ_i(v₊, v₋) = μ_i(v₋, v₊) = -H i` (`momD`), and

  `(c_0, c_1, c_2) = (-(1 + α), 1, α)`   (`cD`).

The super Jacobi identity holds for every `α` (with free constants `c_i`, the Jacobi identities
of three odd elements say exactly `c_0 + c_1 + c_2 = 0`). For `α ≠ 0, -1` this is `D(2,1;α)` as
in Section 8.1 of the paper: the even roots are `±2ε_i` and the odd roots `±ε_1 ± ε_2 ± ε_3`,
the weight of `V s` being `∑_i (±ε_{i+1})` with the sign `+` when `s i = true`, where
`ε_{i+1}(H j) = δ_{ij}`; the even supersymmetric invariant forms are the multiples of one
non-degenerate form, which on `H i` is proportional to `1 / c_i`, so that
`(ε_1, ε_1) : (ε_2, ε_2) : (ε_3, ε_3) = -(1+α) : 1 : α`. (These facts are checked by computation,
`scripts/exceptional/d21_defs_check.py` of the project; nothing below depends on them.)

## The enveloping algebra

`UD α` is the free algebra on `GenD` modulo `x y - (-1)^{|x||y|} y x = [x, y]` for all basis
elements `x`, `y` (`RelD`); the odd basis elements are the `V s` (`gparD`). The `GenD` are a
basis of the Lie superalgebra, so there are no linear relations to impose.

## Verma modules

The positive generators (`IsPosD`) are the root vectors of the positive roots for the simple
roots `ε_1 - ε_2 - ε_3` (the root of `V ![true, false, false]`), `2ε_2` (`E 1`) and `2ε_3`
(`E 2`): `E 0`, `E 1`, `E 2` (the roots `2ε_1`, `2ε_2`, `2ε_3`) and the `V s` with
`s 0 = true` (the odd positive roots `ε_1 ± ε_2 ± ε_3`). A weight
`λ = λ_1 ε_1 + λ_2 ε_2 + λ_3 ε_3` is the function `lam` on `Fin 3` with
`lam i = λ(H i) = λ_{i+1}`. `VermaD α lam`, `hwvD`, `IsPrimitiveD` (annihilated by all positive
generators) and `HasWeightD` are defined as for `gl(m|n)` and `osp`.

An odd positive root `β = ε_1 ± ε_2 ± ε_3` is given by the `s : Fin 3 → Bool` with `s 0 = true`
such that `β` is the weight of `V s`, so `β(H i) = sgnD (s i)`; then `λ - β` is `shiftD lam s`.

*The hyperplane.* `ρ` is half the sum of the even positive roots minus half the sum of the odd
positive roots: `ρ = (ε_1 + ε_2 + ε_3) - 2ε_1 = -ε_1 + ε_2 + ε_3` (`rhoD`). Since
`(ε_{i+1}, ε_{j+1})` is proportional to `δ_{ij} c_i`, `(β, β)` is proportional to
`c_0 + c_1 + c_2 = 0`, and `2 (λ + ρ, β) = (β, β)` reads

  `∑_i c_i (λ(H i) + ρ(H i)) β(H i) = 0`,

that is `-(1 + α)(λ_1 - 1) ± (λ_2 + 1) ± α (λ_3 + 1) = 0` (`AtypicalD`).

## The vector of Definition 8.6

`[g_0, g_0]` is the sum of the copies `1` and `2` of `sl(2)` (those of `ε_2`, `ε_3`); the copy
`0` (of `ε_1`) has `E 0` in degree `2` and `F 0` in degree `-2`. Let
`Ω_i = E i F i + F i E i + ½ H i²` be the Casimir element of the copy `i` for the trace form of
`ℂ²` (`casD`); it acts on a highest weight vector on which `H i` acts by `m` by `m (m + 2) / 2`
(`cvalD`). For `β` as above, the weights `μ ≠ -β` of `g_{-1}` with `μ + β` a sum of positive
roots of the copy `i` (`i = 1, 2`) are: `-β + 2ε_{i+1}` if `s i = true`, and none otherwise; on
it `H i` acts in `M(λ)` by `(λ - β + 2ε_{i+1})(H i) = lam i + 1`. So Definition 8.6 reads

  `W(λ) = (Ω_1 - c(lam 1 + 1))^{[s 1]} (Ω_2 - c(lam 2 + 1))^{[s 2]} f_β v_λ⁺`,

with `f_β = V (fun i => !s i)`, the root vector of `-β` (`WD`, `facD`). The paper uses the
Casimir element of the restriction of the invariant form, which is `c_i` times `Ω_i` up to a
common non-zero factor, with the eigenvalues changed accordingly; for `α ≠ 0` its `W(λ)` is a
non-zero constant multiple of `WD α lam s` applied to `v_λ⁺`.
-/
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

namespace OddSingularVector

universe u v

/-- The basis of `D(2,1;α)`: `E i`, `F i`, `H i` for the copy `i` of `sl(2)` (that of `ε_{i+1}`)
and the odd vectors `V s = v_{s 0} ⊗ v_{s 1} ⊗ v_{s 2}`. -/
inductive GenD : Type
  | E (i : Fin 3)
  | F (i : Fin 3)
  | H (i : Fin 3)
  | V (s : Fin 3 → Bool)
  deriving DecidableEq

/-! ### The brackets and the enveloping algebra -/

section Enveloping

variable (K : Type u) [Field K]

/-- The parity of a basis element (`true` is odd): the `V s` are odd. -/
def gparD : GenD → Bool
  | .V _ => true
  | _ => false

/-- The sign `(-1)^{|x||y|}`. -/
def sgD (x y : GenD) : K := if gparD x && gparD y then -1 else 1

/-- The weight `±1` of `v_b`: `1` for `b = true` (`v₊`), `-1` for `b = false` (`v₋`). -/
def sgnD (b : Bool) : K := if b then 1 else -1

/-- The symplectic form on `ℂ²`: `ψ(v₊, v₋) = 1`, `ψ(v₋, v₊) = -1`,
`ψ(v₊, v₊) = ψ(v₋, v₋) = 0`. -/
def psiD : Bool → Bool → K
  | true, false => 1
  | false, true => -1
  | _, _ => 0

/-- The constants of the odd-odd brackets: `(c_0, c_1, c_2) = (-(1 + α), 1, α)`. -/
def cD (α : K) : Fin 3 → K := ![-(1 + α), 1, α]

/-- A basis element in the free algebra. -/
abbrev ιD (x : GenD) : FreeAlgebra K GenD := FreeAlgebra.ι K x

/-- The moment map of the copy `i` of `sl(2)`: `μ_i(v₊, v₊) = 2 E i`, `μ_i(v₋, v₋) = -2 F i`,
`μ_i(v₊, v₋) = μ_i(v₋, v₊) = -H i`. -/
def momD (i : Fin 3) : Bool → Bool → FreeAlgebra K GenD
  | true, true => (2 : K) • ιD K (.E i)
  | false, false => (-2 : K) • ιD K (.F i)
  | _, _ => -ιD K (.H i)

/-- The bracket `[x, y]` of two basis elements, a linear combination of basis elements. -/
def brD (α : K) : GenD → GenD → FreeAlgebra K GenD
  | .H _, .H _ => 0
  | .H i, .E j => if i = j then (2 : K) • ιD K (.E j) else 0
  | .H i, .F j => if i = j then (-2 : K) • ιD K (.F j) else 0
  | .E i, .H j => if i = j then (-2 : K) • ιD K (.E i) else 0
  | .F i, .H j => if i = j then (2 : K) • ιD K (.F i) else 0
  | .E i, .F j => if i = j then ιD K (.H i) else 0
  | .F i, .E j => if i = j then -ιD K (.H i) else 0
  | .E _, .E _ => 0
  | .F _, .F _ => 0
  | .H i, .V s => sgnD K (s i) • ιD K (.V s)
  | .E i, .V s => if s i then 0 else ιD K (.V (Function.update s i true))
  | .F i, .V s => if s i then ιD K (.V (Function.update s i false)) else 0
  | .V s, .H i => -(sgnD K (s i) • ιD K (.V s))
  | .V s, .E i => if s i then 0 else -ιD K (.V (Function.update s i true))
  | .V s, .F i => if s i then -ιD K (.V (Function.update s i false)) else 0
  | .V s, .V t => ∑ i : Fin 3,
      (cD K α i * ∏ j ∈ Finset.univ.erase i, psiD K (s j) (t j)) • momD K i (s i) (t i)

variable {K}

/-- The defining relations of the enveloping algebra: `x y - (-1)^{|x||y|} y x = [x, y]` for all
basis elements `x`, `y`. -/
inductive RelD (α : K) : FreeAlgebra K GenD → FreeAlgebra K GenD → Prop
  | bracket (x y : GenD) :
      RelD α (ιD K x * ιD K y - sgD K x y • (ιD K y * ιD K x)) (brD K α x y)

/-- The universal enveloping algebra of `D(2,1;α)`. -/
def UD (α : K) : Type u := RingQuot (RelD α)

instance (α : K) : Ring (UD α) := inferInstanceAs (Ring (RingQuot (RelD α)))

instance (α : K) : Algebra K (UD α) := inferInstanceAs (Algebra K (RingQuot (RelD α)))

/-- A basis element, as an element of the enveloping algebra. -/
def genD (α : K) (x : GenD) : UD α := RingQuot.mkAlgHom K (RelD α) (FreeAlgebra.ι K x)

end Enveloping

/-! ### Verma modules, primitive vectors, weights -/

section Verma

variable {K : Type u} [Field K]

/-- The positive generators: `E 0`, `E 1`, `E 2` and the `V s` with `s 0 = true`. -/
def IsPosD : GenD → Prop
  | .E _ => True
  | .F _ => False
  | .H _ => False
  | .V s => s 0 = true

/-- The left ideal generated by the positive generators and by the `H i - λ(H i)`. -/
def vermaIdealD (α : K) (lam : Fin 3 → K) : Submodule (UD α) (UD α) :=
  Submodule.span (UD α)
    ({x | ∃ g : GenD, IsPosD g ∧ x = genD α g} ∪
      {x | ∃ i : Fin 3, x = genD α (.H i) - algebraMap K (UD α) (lam i)})

/-- The Verma module `M(λ)` of `D(2,1;α)`. -/
abbrev VermaD (α : K) (lam : Fin 3 → K) : Type u := UD α ⧸ vermaIdealD α lam

/-- The highest weight vector of `M(λ)`. -/
def hwvD (α : K) (lam : Fin 3 → K) : VermaD α lam := Submodule.Quotient.mk 1

variable (α : K) {V : Type v} [AddCommGroup V] [Module (UD α) V]

/-- `v` is annihilated by `n⁺`: by all the positive generators. -/
def IsPrimitiveD (v : V) : Prop := ∀ g : GenD, IsPosD g → genD α g • v = 0

/-- `v` has weight `μ`: `H i` acts on `v` by `μ(H i)`. -/
def HasWeightD (mu : Fin 3 → K) (v : V) : Prop :=
  ∀ i : Fin 3, genD α (.H i) • v = algebraMap K (UD α) (mu i) • v

end Verma

/-! ### The hyperplanes and the vector of Definition 8.6 -/

section Formula

variable {K : Type u} [Field K]

/-- The weight `λ - β` for the odd root `β` of `V s`: `(λ - β)(H i) = λ(H i) - sgnD (s i)`. -/
def shiftD (lam : Fin 3 → K) (s : Fin 3 → Bool) : Fin 3 → K := fun i => lam i - sgnD K (s i)

variable (K) in
/-- `ρ = -ε_1 + ε_2 + ε_3`, as the function `i ↦ ρ(H i)`. -/
def rhoD : Fin 3 → K := ![-1, 1, 1]

/-- `2 (λ + ρ, β) = (β, β)` for the odd root `β` of `V s`:
`∑_i c_i (λ(H i) + ρ(H i)) β(H i) = 0`. -/
def AtypicalD (α : K) (lam : Fin 3 → K) (s : Fin 3 → Bool) : Prop :=
  ∑ i : Fin 3, cD K α i * (lam i + rhoD K i) * sgnD K (s i) = 0

/-- The Casimir element `E i F i + F i E i + ½ H i²` of the copy `i` of `sl(2)`. -/
def casD (α : K) (i : Fin 3) : UD α :=
  genD α (.E i) * genD α (.F i) + genD α (.F i) * genD α (.E i)
    + (2 : K)⁻¹ • (genD α (.H i) * genD α (.H i))

/-- The eigenvalue `m (m + 2) / 2` of `casD` on a highest weight vector on which `H i` acts
by `m`. -/
def cvalD (m : K) : K := m * (m + 2) / 2

/-- The factor of the copy `i` in Definition 8.6: `Ω_i - c(λ(H i) + 1)` if `s i = true`, and `1`
otherwise. -/
def facD (α : K) (lam : Fin 3 → K) (s : Fin 3 → Bool) (i : Fin 3) : UD α :=
  if s i = true then casD α i - algebraMap K (UD α) (cvalD (lam i + 1)) else 1

/-- The element of Definition 8.6 for the odd root `β` of `V s`:
`W(λ) = facD 1 * facD 2 * f_β` with `f_β = V (fun i => !s i)`; the vector is `W(λ) v_λ⁺`. -/
def WD (α : K) (lam : Fin 3 → K) (s : Fin 3 → Bool) : UD α :=
  facD α lam s 1 * facD α lam s 2 * genD α (.V (fun i => !s i))

end Formula

end OddSingularVector
