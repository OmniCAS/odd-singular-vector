/-
Trusted definitions for the exceptional Lie superalgebra `F(4)` with its distinguished Borel
subalgebra, row (i) of Table 3 of the paper (`paper/main.tex`, Section 8): simple roots
`½(δ - ε_1 - ε_2 - ε_3)`, `ε_1 - ε_2`, `ε_2 - ε_3`, `ε_3`.

This file contains everything that the statements of `Challenge/F4.lean` depend on, besides
`OddSingularVector/Defs/OSP.lean` (for the matrices of `so(7)`), `OddSingularVector/Defs/GL.lean`
and Mathlib.

## The Lie superalgebra

The even part is `so(7) ⊕ sl(2)`, the odd part is `S ⊗ ℂ²`, `S` the spin module of `so(7)`.

*The space `ℂ⁷`* has the basis `W7F = IdxO 0 3 = Option (Bool × Fin 3)` of `Defs/OSP.lean` for
`osp(7|0) = so(7)` (`N = 0`, `M = 3`, `odd = true`): `some (false, a)` (`e_a`) has weight
`ε_{a+1}`, `some (true, a)` (`e_{-a}`) has weight `-ε_{a+1}`, `none` (`e_0`) has weight `0`;
`so(7)` preserves the symmetric form `bW7F` with `bW7F(e_a, e_{-a}) = 1 = bW7F(e_0, e_0)`.

*`so(7)`* has the basis `GenB7` of 21 matrices `matB7`, the matrices `mat K true` of
`Defs/OSP.lean`: `T a b` (`ε_{a+1} - ε_{b+1}`; for `a = b` the Cartan elements), `P a b` (`a < b`,
`ε_{a+1} + ε_{b+1}`), `Q a b` (`a < b`, `-ε_{a+1} - ε_{b+1}`), `Rp a` (`ε_{a+1}`), `Rm a`
(`-ε_{a+1}`). Each of them is a wedge `u ∧ v : w ↦ bW7F(v, w) u - bW7F(u, w) v` of two basis vectors
(`wedgeB7`): `T a b = e_a ∧ e_{-b}`, `P a b = e_a ∧ e_b`, `Q a b = e_{-a} ∧ e_{-b}`,
`Rp a = e_a ∧ e_0`, `Rm a = e_{-a} ∧ e_0`.

*The spin module* `S = Λ(ℂ³)` has the basis `SpinF = (Fin 3 → Bool)` (`s a = true`: the vector
`e_a` is a factor); `s` has weight `½ ∑_a ±ε_{a+1}` (`+` for `s a = true`). With the creation
operators `c_a⁺` (`creF`, the sign `(-1)` to the number of factors before `a`), their transposes
`c_a` and the parity `(-1)^{|s|}` (`parF`), the matrices `γ(e_a) = 2 c_a⁺`, `γ(e_{-a}) = c_a`,
`γ(e_0) = (-1)^{|s|}` (`gamF`) satisfy the Clifford relation
`γ(u) γ(v) + γ(v) γ(u) = 2 bW7F(u, v)`, and `so(7)` acts by `σ(u ∧ v) = ¼ [γ(u), γ(v)]` (`spinF`).
The `so(7)`-invariant bilinear forms on `S` form a line, spanned by the symmetric form
`ω(s, t) = (-1)^{s 0 + s 2}` if `t` is the complement of `s`, `0` otherwise (`omF`).

*`sl(2)`* (of `δ`) has the basis `E`, `F`, `H`, acting on `ℂ²` with the basis `v_false = v₊`
(weight `½δ`), `v_true = v₋` (weight `-½δ`): `E v₋ = v₊`, `F v₊ = v₋`, `H v₊ = v₊`, `H v₋ = -v₋`;
`ψ(v₊, v₋) = 1 = -ψ(v₋, v₊)` (`psiF`). **Here, as in `Defs/OSP.lean`, `false` is the sign `+`.**

*The odd part* has the basis `V s d = s ⊗ v_d` (`s : SpinF`, `d : Bool`), of weight
`wt(s) ± ½δ` (`+` for `d = false`); `so(7)` acts on the first factor by `spinF`, `sl(2)` on the
second.

*The odd-odd brackets* are given by the moment maps for the trace forms:

  `[V s d, V t d'] = 4 ψ(v_d, v_{d'}) μ₇(s, t) - 3 ω(s, t) μ₂(d, d')`,

where `μ₇(s, t) ∈ so(7)` is the element `Z` with `tr(X Z) = ω(σ(X) s, t)` for all `X ∈ so(7)`
(traces of `7 × 7` matrices; `Z` exists and is unique since the trace form of `so(7)` is
non-degenerate), and `μ₂(d, d') ∈ sl(2)` is the element `Z` with `tr(A Z) = ψ(A v_d, v_{d'})` for
all `A ∈ sl(2)` (`2 × 2` matrices): `μ₂(+,+) = -E`, `μ₂(-,-) = F`, `μ₂(+,-) = μ₂(-,+) = ½ H`
(`momF`). The constants `4`, `-3` are the ones (up to a common factor) for which the super Jacobi
identity holds (checked by computation, `scripts/exceptional/f4_defs_check.py` of the project).

## The enveloping algebra

`UF4` is the free algebra on `GenF` modulo `x y - (-1)^{|x||y|} y x = [x, y]` (`RelF`). The relations
for two elements of `so(7)` and for the odd-odd brackets are stated, as in `Defs/OSP.lean`, for every
combination of the generators that satisfies the defining property of the bracket (the commutator
of the matrices, resp. the trace condition of `μ₇`); since the 21 matrices are linearly independent
and the trace form of `so(7)` is non-degenerate, this combination is unique.

## Verma modules

The positive generators (`IsPosF`) are the root vectors of the positive roots for the simple roots
`½(δ - ε_1 - ε_2 - ε_3)` (the root of `V (fun _ => false) false`), `ε_1 - ε_2` (`T 0 1`),
`ε_2 - ε_3` (`T 1 2`), `ε_3` (`Rp 2`): the positive roots `ε_i - ε_j`, `ε_i + ε_j` (`i < j`), `ε_i`
of `so(7)` (`T a b` with `a < b`, `P a b`, `Rp a`), `δ` (`E`), and the eight odd roots
`½(δ ± ε_1 ± ε_2 ± ε_3)` (the `V s false`). The Cartan subalgebra has the basis
`cartF = (T 0 0, T 1 1, T 2 2, H)`; a weight `λ` is the function `lam : Fin 4 → K` with
`lam a = λ(T a a)` (the coefficient of `ε_{a+1}`) and `lam 3 = λ(H)`; so `ε_{a+1}` is the `a`-th unit
vector and `δ = (0, 0, 0, 2)`.

An odd positive root `β = ½(δ + ∑ ±ε_{a+1})` is given by the `s : SpinF` with `s a = true` for the
signs `+`; it is the weight of `V s false` (`rootF s`), and `λ - β` is `shiftF lam s`. All eight are
isotropic.

*The hyperplane.* `formF` is the form on weights induced by the invariant form (up to a non-zero
factor): `(u, v) = 4 (u₀ v₀ + u₁ v₁ + u₂ v₂) - 3 u₃ v₃`, i.e. `(ε_i, ε_j) = δ_{ij}`,
`(δ, δ) = -3`. `ρ` is half the sum of the even positive roots minus half the sum of the odd positive
roots, `ρ = ρ_{so(7)} + ½δ - 2δ = (5/2, 3/2, 1/2, -3)` (`rhoF`). `AtypicalF lam s` is
`2 (λ + ρ, β) = (β, β)`, written in this general form as for `G(3)`; since `(β, β) = 0` it says
`(λ + ρ, β) = 0`. (The form, `ρ` and the eight linear equations are checked by computation.)
-/
import OddSingularVector.Defs.OSP
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Trace

namespace OddSingularVector

universe u v

/-- The basis of `ℂ⁷`, as for `so(7) = osp(7|0)` in `Defs/OSP.lean`. -/
abbrev W7F : Type := IdxO 0 3

/-- The basis of the spin module `Λ(ℂ³)`: `s a = true` when `e_a` is a factor. -/
abbrev SpinF : Type := Idx 0 3 → Bool

/-- The basis of `so(7)`: `T a b`, `P a b` and `Q a b` for `a < b`, `Rp a`, `Rm a`. -/
inductive GenB7 : Type
  | T (a b : Idx 0 3)
  | P (a b : Idx 0 3) (h : a < b)
  | Q (a b : Idx 0 3) (h : a < b)
  | Rp (a : Idx 0 3)
  | Rm (a : Idx 0 3)

/-- The basis of `F(4)`: `so(7)`, the `sl(2)` of `δ`, and the odd vectors `V s d = s ⊗ v_d`. -/
inductive GenF : Type
  | G (x : GenB7)
  | E
  | F
  | H
  | V (s : SpinF) (d : Bool)

/-! ### The matrices, the spin module, the forms and the moment map of `sl(2)` -/

section Data

variable (K : Type u) [Field K]

/-- The matrix of a basis element of `so(7)`, acting on `ℂ⁷`: the matrices of `Defs/OSP.lean`. -/
def matB7 : GenB7 → Matrix W7F W7F K
  | .T a b => mat K true (.T a b)
  | .P a b _ => mat K true (.P a b)
  | .Q a b _ => mat K true (.Q a b)
  | .Rp a => mat K true (.Rp a)
  | .Rm a => mat K true (.Rm a)

/-- The two basis vectors `u`, `v` with `matB7 x = u ∧ v`. -/
def wedgeB7 : GenB7 → W7F × W7F
  | .T a b => (some (false, a), some (true, b))
  | .P a b _ => (some (false, a), some (false, b))
  | .Q a b _ => (some (true, a), some (true, b))
  | .Rp a => (some (false, a), none)
  | .Rm a => (some (true, a), none)

/-- The `so(7)`-invariant symmetric form on `ℂ⁷`. -/
def bW7F : W7F → W7F → K
  | some (b, a), some (b', a') => if a = a' ∧ b ≠ b' then 1 else 0
  | none, none => 1
  | _, _ => 0

/-- The creation operator `c_a⁺` on `Λ(ℂ³)`: `s ↦ (-1)^{#{b < a | s b}} (s ∪ {a})` if `a ∉ s`,
`s ↦ 0` if `a ∈ s`. -/
def creF (a : Idx 0 3) : Matrix SpinF SpinF K := fun t s =>
  if s a = false ∧ t = Function.update s a true then
    (-1) ^ (Finset.univ.filter fun b => b < a ∧ s b = true).card
  else 0

/-- The parity `(-1)^{|s|}` on `Λ(ℂ³)`. -/
def parF : Matrix SpinF SpinF K :=
  Matrix.diagonal fun s => (-1) ^ (Finset.univ.filter fun b => s b = true).card

/-- The Clifford matrices: `γ(e_a) = 2 c_a⁺`, `γ(e_{-a}) = c_a`, `γ(e_0) = (-1)^{|s|}`. -/
def gamF : W7F → Matrix SpinF SpinF K
  | some (false, a) => (2 : K) • creF K a
  | some (true, a) => (creF K a).transpose
  | none => parF K

/-- The spin representation: `σ(u ∧ v) = ¼ [γ(u), γ(v)]`. -/
def spinF (x : GenB7) : Matrix SpinF SpinF K :=
  (4 : K)⁻¹ • (gamF K (wedgeB7 x).1 * gamF K (wedgeB7 x).2
    - gamF K (wedgeB7 x).2 * gamF K (wedgeB7 x).1)

/-- The `so(7)`-invariant symmetric form on the spin module: `ω(s, t) = (-1)^{s 0 + s 2}` if `t`
is the complement of `s`, `0` otherwise. -/
def omF (s t : SpinF) : K :=
  if t = fun a => !s a then (-1) ^ ((if s 0 then 1 else 0) + (if s 2 then 1 else 0)) else 0

/-- The symplectic form on `ℂ²`: `ψ(v₊, v₋) = 1`, `ψ(v₋, v₊) = -1` (`false` is `v₊`). -/
def psiF : Bool → Bool → K
  | false, true => 1
  | true, false => -1
  | _, _ => 0

/-- The parity of a basis element (`true` is odd). -/
def gparF : GenF → Bool
  | .V _ _ => true
  | _ => false

/-- The sign `(-1)^{|x||y|}`. -/
def sgF (x y : GenF) : K := if gparF x && gparF y then -1 else 1

/-- The sign `±1` of `v_d`: `1` for `d = false` (`v₊`), `-1` for `d = true` (`v₋`). -/
def sgnF (d : Bool) : K := if d then -1 else 1

/-- A basis element in the free algebra. -/
abbrev ιF (x : GenF) : FreeAlgebra K GenF := FreeAlgebra.ι K x

/-- The moment map of `sl(2)` for the trace form: `μ₂(+,+) = -E`, `μ₂(-,-) = F`,
`μ₂(+,-) = μ₂(-,+) = ½ H`. -/
def momF : Bool → Bool → FreeAlgebra K GenF
  | false, false => -ιF K .E
  | true, true => ιF K .F
  | _, _ => (2 : K)⁻¹ • ιF K .H

/-- `[A, V s d]` for `A` in `sl(2)`: the action on the second factor. -/
def sl2VF : GenF → Bool → SpinF → FreeAlgebra K GenF
  | .E, d, s => if d then ιF K (.V s false) else 0
  | .F, d, s => if d then 0 else ιF K (.V s true)
  | .H, d, s => sgnF K d • ιF K (.V s d)
  | _, _, _ => 0

end Data

/-! ### The enveloping algebra -/

section Enveloping

variable {K : Type u} [Field K]

variable (K) in
/-- The defining relations of `U(F(4))`: `x y - (-1)^{|x||y|} y x = [x, y]`. -/
inductive RelF : FreeAlgebra K GenF → FreeAlgebra K GenF → Prop
  /-- `[x, y]` in `so(7)`: the commutator of the matrices, written in the basis. -/
  | b7 (x y : GenB7) (c : GenB7 →₀ K) :
      matB7 K x * matB7 K y - matB7 K y * matB7 K x
        = Finsupp.linearCombination K (matB7 K) c →
      RelF (ιF K (.G x) * ιF K (.G y) - ιF K (.G y) * ιF K (.G x))
        (Finsupp.linearCombination K (fun z => ιF K (.G z)) c)
  /-- `[so(7), sl(2)] = 0`. -/
  | b7sl2 (x : GenB7) (A : GenF) (hA : A = .E ∨ A = .F ∨ A = .H) :
      RelF (ιF K (.G x) * ιF K A - ιF K A * ιF K (.G x)) 0
  /-- `sl(2)`: `[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = H`. -/
  | hE : RelF (ιF K .H * ιF K .E - ιF K .E * ιF K .H) ((2 : K) • ιF K .E)
  | hF : RelF (ιF K .H * ιF K .F - ιF K .F * ιF K .H) ((-2 : K) • ιF K .F)
  | eF : RelF (ιF K .E * ιF K .F - ιF K .F * ιF K .E) (ιF K .H)
  /-- `[X, V s d] = (σ(X) s) ⊗ v_d` for `X` in `so(7)`. -/
  | b7V (x : GenB7) (s : SpinF) (d : Bool) :
      RelF (ιF K (.G x) * ιF K (.V s d) - ιF K (.V s d) * ιF K (.G x))
        (∑ t, spinF K x t s • ιF K (.V t d))
  /-- `[A, V s d] = s ⊗ (A v_d)` for `A` in `sl(2)`. -/
  | sl2V (A : GenF) (hA : A = .E ∨ A = .F ∨ A = .H) (s : SpinF) (d : Bool) :
      RelF (ιF K A * ιF K (.V s d) - ιF K (.V s d) * ιF K A) (sl2VF K A d s)
  /-- `[V s d, V t d'] = 4 ψ(d, d') μ₇(s, t) - 3 ω(s, t) μ₂(d, d')`, where
  `μ₇(s, t) = ∑ c_z z` is characterised by `tr(X μ₇(s, t)) = ω(σ(X) s, t)` for `X ∈ so(7)`. -/
  | VV (s t : SpinF) (d d' : Bool) (c : GenB7 →₀ K) :
      (∀ y : GenB7, Matrix.trace (matB7 K y * Finsupp.linearCombination K (matB7 K) c)
        = ∑ r, spinF K y r s * omF K r t) →
      RelF (ιF K (.V s d) * ιF K (.V t d') + ιF K (.V t d') * ιF K (.V s d))
        ((4 * psiF K d d') • Finsupp.linearCombination K (fun z => ιF K (.G z)) c
          - (3 * omF K s t) • momF K d d')

variable (K) in
/-- The universal enveloping algebra of `F(4)`. -/
def UF4 : Type u := RingQuot (RelF K)

instance : Ring (UF4 K) := inferInstanceAs (Ring (RingQuot (RelF K)))

instance : Algebra K (UF4 K) := inferInstanceAs (Algebra K (RingQuot (RelF K)))

variable (K) in
/-- A basis element, as an element of the enveloping algebra. -/
def genF (x : GenF) : UF4 K := RingQuot.mkAlgHom K (RelF K) (FreeAlgebra.ι K x)

end Enveloping

/-! ### Verma modules, primitive vectors, weights -/

section Verma

variable {K : Type u} [Field K]

/-- The positive generators: the positive root vectors of `so(7)` (`T a b` with `a < b`, `P a b`,
`Rp a`), `E` (`δ`), and the `V s false` (`½(δ ± ε_1 ± ε_2 ± ε_3)`). -/
def IsPosF : GenF → Prop
  | .G (.T a b) => a < b
  | .G (.P _ _ _) => True
  | .G (.Q _ _ _) => False
  | .G (.Rp _) => True
  | .G (.Rm _) => False
  | .E => True
  | .F => False
  | .H => False
  | .V _ d => d = false

/-- The basis `(T 0 0, T 1 1, T 2 2, H)` of the Cartan subalgebra. -/
def cartF : Fin 4 → GenF := ![.G (.T 0 0), .G (.T 1 1), .G (.T 2 2), .H]

variable (K) in
/-- The left ideal generated by the positive generators and by the `cartF i - λ(cartF i)`. -/
def vermaIdealF (lam : Fin 4 → K) : Submodule (UF4 K) (UF4 K) :=
  Submodule.span (UF4 K)
    ({x | ∃ g : GenF, IsPosF g ∧ x = genF K g} ∪
      {x | ∃ i : Fin 4, x = genF K (cartF i) - algebraMap K (UF4 K) (lam i)})

/-- The Verma module `M(λ)` of `F(4)`. -/
abbrev VermaF (lam : Fin 4 → K) : Type u := UF4 K ⧸ vermaIdealF K lam

/-- The highest weight vector of `M(λ)`. -/
def hwvF (lam : Fin 4 → K) : VermaF lam := Submodule.Quotient.mk 1

variable (K) {V : Type v} [AddCommGroup V] [Module (UF4 K) V]

/-- `v` is annihilated by `n⁺`: by all the positive generators. -/
def IsPrimitiveF (v : V) : Prop := ∀ g : GenF, IsPosF g → genF K g • v = 0

variable {K} in
/-- `v` has weight `μ`: `cartF i` acts on `v` by `μ i`. -/
def HasWeightF (mu : Fin 4 → K) (v : V) : Prop :=
  ∀ i : Fin 4, genF K (cartF i) • v = algebraMap K (UF4 K) (mu i) • v

end Verma

/-! ### The hyperplanes -/

section Hyperplanes

variable {K : Type u} [Field K]

variable (K) in
/-- The odd positive root `β = ½(δ + ∑ ±ε_{a+1})` of `V s false` (`+` for `s a = true`), in
coordinates: `(±½, ±½, ±½, 1)`. -/
def rootF (s : SpinF) : Fin 4 → K :=
  ![(if s 0 then 1 else -1) / 2, (if s 1 then 1 else -1) / 2, (if s 2 then 1 else -1) / 2, 1]

/-- The weight `λ - β`. -/
def shiftF (lam : Fin 4 → K) (s : SpinF) : Fin 4 → K := fun i => lam i - rootF K s i

variable (K) in
/-- The form on weights induced by the invariant form (up to a non-zero factor):
`(ε_i, ε_j) = δ_{ij}`, `(δ, δ) = -3`. -/
def formF (u v : Fin 4 → K) : K :=
  4 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) - 3 * u 3 * v 3

variable (K) in
/-- `ρ = ρ_{so(7)} - (3/2) δ`, in coordinates. -/
def rhoF : Fin 4 → K := ![5 / 2, 3 / 2, 1 / 2, -3]

/-- `2 (λ + ρ, β) = (β, β)` for the odd root `β` of `V s false`. -/
def AtypicalF (lam : Fin 4 → K) (s : SpinF) : Prop :=
  2 * formF K (fun i => lam i + rhoF K i) (rootF K s) = formF K (rootF K s) (rootF K s)

end Hyperplanes

end OddSingularVector
