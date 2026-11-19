/-
Trusted definitions for the exceptional Lie superalgebra `G(3)` with the Borel subalgebra of the
second row of Table 3 of the paper (`paper/main.tex`, Section 8): simple roots `δ + ε_3`, `ε_1`,
`ε_2 - ε_1` (with `ε_1 + ε_2 + ε_3 = 0`).

This file contains everything that the statements of `Challenge/G3.lean` depend on, besides
`OddSingularVector/Defs/OSP.lean` (for the matrices of `so(7)`), `OddSingularVector/Defs/GL.lean`
and Mathlib.

## The Lie superalgebra

The even part is `G_2 ⊕ sl(2)`, the odd part is `ℂ⁷ ⊗ ℂ²`.

*The space `ℂ⁷`* has the basis `W7 = IdxO 0 3 = Option (Bool × Fin 3)` of `Defs/OSP.lean` for
`osp(7|0) = so(7)` (`N = 0`, `M = 3`, `odd = true`): `some (false, a)` has weight `ε_{a+1}`,
`some (true, a)` has weight `-ε_{a+1}`, `none` has weight `0`; `so(7)` preserves the symmetric form
`bW7` with `bW7(some (false, a), some (true, a)) = 1 = bW7(none, none)`.

*`G_2`* is the subalgebra of `so(7)` spanned by the 14 matrices `matG2` (`GenG2`), written with the
matrices `mat K true` of `Defs/OSP.lean`:

* `L a b` (`a ≠ b`) `= T a b`, of weight `ε_{a+1} - ε_{b+1}` (the long roots; they span `sl(3)`);
* `S false a = Rp a + Q (a+1) (a+2)`, of weight `ε_{a+1}`, and
  `S true a = Rm a + ½ P (a+1) (a+2)`, of weight `-ε_{a+1}` (the short roots; `a+1`, `a+2` modulo
  `3`);
* `K 0 = 2 T 0 0 - T 1 1 - T 2 2` and `K 1 = T 1 1 - T 0 0`, the coroots of the simple roots `ε_1`
  and `ε_2 - ε_1` of `G_2`.

(These 14 matrices are linearly independent, preserve `bW7` and are closed under the commutator;
their span is the stabiliser of a 3-form on `ℂ⁷`, of dimension 14, i.e. `G_2`. Checked by
computation, `scripts/exceptional/g3_defs_check.py` of the project.)

*`sl(2)`* (of `δ`) has the basis `E`, `F`, `H`, acting on `ℂ²` with the basis `v_false = v₊`
(weight `δ`), `v_true = v₋` (weight `-δ`): `E v₋ = v₊`, `F v₊ = v₋`, `H v₊ = v₊`, `H v₋ = -v₋`; the
symplectic form is `ψ(v₊, v₋) = 1 = -ψ(v₋, v₊)` (`psiG`). **Here, as in `Defs/OSP.lean`, `false` is
the sign `+`.**

*The odd part* has the basis `V p d = e_p ⊗ v_d` (`p : W7`, `d : Bool`), of weight
`wt(e_p) ± δ` (`+` for `d = false`); `G_2` acts on the first factor by the matrices, `sl(2)` on the
second.

*The odd-odd brackets* are given by the moment maps for the trace forms:

  `[V p d, V q d'] = 3 ψ(v_d, v_{d'}) μ₇(p, q) - 2 bW7(e_p, e_q) μ₂(d, d')`,

where `μ₇(p, q) ∈ G_2` is the element `Z` with `tr(X Z) = bW7(X e_p, e_q)` for all `X ∈ G_2`
(traces of `7 × 7` matrices; `Z` exists and is unique since the trace form of `G_2` is
non-degenerate), and `μ₂(d, d') ∈ sl(2)` is the element `Z` with `tr(A Z) = ψ(A v_d, v_{d'})` for
all `A ∈ sl(2)` (`2 × 2` matrices): `μ₂(+,+) = -E`, `μ₂(-,-) = F`, `μ₂(+,-) = μ₂(-,+) = ½ H`
(`momG`). The constants `3`, `-2` are the ones (up to a common factor) for which the super Jacobi
identity holds (checked by computation).

## The enveloping algebra

`UG` is the free algebra on `GenG` modulo `x y - (-1)^{|x||y|} y x = [x, y]` (`RelG`). The relations
for two elements of `G_2` and for the odd-odd brackets are stated, as in `Defs/OSP.lean`, for every
combination of the generators that satisfies the defining property of the bracket (the commutator
of the matrices, resp. the trace condition of `μ₇`); since the 14 matrices are linearly independent
and the trace form of `G_2` is non-degenerate, this combination is unique.

## Verma modules

The positive generators (`IsPosG`) are the root vectors of the positive roots for the simple roots
`δ + ε_3` (the root of `V (some (false, 2)) false`), `ε_1` (`S false 0`), `ε_2 - ε_1` (`L 1 0`): the
positive roots `ε_1, ε_2, -ε_3, ε_2 - ε_1, ε_1 - ε_3, ε_2 - ε_3` of `G_2`, `2δ` (`E`), and the
seven odd roots `δ + μ`, `μ ∈ {0, ±ε_1, ±ε_2, ±ε_3}` (the `V p false`). The Cartan subalgebra has
the basis `cartG = (K 0, K 1, H)`; a weight `λ` is the function `lam : Fin 3 → K` with
`lam 0 = λ(K 0)`, `lam 1 = λ(K 1)`, `lam 2 = λ(H)`. In these coordinates (`epsG`)
`ε_1 = (2, -1, 0)`, `ε_2 = (-1, 1, 0)`, `ε_3 = (-1, 0, 0)`, `δ = (0, 0, 1)`.

An odd positive root `β = δ + μ` is given by the `p : W7` with `μ` the weight of `e_p`; it is the
weight of `V p false` (`rootG p`), and `λ - β` is `shiftG lam p`. One of them, `β = δ` (`p = none`),
is not isotropic: `2δ` is a root.

*The hyperplane.* `formG` is the form on weights induced by the invariant form (up to a non-zero
factor): `(u, v) = 2 u₂ v₂ - 2 u₀ v₀ - 3 (u₀ v₁ + u₁ v₀) - 6 u₁ v₁`. `ρ` is half the sum of the even
positive roots minus half the sum of the odd positive roots, `ρ = ρ_{G_2} - (5/2) δ = (1, 1, -5/2)`
(`rhoG`). `AtypicalG lam p` is `2 (λ + ρ, β) = (β, β)`, in this general form, which for `β = δ`
reads `λ(H) = 3` and for the isotropic roots `(λ + ρ, β) = 0`. (The form, `ρ` and the seven linear
equations are checked by computation.)
-/
import OddSingularVector.Defs.OSP
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Trace

namespace OddSingularVector

universe u v

/-- The basis of `ℂ⁷`, as for `so(7) = osp(7|0)` in `Defs/OSP.lean`. -/
abbrev W7 : Type := IdxO 0 3

/-- The basis of `G_2`: long root vectors `L a b` (`a ≠ b`), short root vectors `S b a`, and the
Cartan elements `K 0`, `K 1`. -/
inductive GenG2 : Type
  | L (a b : Idx 0 3) (h : a ≠ b)
  | S (b : Bool) (a : Idx 0 3)
  | K (j : Fin 2)

/-- The basis of `G(3)`: `G_2`, the `sl(2)` of `δ`, and the odd vectors `V p d = e_p ⊗ v_d`. -/
inductive GenG : Type
  | G (x : GenG2)
  | E
  | F
  | H
  | V (p : W7) (d : Bool)

/-! ### The matrices, the forms and the moment map of `sl(2)` -/

section Data

variable (K : Type u) [Field K]

/-- The matrix of a basis element of `G_2`, acting on `ℂ⁷`, in terms of the matrices of `so(7)`
of `Defs/OSP.lean`. -/
def matG2 : GenG2 → Matrix W7 W7 K
  | .L a b _ => mat K true (.T a b)
  | .S false a => mat K true (.Rp a) + mat K true (.Q (a + 1) (a + 2))
  | .S true a => mat K true (.Rm a) + (2 : K)⁻¹ • mat K true (.P (a + 1) (a + 2))
  | .K 0 => (2 : K) • mat K true (.T 0 0) - mat K true (.T 1 1) - mat K true (.T 2 2)
  | .K 1 => mat K true (.T 1 1) - mat K true (.T 0 0)

/-- The `so(7)`-invariant symmetric form on `ℂ⁷`. -/
def bW7 : W7 → W7 → K
  | some (b, a), some (b', a') => if a = a' ∧ b ≠ b' then 1 else 0
  | none, none => 1
  | _, _ => 0

/-- The symplectic form on `ℂ²`: `ψ(v₊, v₋) = 1`, `ψ(v₋, v₊) = -1` (`false` is `v₊`). -/
def psiG : Bool → Bool → K
  | false, true => 1
  | true, false => -1
  | _, _ => 0

/-- The parity of a basis element (`true` is odd). -/
def gparG : GenG → Bool
  | .V _ _ => true
  | _ => false

/-- The sign `(-1)^{|x||y|}`. -/
def sgG (x y : GenG) : K := if gparG x && gparG y then -1 else 1

/-- The sign `±1` of `v_d`: `1` for `d = false` (`v₊`), `-1` for `d = true` (`v₋`). -/
def sgnG (d : Bool) : K := if d then -1 else 1

/-- A basis element in the free algebra. -/
abbrev ιG (x : GenG) : FreeAlgebra K GenG := FreeAlgebra.ι K x

/-- The moment map of `sl(2)` for the trace form: `μ₂(+,+) = -E`, `μ₂(-,-) = F`,
`μ₂(+,-) = μ₂(-,+) = ½ H`. -/
def momG : Bool → Bool → FreeAlgebra K GenG
  | false, false => -ιG K .E
  | true, true => ιG K .F
  | _, _ => (2 : K)⁻¹ • ιG K .H

/-- `[A, V p d]` for `A` in `sl(2)`: the action on the second factor. -/
def sl2V : GenG → Bool → W7 → FreeAlgebra K GenG
  | .E, d, p => if d then ιG K (.V p false) else 0
  | .F, d, p => if d then 0 else ιG K (.V p true)
  | .H, d, p => sgnG K d • ιG K (.V p d)
  | _, _, _ => 0

end Data

/-! ### The enveloping algebra -/

section Enveloping

variable {K : Type u} [Field K]

variable (K) in
/-- The defining relations of `U(G(3))`: `x y - (-1)^{|x||y|} y x = [x, y]`. -/
inductive RelG : FreeAlgebra K GenG → FreeAlgebra K GenG → Prop
  /-- `[x, y]` in `G_2`: the commutator of the matrices, written in the basis. -/
  | g2 (x y : GenG2) (c : GenG2 →₀ K) :
      matG2 K x * matG2 K y - matG2 K y * matG2 K x
        = Finsupp.linearCombination K (matG2 K) c →
      RelG (ιG K (.G x) * ιG K (.G y) - ιG K (.G y) * ιG K (.G x))
        (Finsupp.linearCombination K (fun z => ιG K (.G z)) c)
  /-- `[G_2, sl(2)] = 0`. -/
  | g2sl2 (x : GenG2) (A : GenG) (hA : A = .E ∨ A = .F ∨ A = .H) :
      RelG (ιG K (.G x) * ιG K A - ιG K A * ιG K (.G x)) 0
  /-- `sl(2)`: `[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = H`. -/
  | hE : RelG (ιG K .H * ιG K .E - ιG K .E * ιG K .H) ((2 : K) • ιG K .E)
  | hF : RelG (ιG K .H * ιG K .F - ιG K .F * ιG K .H) ((-2 : K) • ιG K .F)
  | eF : RelG (ιG K .E * ιG K .F - ιG K .F * ιG K .E) (ιG K .H)
  /-- `[X, V p d] = (X e_p) ⊗ v_d` for `X` in `G_2`. -/
  | g2V (x : GenG2) (p : W7) (d : Bool) :
      RelG (ιG K (.G x) * ιG K (.V p d) - ιG K (.V p d) * ιG K (.G x))
        (∑ q, matG2 K x q p • ιG K (.V q d))
  /-- `[A, V p d] = e_p ⊗ (A v_d)` for `A` in `sl(2)`. -/
  | sl2V (A : GenG) (hA : A = .E ∨ A = .F ∨ A = .H) (p : W7) (d : Bool) :
      RelG (ιG K A * ιG K (.V p d) - ιG K (.V p d) * ιG K A) (sl2V K A d p)
  /-- `[V p d, V q d'] = 3 ψ(d, d') μ₇(p, q) - 2 bW7(p, q) μ₂(d, d')`, where
  `μ₇(p, q) = ∑ c_z z` is characterised by `tr(X μ₇(p, q)) = bW7(X e_p, e_q)` for `X ∈ G_2`. -/
  | VV (p q : W7) (d d' : Bool) (c : GenG2 →₀ K) :
      (∀ y : GenG2, Matrix.trace (matG2 K y * Finsupp.linearCombination K (matG2 K) c)
        = ∑ r, matG2 K y r p * bW7 K r q) →
      RelG (ιG K (.V p d) * ιG K (.V q d') + ιG K (.V q d') * ιG K (.V p d))
        ((3 * psiG K d d') • Finsupp.linearCombination K (fun z => ιG K (.G z)) c
          - (2 * bW7 K p q) • momG K d d')

variable (K) in
/-- The universal enveloping algebra of `G(3)`. -/
def UG : Type u := RingQuot (RelG K)

instance : Ring (UG K) := inferInstanceAs (Ring (RingQuot (RelG K)))

instance : Algebra K (UG K) := inferInstanceAs (Algebra K (RingQuot (RelG K)))

variable (K) in
/-- A basis element, as an element of the enveloping algebra. -/
def genG (x : GenG) : UG K := RingQuot.mkAlgHom K (RelG K) (FreeAlgebra.ι K x)

end Enveloping

/-! ### Verma modules, primitive vectors, weights -/

section Verma

variable {K : Type u} [Field K]

/-- The positive generators: the positive root vectors of `G_2` (`ε_1`, `ε_2`, `-ε_3`, `ε_2 - ε_1`,
`ε_1 - ε_3`, `ε_2 - ε_3`), `E` (`2δ`), and the `V p false` (`δ + μ`). -/
def IsPosG : GenG → Prop
  | .G (.L a b _) => (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2)
  | .G (.S b a) => (b = false ∧ a ≠ 2) ∨ (b = true ∧ a = 2)
  | .G (.K _) => False
  | .E => True
  | .F => False
  | .H => False
  | .V _ d => d = false

/-- The basis `(K 0, K 1, H)` of the Cartan subalgebra. -/
def cartG : Fin 3 → GenG := ![.G (.K 0), .G (.K 1), .H]

variable (K) in
/-- The left ideal generated by the positive generators and by the `cartG i - λ(cartG i)`. -/
def vermaIdealG (lam : Fin 3 → K) : Submodule (UG K) (UG K) :=
  Submodule.span (UG K)
    ({x | ∃ g : GenG, IsPosG g ∧ x = genG K g} ∪
      {x | ∃ i : Fin 3, x = genG K (cartG i) - algebraMap K (UG K) (lam i)})

/-- The Verma module `M(λ)` of `G(3)`. -/
abbrev VermaG (lam : Fin 3 → K) : Type u := UG K ⧸ vermaIdealG K lam

/-- The highest weight vector of `M(λ)`. -/
def hwvG (lam : Fin 3 → K) : VermaG lam := Submodule.Quotient.mk 1

variable (K) {V : Type v} [AddCommGroup V] [Module (UG K) V]

/-- `v` is annihilated by `n⁺`: by all the positive generators. -/
def IsPrimitiveG (v : V) : Prop := ∀ g : GenG, IsPosG g → genG K g • v = 0

variable {K} in
/-- `v` has weight `μ`: `cartG i` acts on `v` by `μ i`. -/
def HasWeightG (mu : Fin 3 → K) (v : V) : Prop :=
  ∀ i : Fin 3, genG K (cartG i) • v = algebraMap K (UG K) (mu i) • v

end Verma

/-! ### The hyperplanes -/

section Hyperplanes

variable {K : Type u} [Field K]

variable (K) in
/-- The coordinates `(λ(K 0), λ(K 1), λ(H))` of `ε_{a+1}`. -/
def epsG : Idx 0 3 → Fin 3 → K := ![![2, -1, 0], ![-1, 1, 0], ![-1, 0, 0]]

variable (K) in
/-- The odd positive root `β = δ + μ` of `V p false`, `μ` the weight of `e_p`, in coordinates. -/
def rootG : W7 → Fin 3 → K
  | some (false, a) => fun i => epsG K a i + ![0, 0, 1] i
  | some (true, a) => fun i => -epsG K a i + ![0, 0, 1] i
  | none => ![0, 0, 1]

/-- The weight `λ - β`. -/
def shiftG (lam : Fin 3 → K) (p : W7) : Fin 3 → K := fun i => lam i - rootG K p i

variable (K) in
/-- The form on weights induced by the invariant form (up to a non-zero factor). -/
def formG (u v : Fin 3 → K) : K :=
  2 * u 2 * v 2 - 2 * u 0 * v 0 - 3 * (u 0 * v 1 + u 1 * v 0) - 6 * u 1 * v 1

variable (K) in
/-- `ρ = ρ_{G_2} - (5/2) δ`, in coordinates. -/
def rhoG : Fin 3 → K := ![1, 1, -5 / 2]

/-- `2 (λ + ρ, β) = (β, β)` for the odd root `β = δ + μ` of `V p false`. -/
def AtypicalG (lam : Fin 3 → K) (p : W7) : Prop :=
  2 * formG K (fun i => lam i + rhoG K i) (rootG K p) = formG K (rootG K p) (rootG K p)

end Hyperplanes

end OddSingularVector
