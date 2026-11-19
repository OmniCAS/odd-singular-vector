/-
The structure constants of `D(2,1;α)` and its adjoint matrices.

* `Fintype GenD`, from the explicit list `allD` of the 17 basis elements (`evD`: the nine even
  ones, `odD`: the eight odd ones), and `sum_genD`: a sum over `GenD` is a sum over the four
  constructors. The list sits behind an irreducible definition (`univLD`), so that sums over
  `GenD` are never unfolded by definitional unfolding; finite checks over `GenD` go through
  `allD` and `mem_allD` (`decide` on `∀ x : GenD, _` does not reduce).
* `bcD α x y z`, the coefficient of `z` in `[x, y]`, written like `brD` with `ιD K t` replaced by
  `if z = t then 1 else 0`; `brD_eq_sum`: `brD K α x y = ∑ z, bcD α x y z • ι z`.
* `adD α x`, the matrix of `ad x` (`adD α x w u = bcD α x u w`).
* `bPD`, `bQD`: integer tables with `bcD α x y z = bPD x y z + bQD x y z * α` (`bcD_eq`), written
  so that the kernel evaluates them quickly; they are used for the finite checks (parity, super
  antisymmetry, and the super Jacobi identity in `D21/Jacobi*.lean`).
-/
import OddSingularVector.Defs.D21
import Mathlib.Tactic

namespace OddSingularVector

open Finset

universe u

/-! ### The basis as an explicit list -/

/-- The function `![a, b, c]`, in a form that the kernel evaluates quickly. -/
def bvD (a b c : Bool) : Fin 3 → Bool :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c

theorem bvD_eq (s : Fin 3 → Bool) : bvD (s 0) (s 1) (s 2) = s := by
  funext i
  fin_cases i <;> rfl

theorem exists_bvD (s : Fin 3 → Bool) : ∃ a b c, s = bvD a b c :=
  ⟨s 0, s 1, s 2, (bvD_eq s).symm⟩

/-- The even basis elements. -/
def evD : List GenD := [.E 0, .E 1, .E 2, .F 0, .F 1, .F 2, .H 0, .H 1, .H 2]

/-- The odd basis elements. -/
def odD : List GenD :=
  [.V (bvD true true true), .V (bvD true true false), .V (bvD true false true),
    .V (bvD true false false), .V (bvD false true true), .V (bvD false true false),
    .V (bvD false false true), .V (bvD false false false)]

/-- All basis elements. -/
def allD : List GenD := evD ++ odD

/-- The basis elements of parity `p`. -/
def LpD (p : Bool) : List GenD := if p then odD else evD

theorem mem_LpD (x : GenD) : x ∈ LpD (gparD x) := by
  cases x with
  | E i => fin_cases i <;> simp [LpD, evD, gparD]
  | F i => fin_cases i <;> simp [LpD, evD, gparD]
  | H i => fin_cases i <;> simp [LpD, evD, gparD]
  | V s =>
    obtain ⟨a, b, c, rfl⟩ := exists_bvD s
    cases a <;> cases b <;> cases c <;> simp [LpD, odD, gparD]

theorem gparD_of_mem_LpD {p : Bool} {x : GenD} (h : x ∈ LpD p) : gparD x = p := by
  have key : ∀ y ∈ LpD p, gparD y = p := by cases p <;> decide
  exact key x h

theorem mem_allD (x : GenD) : x ∈ allD := by
  have h := mem_LpD x
  unfold LpD at h
  unfold allD
  split_ifs at h <;> simp [h]

/-- The position of a basis element, by decreasing height
(`E 0`, `V ttt`, `V ttf`, `V tft`, `E 1`, `E 2`, `V tff`, `H 0`, `H 1`, `H 2`, `F 1`, `F 2`,
`V ftt`, `V ftf`, `V fft`, `V fff`, `F 0`; the height of a weight is `4·(ε_1-coefficient) +
(ε_2-coefficient) + (ε_3-coefficient)`). -/
def posND : GenD → ℕ
  | .E i => if i.val = 0 then 0 else if i.val = 1 then 4 else 5
  | .F i => if i.val = 0 then 16 else if i.val = 1 then 10 else 11
  | .H i => 7 + i.val
  | .V s => match s 0, s 1, s 2 with
    | true, true, true => 1
    | true, true, false => 2
    | true, false, true => 3
    | true, false, false => 6
    | false, true, true => 12
    | false, true, false => 13
    | false, false, true => 14
    | false, false, false => 15

theorem nodup_allD : allD.Nodup :=
  List.Nodup.of_map posND (by decide)

/-- The list `allD`, behind a definition that does not unfold, so that sums over `GenD` are
never evaluated by definitional unfolding (the kernel checks use `allD` directly). -/
irreducible_def univLD : List GenD := allD

/-- `GenD` is finite, enumerated by `allD`. -/
instance d21FintypeGenD : Fintype GenD where
  elems := ⟨(univLD : Multiset GenD), by rw [univLD_def, Multiset.coe_nodup]; exact nodup_allD⟩
  complete x := by
    rw [Finset.mem_mk, Multiset.mem_coe, univLD_def]
    exact mem_allD x

theorem univ_val_genD : (Finset.univ : Finset GenD).val = (allD : Multiset GenD) := by
  show (univLD : Multiset GenD) = _
  rw [univLD_def]

theorem card_genD : Fintype.card GenD = 17 := by
  show Multiset.card (univLD : Multiset GenD) = 17
  rw [univLD_def]
  rfl

theorem sum_genD_list {M : Type*} [AddCommMonoid M] (f : GenD → M) :
    ∑ z, f z = (allD.map f).sum := by
  rw [Finset.sum_eq_multiset_sum, univ_val_genD, Multiset.map_coe, Multiset.sum_coe]

/-- The constructors of `GenD`, as an equivalence. -/
def genEquivD : GenD ≃ ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ⊕ (Fin 3 → Bool) where
  toFun
    | .E i => .inl (.inl (.inl i))
    | .F i => .inl (.inl (.inr i))
    | .H i => .inl (.inr i)
    | .V s => .inr s
  invFun
    | .inl (.inl (.inl i)) => .E i
    | .inl (.inl (.inr i)) => .F i
    | .inl (.inr i) => .H i
    | .inr s => .V s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ((_ | _) | _) | _ <;> rfl

/-- A sum over the basis is a sum over the four constructors. -/
theorem sum_genD {M : Type*} [AddCommMonoid M] (f : GenD → M) :
    ∑ z, f z = ∑ i, f (.E i) + ∑ i, f (.F i) + ∑ i, f (.H i) + ∑ s, f (.V s) := by
  rw [Fintype.sum_equiv genEquivD f (fun p => f (genEquivD.symm p))
    (fun x => by rw [Equiv.symm_apply_apply])]
  simp only [Fintype.sum_sum_type]
  rfl

/-! ### The structure constants -/

section Constants

variable {K : Type u} [Field K]

/-- The coefficient of `z` in the moment map `momD K k a b`. -/
def momcD (k : Fin 3) : Bool → Bool → GenD → K
  | true, true, z => if z = .E k then 2 else 0
  | false, false, z => if z = .F k then -2 else 0
  | _, _, z => if z = .H k then -1 else 0

/-- The structure constants: `bcD α x y z` is the coefficient of `z` in `[x, y]` (`brD`). -/
def bcD (α : K) : GenD → GenD → GenD → K
  | .H _, .H _, _ => 0
  | .H i, .E j, z => if i = j then (if z = .E j then 2 else 0) else 0
  | .H i, .F j, z => if i = j then (if z = .F j then -2 else 0) else 0
  | .E i, .H j, z => if i = j then (if z = .E i then -2 else 0) else 0
  | .F i, .H j, z => if i = j then (if z = .F i then 2 else 0) else 0
  | .E i, .F j, z => if i = j then (if z = .H i then 1 else 0) else 0
  | .F i, .E j, z => if i = j then (if z = .H i then -1 else 0) else 0
  | .E _, .E _, _ => 0
  | .F _, .F _, _ => 0
  | .H i, .V s, z => if z = .V s then sgnD K (s i) else 0
  | .E i, .V s, z => if s i then 0 else (if z = .V (Function.update s i true) then 1 else 0)
  | .F i, .V s, z => if s i then (if z = .V (Function.update s i false) then 1 else 0) else 0
  | .V s, .H i, z => if z = .V s then -sgnD K (s i) else 0
  | .V s, .E i, z => if s i then 0 else (if z = .V (Function.update s i true) then -1 else 0)
  | .V s, .F i, z => if s i then (if z = .V (Function.update s i false) then -1 else 0) else 0
  | .V s, .V t, z => ∑ k : Fin 3,
      cD K α k * (∏ j ∈ Finset.univ.erase k, psiD K (s j) (t j)) * momcD k (s k) (t k) z

/-- The adjoint matrix of a basis element: the entry `(w, u)` is the coefficient of `w` in
`[x, u]`. -/
def adD (α : K) (x : GenD) : Matrix GenD GenD K := fun w u => bcD α x u w

theorem adD_apply (α : K) (x w u : GenD) : adD α x w u = bcD α x u w := rfl

theorem sum_ite_smul_ιD (t : GenD) (c : K) :
    ∑ z, (if z = t then c else 0) • ιD K z = c • ιD K t := by
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem sum_momcD (k : Fin 3) (a b : Bool) :
    ∑ z, (momcD k a b z : K) • ιD K z = momD K k a b := by
  cases a <;> cases b <;> simp only [momcD, momD, sum_ite_smul_ιD, neg_one_smul]

/-- **The structure constants give the brackets.** -/
theorem brD_eq_sum (α : K) (x y : GenD) :
    brD K α x y = ∑ z, bcD α x y z • FreeAlgebra.ι K z := by
  change brD K α x y = ∑ z, bcD α x y z • ιD K z
  cases x <;> cases y
  case V.V s t =>
    simp only [brD, bcD, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, sum_momcD]
  all_goals
    simp only [brD, bcD]
    try split_ifs
    all_goals simp only [sum_ite_smul_ιD, zero_smul, Finset.sum_const_zero, neg_smul, one_smul]

end Constants

/-! ### Integer tables for the computations -/

/-- `s = t` for `s t : Fin 3 → Bool`, computed componentwise. -/
def eqBD (s t : Fin 3 → Bool) : Bool := (s 0 == t 0) && (s 1 == t 1) && (s 2 == t 2)

theorem eqBD_iff (s t : Fin 3 → Bool) : eqBD s t = true ↔ s = t := by
  constructor
  · intro h
    simp only [eqBD, Bool.and_eq_true, beq_iff_eq] at h
    funext i
    fin_cases i
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  · rintro rfl
    simp [eqBD]

/-- Equality of basis elements, computed. -/
def beqD : GenD → GenD → Bool
  | .E i, .E j => i.val == j.val
  | .F i, .F j => i.val == j.val
  | .H i, .H j => i.val == j.val
  | .V s, .V t => eqBD s t
  | _, _ => false

theorem beqD_iff (z t : GenD) : beqD z t = true ↔ z = t := by
  cases z <;> cases t <;> simp [beqD, eqBD_iff, Fin.val_inj]

/-- `1` if `z = t`, `0` otherwise. -/
def dZD (z t : GenD) : ℤ := if beqD z t then 1 else 0

/-- `sgnD` with integer values. -/
def sgnZD (b : Bool) : ℤ := if b then 1 else -1

/-- `psiD` with integer values. -/
def psiZD : Bool → Bool → ℤ
  | true, false => 1
  | false, true => -1
  | _, _ => 0

/-- `∏_{j ≠ k} ψ(s j, t j)`. -/
def piZD (k : Fin 3) (s t : Fin 3 → Bool) : ℤ :=
  (if k.val = 0 then 1 else psiZD (s 0) (t 0)) * (if k.val = 1 then 1 else psiZD (s 1) (t 1)) *
    (if k.val = 2 then 1 else psiZD (s 2) (t 2))

/-- `momcD` with integer values. -/
def momZD (k : Fin 3) : Bool → Bool → GenD → ℤ
  | true, true, z => 2 * dZD z (.E k)
  | false, false, z => -2 * dZD z (.F k)
  | _, _, z => -dZD z (.H k)

/-- The structure constants with the integer constants `c` in place of `cD K α`. -/
def bZD (c : Fin 3 → ℤ) : GenD → GenD → GenD → ℤ
  | .H _, .H _, _ => 0
  | .H i, .E j, z => if i.val = j.val then 2 * dZD z (.E j) else 0
  | .H i, .F j, z => if i.val = j.val then -2 * dZD z (.F j) else 0
  | .E i, .H j, z => if i.val = j.val then -2 * dZD z (.E i) else 0
  | .F i, .H j, z => if i.val = j.val then 2 * dZD z (.F i) else 0
  | .E i, .F j, z => if i.val = j.val then dZD z (.H i) else 0
  | .F i, .E j, z => if i.val = j.val then -dZD z (.H i) else 0
  | .E _, .E _, _ => 0
  | .F _, .F _, _ => 0
  | .H i, .V s, z => sgnZD (s i) * dZD z (.V s)
  | .E i, .V s, z => if s i then 0 else dZD z (.V (Function.update s i true))
  | .F i, .V s, z => if s i then dZD z (.V (Function.update s i false)) else 0
  | .V s, .H i, z => -(sgnZD (s i) * dZD z (.V s))
  | .V s, .E i, z => if s i then 0 else -dZD z (.V (Function.update s i true))
  | .V s, .F i, z => if s i then -dZD z (.V (Function.update s i false)) else 0
  | .V s, .V t, z => c 0 * piZD 0 s t * momZD 0 (s 0) (t 0) z
      + c 1 * piZD 1 s t * momZD 1 (s 1) (t 1) z + c 2 * piZD 2 s t * momZD 2 (s 2) (t 2) z

/-- `cD K α = cPZD + cQZD α`. -/
def cPZD (k : Fin 3) : ℤ := if k.val = 0 then -1 else if k.val = 1 then 1 else 0

/-- `cD K α = cPZD + cQZD α`. -/
def cQZD (k : Fin 3) : ℤ := if k.val = 0 then -1 else if k.val = 1 then 0 else 1

/-- The constant part of the structure constants. -/
def bPD : GenD → GenD → GenD → ℤ := bZD cPZD

/-- The part of the structure constants proportional to `α` (only for two odd elements). -/
def bQD (x y z : GenD) : ℤ := if gparD x && gparD y then bZD cQZD x y z else 0

section Bridge

variable {K : Type u} [Field K]

theorem dZD_cast (z t : GenD) : ((dZD z t : ℤ) : K) = if z = t then 1 else 0 := by
  unfold dZD
  by_cases h : z = t
  · rw [ite_eq_left ((beqD_iff z t).mpr h), ite_eq_left h, Int.cast_one]
  · rw [ite_eq_right (fun h' => h ((beqD_iff z t).mp h')), ite_eq_right h, Int.cast_zero]

theorem sgnZD_cast (b : Bool) : ((sgnZD b : ℤ) : K) = sgnD K b := by
  cases b <;> simp [sgnZD, sgnD]

theorem psiZD_cast (a b : Bool) : ((psiZD a b : ℤ) : K) = psiD K a b := by
  cases a <;> cases b <;> simp [psiZD, psiD]

theorem piZD_cast (k : Fin 3) (s t : Fin 3 → Bool) :
    ((piZD k s t : ℤ) : K) = ∏ j ∈ Finset.univ.erase k, psiD K (s j) (t j) := by
  have h0 : ((piZD 0 s t : ℤ) : K) = ∏ j ∈ Finset.univ.erase 0, psiD K (s j) (t j) := by
    rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} from by decide,
      Finset.prod_pair (by decide)]
    simp [piZD, psiZD_cast]
  have h1 : ((piZD 1 s t : ℤ) : K) = ∏ j ∈ Finset.univ.erase 1, psiD K (s j) (t j) := by
    rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} from by decide,
      Finset.prod_pair (by decide)]
    simp [piZD, psiZD_cast]
  have h2 : ((piZD 2 s t : ℤ) : K) = ∏ j ∈ Finset.univ.erase 2, psiD K (s j) (t j) := by
    rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} from by decide,
      Finset.prod_pair (by decide)]
    simp [piZD, psiZD_cast]
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

theorem momZD_cast (k : Fin 3) (a b : Bool) (z : GenD) :
    ((momZD k a b z : ℤ) : K) = momcD k a b z := by
  cases a <;> cases b <;> simp only [momZD, momcD, dZD_cast, Int.cast_mul, Int.cast_neg,
    Int.cast_ofNat] <;> split_ifs <;> norm_num

theorem cD_eq_cast (α : K) (k : Fin 3) : cD K α k = (cPZD k : K) + (cQZD k : K) * α := by
  fin_cases k <;> simp [cD, cPZD, cQZD]; ring

/-- The structure constants in terms of the integer tables. -/
theorem bcD_eq (α : K) (x y z : GenD) : bcD α x y z = (bPD x y z : K) + (bQD x y z : K) * α := by
  cases x <;> cases y
  case V.V s t =>
    simp only [bcD, bPD, bQD, bZD, gparD, Bool.and_self, ite_true, Fin.sum_univ_three]
    push_cast
    simp only [cD_eq_cast, piZD_cast, momZD_cast]
    ring
  all_goals
    simp only [bcD, bPD, bQD, bZD, gparD, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ite_false, Int.cast_zero, zero_mul, add_zero, Fin.val_inj]
    try split_ifs
    all_goals simp_all [dZD_cast, sgnZD_cast]

end Bridge


/-! ### The finite checks -/

/-- The basis elements in the order of `posND`. -/
def posLD : List GenD :=
  [.E 0, .V (bvD true true true), .V (bvD true true false), .V (bvD true false true), .E 1, .E 2,
    .V (bvD true false false), .H 0, .H 1, .H 2, .F 1, .F 2, .V (bvD false true true),
    .V (bvD false true false), .V (bvD false false true), .V (bvD false false false), .F 0]

/-- The basis element at a position. -/
def genAtD (n : ℕ) : GenD := posLD.getD n (.E 0)

theorem genAtD_posND (x : GenD) : genAtD (posND x) = x := by
  cases x with
  | E i => fin_cases i <;> rfl
  | F i => fin_cases i <;> rfl
  | H i => fin_cases i <;> rfl
  | V s =>
    obtain ⟨a, b, c, rfl⟩ := exists_bvD s
    cases a <;> cases b <;> cases c <;> rfl

theorem posND_lt (x : GenD) : posND x < 17 := by
  have key : allD.all (fun y => decide (posND y < 17)) = true := by decide
  simp only [List.all_eq_true, decide_eq_true_eq] at key
  exact key x (mem_allD x)

theorem posND_injective : Function.Injective posND := fun x y h => by
  rw [← genAtD_posND x, h, genAtD_posND]

/-- `sgD` with integer values. -/
def sgZD (x y : GenD) : ℤ := if gparD x && gparD y then -1 else 1

/-- The sum of `f` over a list. -/
def sumLD (l : List GenD) (f : GenD → ℤ) : ℤ := (l.map f).sum

/-- The three terms of the super Jacobi identity on `(x, y, u)`, component `w`, for the tables
`A` (outer bracket) and `B` (inner bracket), the sums restricted to the parity that occurs. -/
def jgD (A B : GenD → GenD → GenD → ℤ) (x y u w : GenD) : ℤ :=
  sumLD (LpD (xor (gparD y) (gparD u))) (fun v => A x v w * B y u v)
    - sgZD x y * sumLD (LpD (xor (gparD x) (gparD u))) (fun v => A y v w * B x u v)
    - sumLD (LpD (xor (gparD x) (gparD y))) (fun v => A x y v * B v u w)

/-- The super Jacobi identity on `(x, y, u)`, component `w`, for the three powers of `α`. -/
def chkD (x y u w : GenD) : Bool :=
  jgD bPD bPD x y u w == 0 && jgD bPD bQD x y u w + jgD bQD bPD x y u w == 0 &&
    jgD bQD bQD x y u w == 0

/-- The super Jacobi identity for `(x, y)` and all `u`, `w` of the right parity. -/
def chkSlD (x y : GenD) : Bool :=
  allD.all fun u => (LpD (xor (gparD x) (xor (gparD y) (gparD u)))).all fun w => chkD x y u w

end OddSingularVector
