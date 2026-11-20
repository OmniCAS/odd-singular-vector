/-
Indexing the basis of `F(4)`: positions, finiteness, decidable equality, sums, sparse vectors.

* `idxWF : W7F → ℕ` (`some (false, a) ↦ a`, `some (true, a) ↦ 3 + a`, `none ↦ 6`) and its inverse
  `wAtF`; `sum_W7F`: a sum over `W7F` as seven terms.
* `idxSF : SpinF → ℕ` (`s ↦ 4 s₀ + 2 s₁ + s₂`) and its inverse `sAtF`; `sum_SpinF`: a sum over the
  basis of the spin module as eight terms (through the equivalence `spinEquivF` with `Fin 8`).
* `posNB7 : GenB7 → ℕ`, `posNF : GenF → ℕ`: the positions of `F4/Table.lean` (decreasing height),
  with the inverses `genB7AtF`, `genAtF` (`genAtF_posNF`, `posNF_genAtF`).
* `DecidableEq GenB7`, `DecidableEq GenF` (through the positions), `Fintype GenB7`,
  `Fintype GenF` (from the lists `posListB7F`, `posListF`, behind irreducible definitions, so that
  sums over the basis are never unfolded); `sum_genF`: a sum over `GenF` by constructors.
* Sparse vectors `List (ℕ × ℤ)`: the coefficient `cfF`, `scaleF`, `actF`, the check `eqCfF`, and
  `sum_cfF_smul`: `∑ v, cfF l (π v) • g v = ∑_{(n, c) ∈ l} c • g (σ n)` for an injection `π`
  with left inverse `σ`.

This follows `G3/Index.lean`.
-/
import OddSingularVector.F4.Table
import Mathlib.Tactic
import Mathlib.Data.List.GetD

namespace OddSingularVector

open Finset

universe u

/-! ### The basis of `ℂ⁷` -/

/-- The index of a basis vector of `ℂ⁷`. -/
def idxWF : W7F → ℕ
  | some (false, a) => a.val
  | some (true, a) => 3 + a.val
  | none => 6

/-- The basis vectors of `ℂ⁷` in the order of `idxWF`. -/
def listW7F : List W7F :=
  [some (false, 0), some (false, 1), some (false, 2), some (true, 0), some (true, 1),
    some (true, 2), none]

/-- The basis vector of `ℂ⁷` of an index. -/
def wAtF (n : ℕ) : W7F := listW7F.getD n none

theorem wAtF_idxWF (p : W7F) : wAtF (idxWF p) = p := by
  rcases p with _ | ⟨_ | _, a⟩
  · rfl
  · fin_cases a <;> rfl
  · fin_cases a <;> rfl

theorem idxWF_lt (p : W7F) : idxWF p < 7 := by
  rcases p with _ | ⟨_ | _, a⟩ <;> simp only [idxWF] <;> omega

theorem idxWF_injective : Function.Injective idxWF := fun p q h => by
  rw [← wAtF_idxWF p, h, wAtF_idxWF]

theorem idxWF_wAtF {n : ℕ} (hn : n < 7) : idxWF (wAtF n) = n := by
  have key : ∀ m ∈ List.range 7, idxWF (wAtF m) = m := by decide
  exact key n (List.mem_range.mpr hn)

theorem mem_listW7F (p : W7F) : p ∈ listW7F := by
  rcases p with _ | ⟨_ | _, a⟩
  · simp [listW7F]
  · fin_cases a <;> simp [listW7F]
  · fin_cases a <;> simp [listW7F]

/-- The sum of `f 0, …, f 6`. -/
def sum7F {M : Type*} [AddCommMonoid M] (f : ℕ → M) : M :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

theorem sum_idx03F {M : Type*} [AddCommMonoid M] (f : Idx 0 3 → M) :
    ∑ a, f a = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

/-- A sum over the basis of `ℂ⁷`, through the indices. -/
theorem sum_W7F {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∑ p : W7F, f (idxWF p) = sum7F f := by
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, sum_idx03F, idxWF,
    sum7F]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, add_zero]
  abel

theorem sum7F_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ((List.range 7).map f).sum = sum7F f := by
  show (List.map f [0, 1, 2, 3, 4, 5, 6]).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sum7F, add_zero]
  abel

/-! ### The basis of the spin module -/

/-- The index of a basis vector of the spin module: `4 s₀ + 2 s₁ + s₂`. -/
def idxSF (s : SpinF) : ℕ := (if s 0 then 4 else 0) + (if s 1 then 2 else 0) + (if s 2 then 1 else 0)

/-- The basis vectors of the spin module in the order of `idxSF`. -/
def listSF : List SpinF :=
  [![false, false, false], ![false, false, true], ![false, true, false], ![false, true, true],
    ![true, false, false], ![true, false, true], ![true, true, false], ![true, true, true]]

/-- The basis vector of the spin module of an index. -/
def sAtF (n : ℕ) : SpinF := listSF.getD n ![false, false, false]

theorem spinF_eta (s : SpinF) : s = ![s 0, s 1, s 2] := by
  funext a
  fin_cases a <;> rfl

theorem sAtF_idxSF (s : SpinF) : sAtF (idxSF s) = s := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : Bool, s = ![a, b, c] := ⟨s 0, s 1, s 2, spinF_eta s⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem idxSF_lt (s : SpinF) : idxSF s < 8 := by
  unfold idxSF
  split_ifs <;> omega

theorem idxSF_injective : Function.Injective idxSF := fun s t h => by
  rw [← sAtF_idxSF s, h, sAtF_idxSF]

theorem idxSF_sAtF {n : ℕ} (hn : n < 8) : idxSF (sAtF n) = n := by
  have key : ∀ m ∈ List.range 8, idxSF (sAtF m) = m := by decide
  exact key n (List.mem_range.mpr hn)

theorem mem_listSF (s : SpinF) : s ∈ listSF := by
  rw [← sAtF_idxSF s]
  unfold sAtF
  rw [List.getD_eq_getElem _ _ (by simpa [listSF] using idxSF_lt s)]
  exact List.getElem_mem _

/-- The basis of the spin module, numbered by `idxSF`. -/
def spinEquivF : SpinF ≃ Fin 8 where
  toFun s := ⟨idxSF s, idxSF_lt s⟩
  invFun n := sAtF n.val
  left_inv s := sAtF_idxSF s
  right_inv n := Fin.ext (idxSF_sAtF n.isLt)

/-- The sum of `f 0, …, f 7`. -/
def sum8F {M : Type*} [AddCommMonoid M] (f : ℕ → M) : M :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

/-- A sum over the basis of the spin module, through the indices. -/
theorem sum_SpinF {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ s : SpinF, f (idxSF s) = sum8F f := by
  rw [Fintype.sum_equiv spinEquivF (fun s => f (idxSF s)) (fun n => f n) (fun s => rfl),
    Fin.sum_univ_eight]
  rfl

theorem sum8F_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ((List.range 8).map f).sum = sum8F f := by
  show (List.map f [0, 1, 2, 3, 4, 5, 6, 7]).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sum8F, add_zero]
  abel

/-! ### Positions -/

/-- The position of a basis element of `so(7)` (its position in `GenF`). -/
def posNB7 : GenB7 → ℕ
  | .T a b => posTTabF.getD (3 * a.val + b.val) 0
  | .P a b _ => posPTabF.getD (3 * a.val + b.val) 0
  | .Q a b _ => posQTabF.getD (3 * a.val + b.val) 0
  | .Rp a => posRpTabF.getD a.val 0
  | .Rm a => posRmTabF.getD a.val 0

/-- The position of a basis element, by decreasing height (see `F4/Table.lean`). -/
def posNF : GenF → ℕ
  | .G g => posNB7 g
  | .E => 0
  | .F => 39
  | .H => 21
  | .V s d => vposTabF.getD (2 * idxSF s + (if d then 1 else 0)) 0

/-- The position of `V s d`, from the index of `s`. -/
def vposNF (S : ℕ) (d : Bool) : ℕ := vposTabF.getD (2 * S + (if d then 1 else 0)) 0

theorem posNF_V (s : SpinF) (d : Bool) : posNF (.V s d) = vposNF (idxSF s) d := rfl

/-- The basis element at a position. -/
def genAtF (n : ℕ) : GenF := posListF.getD n .E

/-- The basis element of `so(7)` at a position (`T 0 0` if there is none). -/
def genB7AtF (n : ℕ) : GenB7 :=
  match genAtF n with
  | .G g => g
  | _ => .T 0 0

theorem genAtF_vposNF_lt {S : ℕ} (hS : S < 8) (d : Bool) :
    genAtF (vposNF S d) = .V (sAtF S) d := by
  interval_cases S <;> cases d <;> rfl

theorem genAtF_posNF (x : GenF) : genAtF (posNF x) = x := by
  rcases x with (⟨a, b⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | a | a) | _ | _ | _ | ⟨s, d⟩
  · fin_cases a <;> fin_cases b <;> rfl
  · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  · fin_cases a <;> rfl
  · fin_cases a <;> rfl
  · rfl
  · rfl
  · rfl
  · rw [posNF_V, genAtF_vposNF_lt (idxSF_lt s), sAtF_idxSF]

theorem posNF_injective : Function.Injective posNF := fun x y h => by
  rw [← genAtF_posNF x, h, genAtF_posNF]

theorem posNF_lt (x : GenF) : posNF x < 40 := by
  by_contra h
  have e : genAtF (posNF x) = .E := List.getD_eq_default _ _ (by
    simp only [posListF, List.length_cons, List.length_nil]
    omega)
  rw [genAtF_posNF] at e
  subst e
  simp [posNF] at h

theorem posNF_genAtF {n : ℕ} (hn : n < 40) : posNF (genAtF n) = n := by
  have key : ∀ m ∈ List.range 40, posNF (genAtF m) = m := by decide
  exact key n (List.mem_range.mpr hn)

theorem genB7AtF_posNB7 (g : GenB7) : genB7AtF (posNB7 g) = g := by
  have h := genAtF_posNF (.G g)
  unfold genB7AtF
  simp only [posNF] at h
  rw [h]

theorem posNB7_injective : Function.Injective posNB7 := fun x y h => by
  rw [← genB7AtF_posNB7 x, h, genB7AtF_posNB7]

theorem genAtF_vposNF (s : SpinF) (d : Bool) : genAtF (vposNF (idxSF s) d) = .V s d := by
  rw [← posNF_V, genAtF_posNF]

/-! ### Decidable equality and finiteness -/

instance f4DecEqGenF : DecidableEq GenF := fun x y =>
  decidable_of_iff (posNF x = posNF y) ⟨fun h => posNF_injective h, fun h => h ▸ rfl⟩

instance f4DecEqGenB7 : DecidableEq GenB7 := fun x y =>
  decidable_of_iff (posNB7 x = posNB7 y) ⟨fun h => posNB7_injective h, fun h => h ▸ rfl⟩

theorem mem_posListF (x : GenF) : x ∈ posListF := by
  have h := genAtF_posNF x
  unfold genAtF at h
  rw [List.getD_eq_getElem _ _ (by simpa [posListF] using posNF_lt x)] at h
  rw [← h]
  exact List.getElem_mem _

theorem nodup_posListF : posListF.Nodup :=
  List.Nodup.of_map posNF (by decide)

theorem mem_posListB7F (g : GenB7) : g ∈ posListB7F := by
  rcases g with ⟨a, b⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | a | a
  · fin_cases a <;> fin_cases b <;> simp [posListB7F]
  · fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | simp [posListB7F]
  · fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | simp [posListB7F]
  · fin_cases a <;> simp [posListB7F]
  · fin_cases a <;> simp [posListB7F]

theorem nodup_posListB7F : posListB7F.Nodup :=
  List.Nodup.of_map posNB7 (by decide)

/-- The list `posListF`, behind a definition that does not unfold. -/
irreducible_def univLF : List GenF := posListF

/-- The list `posListB7F`, behind a definition that does not unfold. -/
irreducible_def univLB7F : List GenB7 := posListB7F

/-- `GenF` is finite, enumerated by `posListF`. -/
instance f4FintypeGenF : Fintype GenF where
  elems := ⟨(univLF : Multiset GenF), by rw [univLF_def, Multiset.coe_nodup]; exact nodup_posListF⟩
  complete x := by
    rw [Finset.mem_mk, Multiset.mem_coe, univLF_def]
    exact mem_posListF x

/-- `GenB7` is finite, enumerated by `posListB7F`. -/
instance f4FintypeGenB7 : Fintype GenB7 where
  elems := ⟨(univLB7F : Multiset GenB7), by
    rw [univLB7F_def, Multiset.coe_nodup]; exact nodup_posListB7F⟩
  complete x := by
    rw [Finset.mem_mk, Multiset.mem_coe, univLB7F_def]
    exact mem_posListB7F x

theorem card_genF : Fintype.card GenF = 40 := by
  show Multiset.card (univLF : Multiset GenF) = 40
  rw [univLF_def]
  rfl

theorem card_genB7 : Fintype.card GenB7 = 21 := by
  show Multiset.card (univLB7F : Multiset GenB7) = 21
  rw [univLB7F_def]
  rfl

theorem sum_genF_list {M : Type*} [AddCommMonoid M] (f : GenF → M) :
    ∑ z, f z = (posListF.map f).sum := by
  rw [Finset.sum_eq_multiset_sum]
  show ((univLF : Multiset GenF).map f).sum = _
  rw [univLF_def, Multiset.map_coe, Multiset.sum_coe]

/-- The constructors of `GenF`, as an equivalence. -/
def genEquivF : GenF ≃ (GenB7 ⊕ Fin 3) ⊕ (SpinF × Bool) where
  toFun
    | .G g => .inl (.inl g)
    | .E => .inl (.inr 0)
    | .F => .inl (.inr 1)
    | .H => .inl (.inr 2)
    | .V s d => .inr (s, d)
  invFun
    | .inl (.inl g) => .G g
    | .inl (.inr i) => if i.val = 0 then .E else if i.val = 1 then .F else .H
    | .inr (s, d) => .V s d
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (g | i) | ⟨s, d⟩
    · rfl
    · fin_cases i <;> rfl
    · rfl

/-- A sum over the basis is a sum over the constructors. -/
theorem sum_genF {M : Type*} [AddCommMonoid M] (f : GenF → M) :
    ∑ z, f z = ∑ g, f (.G g) + (f .E + f .F + f .H) + ∑ s, ∑ d, f (.V s d) := by
  rw [Fintype.sum_equiv genEquivF f (fun q => f (genEquivF.symm q))
    (fun x => by rw [Equiv.symm_apply_apply])]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
  rfl

/-! ### Sparse vectors -/

/-- The coefficient of `n` in a sparse vector. -/
def cfF (l : List (ℕ × ℤ)) (n : ℕ) : ℤ := (l.map fun p => if p.1 = n then p.2 else 0).sum

@[simp] theorem cfF_nil (n : ℕ) : cfF [] n = 0 := rfl

theorem cfF_cons (p : ℕ × ℤ) (l : List (ℕ × ℤ)) (n : ℕ) :
    cfF (p :: l) n = (if p.1 = n then p.2 else 0) + cfF l n := by
  simp [cfF]

theorem cfF_append (l l' : List (ℕ × ℤ)) (n : ℕ) : cfF (l ++ l') n = cfF l n + cfF l' n := by
  simp [cfF, List.sum_append]

theorem cfF_eq_zero {l : List (ℕ × ℤ)} {n : ℕ} (h : ∀ p ∈ l, p.1 ≠ n) : cfF l n = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [cfF_cons, ite_eq_right (h p (List.mem_cons_self ..)),
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), add_zero]

/-- `c` times a sparse vector. -/
def scaleF (c : ℤ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := l.map fun p => (p.1, c * p.2)

theorem cfF_scaleF (c : ℤ) (l : List (ℕ × ℤ)) (n : ℕ) : cfF (scaleF c l) n = c * cfF l n := by
  induction l with
  | nil => simp [scaleF]
  | cons p l ih =>
    have e : scaleF c (p :: l) = (p.1, c * p.2) :: scaleF c l := rfl
    rw [e, cfF_cons, cfF_cons, ih]
    split_ifs <;> ring

/-- `∑_{(m, c) ∈ l} c • f m`, for sparse vectors `f m`. -/
def actF (f : ℕ → List (ℕ × ℤ)) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  l.flatMap fun p => scaleF p.2 (f p.1)

theorem cfF_actF (f : ℕ → List (ℕ × ℤ)) (l : List (ℕ × ℤ)) (n : ℕ) :
    cfF (actF f l) n = (l.map fun p => p.2 * cfF (f p.1) n).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have e : actF f (p :: l) = scaleF p.2 (f p.1) ++ actF f l := rfl
    rw [e, cfF_append, cfF_scaleF, ih, List.map_cons, List.sum_cons]

/-- Two sparse vectors have the same coefficients, checked on their supports. -/
def eqCfF (l l' : List (ℕ × ℤ)) : Bool := (l ++ l').all fun p => cfF l p.1 == cfF l' p.1

theorem cfF_eq_of_eqCfF {l l' : List (ℕ × ℤ)} (h : eqCfF l l' = true) (n : ℕ) :
    cfF l n = cfF l' n := by
  unfold eqCfF at h
  rw [List.all_eq_true] at h
  by_cases hn : ∃ p ∈ l ++ l', p.1 = n
  · obtain ⟨p, hp, rfl⟩ := hn
    simpa using h p hp
  · simp only [not_exists, not_and] at hn
    rw [cfF_eq_zero (fun p hp => hn p (List.mem_append_left _ hp)),
      cfF_eq_zero (fun p hp => hn p (List.mem_append_right _ hp))]

/-- **Sums against a sparse vector.** For an injection `π` with left inverse `σ`, and a sparse
vector whose indices are in the image of `π`. -/
theorem sum_cfF_smul {T : Type*} [Fintype T] {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (π : T → ℕ) (σ : ℕ → T) (hσ : ∀ v, σ (π v) = v) (g : T → M) (l : List (ℕ × ℤ))
    (hl : ∀ p ∈ l, π (σ p.1) = p.1) :
    ∑ v, ((cfF l (π v) : ℤ) : R) • g v = (l.map fun p => ((p.2 : ℤ) : R) • g (σ p.1)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, ← ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
    simp only [cfF_cons, Int.cast_add, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (σ p.1)]
    · rw [hl p (List.mem_cons_self ..), ite_eq_left rfl]
    · intro b _ hb
      rw [ite_eq_right (fun e => hb (by rw [e, hσ])), Int.cast_zero, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The same, with products. -/
theorem sum_cfF_mul {T : Type*} [Fintype T] {R : Type*} [CommRing R]
    (π : T → ℕ) (σ : ℕ → T) (hσ : ∀ v, σ (π v) = v) (f : ℕ → R) (l : List (ℕ × ℤ))
    (hl : ∀ p ∈ l, π (σ p.1) = p.1) :
    ∑ v, f (π v) * ((cfF l (π v) : ℤ) : R) = (l.map fun p => ((p.2 : ℤ) : R) * f p.1).sum := by
  have h := sum_cfF_smul (R := R) (M := R) π σ hσ (fun v => f (π v)) l hl
  simp only [smul_eq_mul] at h
  rw [show (∑ v, f (π v) * ((cfF l (π v) : ℤ) : R)) = ∑ v, ((cfF l (π v) : ℤ) : R) * f (π v)
    from Finset.sum_congr rfl fun v _ => mul_comm _ _, h]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [hl p hp]

end OddSingularVector
