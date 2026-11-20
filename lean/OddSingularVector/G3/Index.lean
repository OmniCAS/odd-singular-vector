/-
Indexing the basis of `G(3)`: positions, finiteness, decidable equality, sums, sparse vectors.

* `idxWG : W7 → ℕ` (`some (false, a) ↦ a`, `some (true, a) ↦ 3 + a`, `none ↦ 6`) and its inverse
  `wAtG`; `sum_W7G`: a sum over `W7` as seven terms.
* `posN2 : GenG2 → ℕ`, `posNG : GenG → ℕ`: the positions of `G3/Table.lean` (decreasing height),
  with the inverses `gen2AtG`, `genAtG` (`genAtG_posNG`, `posNG_genAtG`).
* `DecidableEq GenG2`, `DecidableEq GenG` (through the positions), `Fintype GenG2`,
  `Fintype GenG` (from the lists `posList2G`, `posListG`, behind irreducible definitions, so that
  sums over the basis are never unfolded); `sum_genG`: a sum over `GenG` by constructors.
* Sparse vectors `List (ℕ × ℤ)`: the coefficient `cfG`, `scaleG`, `actG`, the check `eqCfG`, and
  `sum_cfG_smul`: `∑ v, cfG l (π v) • g v = ∑_{(n, c) ∈ l} c • g (σ n)` for an injection `π`
  with left inverse `σ`.
-/
import OddSingularVector.G3.Table
import Mathlib.Tactic
import Mathlib.Data.List.GetD

namespace OddSingularVector

open Finset

universe u

/-! ### The basis of `ℂ⁷` -/

/-- The index of a basis vector of `ℂ⁷`. -/
def idxWG : W7 → ℕ
  | some (false, a) => a.val
  | some (true, a) => 3 + a.val
  | none => 6

/-- The basis vectors of `ℂ⁷` in the order of `idxWG`. -/
def listW7G : List W7 :=
  [some (false, 0), some (false, 1), some (false, 2), some (true, 0), some (true, 1),
    some (true, 2), none]

/-- The basis vector of `ℂ⁷` of an index. -/
def wAtG (n : ℕ) : W7 := listW7G.getD n none

theorem wAtG_idxWG (p : W7) : wAtG (idxWG p) = p := by
  rcases p with _ | ⟨_ | _, a⟩
  · rfl
  · fin_cases a <;> rfl
  · fin_cases a <;> rfl

theorem idxWG_lt (p : W7) : idxWG p < 7 := by
  rcases p with _ | ⟨_ | _, a⟩ <;> simp only [idxWG] <;> omega

theorem idxWG_injective : Function.Injective idxWG := fun p q h => by
  rw [← wAtG_idxWG p, h, wAtG_idxWG]

theorem idxWG_wAtG {n : ℕ} (hn : n < 7) : idxWG (wAtG n) = n := by
  have key : ∀ m ∈ List.range 7, idxWG (wAtG m) = m := by decide
  exact key n (List.mem_range.mpr hn)

/-- The sum of `f 0, …, f 6`. -/
def sum7G {M : Type*} [AddCommMonoid M] (f : ℕ → M) : M :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

theorem sum_idx03G {M : Type*} [AddCommMonoid M] (f : Idx 0 3 → M) :
    ∑ a, f a = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

/-- A sum over the basis of `ℂ⁷`, through the indices. -/
theorem sum_W7G {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∑ p : W7, f (idxWG p) = sum7G f := by
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, sum_idx03G, idxWG,
    sum7G]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, add_zero]
  abel

/-! ### Positions -/

/-- The position of a basis element of `G_2` (its position in `GenG`). -/
def posN2 : GenG2 → ℕ
  | .L a b _ => [0, 17, 5, 11, 0, 3, 24, 26, 0].getD (3 * a.val + b.val) 0
  | .S b a => (if b then [18, 20, 7] else [12, 9, 22]).getD a.val 0
  | .K j => 14 + j.val

/-- The position of a basis element, by decreasing height (see `G3/Table.lean`). -/
def posNG : GenG → ℕ
  | .G g => posN2 g
  | .E => 0
  | .F => 30
  | .H => 16
  | .V p d => vposTabG.getD (2 * idxWG p + (if d then 1 else 0)) 0

/-- The position of `V p d`, from the index of `p`. -/
def vposNG (P : ℕ) (d : Bool) : ℕ := vposTabG.getD (2 * P + (if d then 1 else 0)) 0

theorem posNG_V (p : W7) (d : Bool) : posNG (.V p d) = vposNG (idxWG p) d := rfl

/-- The basis element at a position. -/
def genAtG (n : ℕ) : GenG := posListG.getD n .E

/-- The basis element of `G_2` at a position (`K 0` if there is none). -/
def gen2AtG (n : ℕ) : GenG2 :=
  match genAtG n with
  | .G g => g
  | _ => .K 0

theorem genAtG_posNG (x : GenG) : genAtG (posNG x) = x := by
  rcases x with (⟨a, b, h⟩ | ⟨b, a⟩ | j) | _ | _ | _ | ⟨p, d⟩
  · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd rfl h
  · cases b <;> fin_cases a <;> rfl
  · fin_cases j <;> rfl
  · rfl
  · rfl
  · rfl
  · rcases p with _ | ⟨_ | _, a⟩
    · cases d <;> rfl
    · fin_cases a <;> cases d <;> rfl
    · fin_cases a <;> cases d <;> rfl

theorem posNG_injective : Function.Injective posNG := fun x y h => by
  rw [← genAtG_posNG x, h, genAtG_posNG]

theorem posNG_lt (x : GenG) : posNG x < 31 := by
  by_contra h
  have e : genAtG (posNG x) = .E := List.getD_eq_default _ _ (by
    simp only [posListG, List.length_cons, List.length_nil]
    omega)
  rw [genAtG_posNG] at e
  subst e
  simp [posNG] at h

theorem posNG_genAtG {n : ℕ} (hn : n < 31) : posNG (genAtG n) = n := by
  have key : ∀ m ∈ List.range 31, posNG (genAtG m) = m := by decide
  exact key n (List.mem_range.mpr hn)

theorem gen2AtG_posN2 (g : GenG2) : gen2AtG (posN2 g) = g := by
  have h := genAtG_posNG (.G g)
  unfold gen2AtG
  simp only [posNG] at h
  rw [h]

theorem posN2_injective : Function.Injective posN2 := fun x y h => by
  rw [← gen2AtG_posN2 x, h, gen2AtG_posN2]

/-! ### Decidable equality and finiteness -/

instance g3DecEqGenG : DecidableEq GenG := fun x y =>
  decidable_of_iff (posNG x = posNG y) ⟨fun h => posNG_injective h, fun h => h ▸ rfl⟩

instance g3DecEqGenG2 : DecidableEq GenG2 := fun x y =>
  decidable_of_iff (posN2 x = posN2 y) ⟨fun h => posN2_injective h, fun h => h ▸ rfl⟩

theorem mem_posListG (x : GenG) : x ∈ posListG := by
  have h := genAtG_posNG x
  unfold genAtG at h
  rw [List.getD_eq_getElem _ _ (by simpa [posListG] using posNG_lt x)] at h
  rw [← h]
  exact List.getElem_mem _

theorem nodup_posListG : posListG.Nodup :=
  List.Nodup.of_map posNG (by decide)

theorem mem_posList2G (g : GenG2) : g ∈ posList2G := by
  rcases g with ⟨a, b, h⟩ | ⟨b, a⟩ | j
  · fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | simp [posList2G]
  · cases b <;> fin_cases a <;> simp [posList2G]
  · fin_cases j <;> simp [posList2G]

theorem nodup_posList2G : posList2G.Nodup :=
  List.Nodup.of_map posN2 (by decide)

/-- The list `posListG`, behind a definition that does not unfold. -/
irreducible_def univLG : List GenG := posListG

/-- The list `posList2G`, behind a definition that does not unfold. -/
irreducible_def univL2G : List GenG2 := posList2G

/-- `GenG` is finite, enumerated by `posListG`. -/
instance g3FintypeGenG : Fintype GenG where
  elems := ⟨(univLG : Multiset GenG), by rw [univLG_def, Multiset.coe_nodup]; exact nodup_posListG⟩
  complete x := by
    rw [Finset.mem_mk, Multiset.mem_coe, univLG_def]
    exact mem_posListG x

/-- `GenG2` is finite, enumerated by `posList2G`. -/
instance g3FintypeGenG2 : Fintype GenG2 where
  elems := ⟨(univL2G : Multiset GenG2), by
    rw [univL2G_def, Multiset.coe_nodup]; exact nodup_posList2G⟩
  complete x := by
    rw [Finset.mem_mk, Multiset.mem_coe, univL2G_def]
    exact mem_posList2G x

theorem card_genG : Fintype.card GenG = 31 := by
  show Multiset.card (univLG : Multiset GenG) = 31
  rw [univLG_def]
  rfl

theorem card_genG2 : Fintype.card GenG2 = 14 := by
  show Multiset.card (univL2G : Multiset GenG2) = 14
  rw [univL2G_def]
  rfl

theorem sum_genG_list {M : Type*} [AddCommMonoid M] (f : GenG → M) :
    ∑ z, f z = (posListG.map f).sum := by
  rw [Finset.sum_eq_multiset_sum]
  show ((univLG : Multiset GenG).map f).sum = _
  rw [univLG_def, Multiset.map_coe, Multiset.sum_coe]

/-- The constructors of `GenG`, as an equivalence. -/
def genEquivG : GenG ≃ (GenG2 ⊕ Fin 3) ⊕ (W7 × Bool) where
  toFun
    | .G g => .inl (.inl g)
    | .E => .inl (.inr 0)
    | .F => .inl (.inr 1)
    | .H => .inl (.inr 2)
    | .V p d => .inr (p, d)
  invFun
    | .inl (.inl g) => .G g
    | .inl (.inr i) => if i.val = 0 then .E else if i.val = 1 then .F else .H
    | .inr (p, d) => .V p d
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (g | i) | ⟨p, d⟩
    · rfl
    · fin_cases i <;> rfl
    · rfl

/-- A sum over the basis is a sum over the constructors. -/
theorem sum_genG {M : Type*} [AddCommMonoid M] (f : GenG → M) :
    ∑ z, f z = ∑ g, f (.G g) + (f .E + f .F + f .H) + ∑ p, ∑ d, f (.V p d) := by
  rw [Fintype.sum_equiv genEquivG f (fun q => f (genEquivG.symm q))
    (fun x => by rw [Equiv.symm_apply_apply])]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
  rfl

/-! ### Sparse vectors -/

/-- The coefficient of `n` in a sparse vector. -/
def cfG (l : List (ℕ × ℤ)) (n : ℕ) : ℤ := (l.map fun p => if p.1 = n then p.2 else 0).sum

@[simp] theorem cfG_nil (n : ℕ) : cfG [] n = 0 := rfl

theorem cfG_cons (p : ℕ × ℤ) (l : List (ℕ × ℤ)) (n : ℕ) :
    cfG (p :: l) n = (if p.1 = n then p.2 else 0) + cfG l n := by
  simp [cfG]

theorem cfG_append (l l' : List (ℕ × ℤ)) (n : ℕ) : cfG (l ++ l') n = cfG l n + cfG l' n := by
  simp [cfG, List.sum_append]

theorem cfG_eq_zero {l : List (ℕ × ℤ)} {n : ℕ} (h : ∀ p ∈ l, p.1 ≠ n) : cfG l n = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [cfG_cons, ite_eq_right (h p (List.mem_cons_self ..)),
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), add_zero]

/-- `c` times a sparse vector. -/
def scaleG (c : ℤ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := l.map fun p => (p.1, c * p.2)

theorem cfG_scaleG (c : ℤ) (l : List (ℕ × ℤ)) (n : ℕ) : cfG (scaleG c l) n = c * cfG l n := by
  induction l with
  | nil => simp [scaleG]
  | cons p l ih =>
    have e : scaleG c (p :: l) = (p.1, c * p.2) :: scaleG c l := rfl
    rw [e, cfG_cons, cfG_cons, ih]
    split_ifs <;> ring

/-- `∑_{(m, c) ∈ l} c • f m`, for sparse vectors `f m`. -/
def actG (f : ℕ → List (ℕ × ℤ)) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  l.flatMap fun p => scaleG p.2 (f p.1)

theorem cfG_actG (f : ℕ → List (ℕ × ℤ)) (l : List (ℕ × ℤ)) (n : ℕ) :
    cfG (actG f l) n = (l.map fun p => p.2 * cfG (f p.1) n).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have e : actG f (p :: l) = scaleG p.2 (f p.1) ++ actG f l := rfl
    rw [e, cfG_append, cfG_scaleG, ih, List.map_cons, List.sum_cons]

/-- Two sparse vectors have the same coefficients, checked on their supports. -/
def eqCfG (l l' : List (ℕ × ℤ)) : Bool := (l ++ l').all fun p => cfG l p.1 == cfG l' p.1

theorem cfG_eq_of_eqCfG {l l' : List (ℕ × ℤ)} (h : eqCfG l l' = true) (n : ℕ) :
    cfG l n = cfG l' n := by
  unfold eqCfG at h
  rw [List.all_eq_true] at h
  by_cases hn : ∃ p ∈ l ++ l', p.1 = n
  · obtain ⟨p, hp, rfl⟩ := hn
    simpa using h p hp
  · simp only [not_exists, not_and] at hn
    rw [cfG_eq_zero (fun p hp => hn p (List.mem_append_left _ hp)),
      cfG_eq_zero (fun p hp => hn p (List.mem_append_right _ hp))]

/-- **Sums against a sparse vector.** For an injection `π` with left inverse `σ`, and a sparse
vector whose indices are in the image of `π`. -/
theorem sum_cfG_smul {T : Type*} [Fintype T] {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (π : T → ℕ) (σ : ℕ → T) (hσ : ∀ v, σ (π v) = v) (g : T → M) (l : List (ℕ × ℤ))
    (hl : ∀ p ∈ l, π (σ p.1) = p.1) :
    ∑ v, ((cfG l (π v) : ℤ) : R) • g v = (l.map fun p => ((p.2 : ℤ) : R) • g (σ p.1)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, ← ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
    simp only [cfG_cons, Int.cast_add, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (σ p.1)]
    · rw [hl p (List.mem_cons_self ..), ite_eq_left rfl]
    · intro b _ hb
      rw [ite_eq_right (fun e => hb (by rw [e, hσ])), Int.cast_zero, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The same, with products. -/
theorem sum_cfG_mul {T : Type*} [Fintype T] {R : Type*} [CommRing R]
    (π : T → ℕ) (σ : ℕ → T) (hσ : ∀ v, σ (π v) = v) (f : ℕ → R) (l : List (ℕ × ℤ))
    (hl : ∀ p ∈ l, π (σ p.1) = p.1) :
    ∑ v, f (π v) * ((cfG l (π v) : ℤ) : R) = (l.map fun p => ((p.2 : ℤ) : R) * f p.1).sum := by
  have h := sum_cfG_smul (R := R) (M := R) π σ hσ (fun v => f (π v)) l hl
  simp only [smul_eq_mul] at h
  rw [show (∑ v, f (π v) * ((cfG l (π v) : ℤ) : R)) = ∑ v, ((cfG l (π v) : ℤ) : R) * f (π v)
    from Finset.sum_congr rfl fun v _ => mul_comm _ _, h]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [hl p hp]

end OddSingularVector
