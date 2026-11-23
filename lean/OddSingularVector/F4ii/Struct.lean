/-
The positions of `F(4)` for the Borel subalgebra of row (ii) (`Defs/F4ii.lean`), and the triangular shape of
the structure constants for them.

The structure constants `bcF`, the matrices `adF` and everything about them (`F4/Struct.lean`,
`F4/Jacobi.lean`, `F4/Rel.lean`) do not depend on the positive system and are reused; only the order of the
positions changes.

* `IsLowFii`: the lowering generators of row (ii): `T a b` with `b < a`, `Q`, `Rm`, `F` and the `V s d`
  with `s 0 = false`.
* `posNFii : GenF → ℕ`, `genAtFii : ℕ → GenF`: the positions by decreasing (ii)-height (`F4ii/Table.lean`),
  the positive generators at `0, …, 17` (`isPosFii_iff`), the `cartF i` at `18 + i` (`posNFii_cartF`), the
  lowering generators at `22, …, 39` (`isLowFii_iff`).
* Weights are additive in the table (`chk_wtFii`, `bZF_wtFii`, `bcF_wtFii`): if `w` occurs in `[x, u]`, then
  `wt w = wt x + wt u`.
* `htFii x`: four times the (ii)-height of the weight of `x` (`htFii_eq`), the sum of the coefficients in
  the simple roots `½(ε_1 - ε_2 - ε_3 - δ)`, `δ`, `ε_2 - ε_3`, `ε_3`. It is positive exactly on the positive
  generators (`htFii_pos_iff`) and negative exactly on the lowering ones (`htFii_neg_iff`); the positions
  decrease with the height (`posNFii_lt_of_htFii`). Hence the triangular shape: `bcF_upperFii`,
  `bcF_lowerFii`.
-/
import OddSingularVector.F4ii.Table
import OddSingularVector.F4.Struct
import OddSingularVector.Defs.F4ii

namespace OddSingularVector

open Finset

universe u

/-! ### The lowering generators -/

/-- The lowering generators for row (ii): the negative root vectors of `so(7)` (`T a b` with `a > b`,
`Q a b`, `Rm a`), `F` (`-δ`), and the `V s d` with `s 0 = false` (`-½(ε_1 ± ε_2 ± ε_3 ± δ)`). -/
def IsLowFii : GenF → Prop
  | .G (.T a b) => b < a
  | .G (.P _ _ _) => False
  | .G (.Q _ _ _) => True
  | .G (.Rp _) => False
  | .G (.Rm _) => True
  | .E => False
  | .F => True
  | .H => False
  | .V s _ => s 0 = false

/-! ### Positions -/

/-- The position of a basis element for row (ii), by decreasing (ii)-height (`F4ii/Table.lean`). -/
def posNFii (x : GenF) : ℕ := posTabFii.getD (posNF x) 0

/-- The basis element at a position for row (ii). -/
def genAtFii (n : ℕ) : GenF := posListFii.getD n .E

theorem chk_posTabFii : (List.range 40).all (fun m =>
    posNF (genAtFii (posTabFii.getD m 0)) == m && decide (posTabFii.getD m 0 < 40)) = true := by
  decide +kernel

theorem genAtFii_posNFii (x : GenF) : genAtFii (posNFii x) = x := by
  have h := chk_posTabFii
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact posNF_injective (h _ (mem_range40F x)).1

theorem posNFii_injective : Function.Injective posNFii := fun x y h => by
  rw [← genAtFii_posNFii x, h, genAtFii_posNFii]

theorem posNFii_lt (x : GenF) : posNFii x < 40 := by
  have h := chk_posTabFii
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact (h _ (mem_range40F x)).2

theorem posNFii_genAtFii {n : ℕ} (hn : n < 40) : posNFii (genAtFii n) = n := by
  have key : ∀ m ∈ List.range 40, posNFii (genAtFii m) = m := by decide
  exact key n (List.mem_range.mpr hn)

theorem posNFii_cartF (i : Fin 4) : posNFii (cartF i) = 18 + i.val := by
  fin_cases i <;> rfl

theorem posNFii_V (s : SpinF) (d : Bool) : posNFii (.V s d) = posTabFii.getD (vposNF (idxSF s) d) 0 :=
  rfl

theorem isPosFii_iff (x : GenF) : IsPosFii x ↔ posNFii x < 18 := by
  rcases x with (⟨a, b⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | a | a) | _ | _ | _ | ⟨s, d⟩
  · fin_cases a <;> fin_cases b <;> simp only [IsPosFii, posNFii, posNF, posNB7] <;> decide
  · fin_cases a <;> fin_cases b <;>
      first | exact absurd h (by decide) | (simp only [IsPosFii, posNFii, posNF, posNB7]; decide)
  · fin_cases a <;> fin_cases b <;>
      first | exact absurd h (by decide) | (simp only [IsPosFii, posNFii, posNF, posNB7]; decide)
  · fin_cases a <;> simp only [IsPosFii, posNFii, posNF, posNB7] <;> decide
  · fin_cases a <;> simp only [IsPosFii, posNFii, posNF, posNB7] <;> decide
  · simp only [IsPosFii]; decide
  · simp only [IsPosFii]; decide
  · simp only [IsPosFii]; decide
  · simp only [IsPosFii]
    rw [posNFii_V]
    have key : ∀ S < 8, ∀ d : Bool, (sAtF S 0 = true ↔ posTabFii.getD (vposNF S d) 0 < 18) := by
      decide
    have k := key _ (idxSF_lt s) d
    rwa [sAtF_idxSF] at k

theorem isLowFii_iff (x : GenF) : IsLowFii x ↔ 22 ≤ posNFii x := by
  rcases x with (⟨a, b⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | a | a) | _ | _ | _ | ⟨s, d⟩
  · fin_cases a <;> fin_cases b <;> simp only [IsLowFii, posNFii, posNF, posNB7] <;> decide
  · fin_cases a <;> fin_cases b <;>
      first | exact absurd h (by decide) | (simp only [IsLowFii, posNFii, posNF, posNB7]; decide)
  · fin_cases a <;> fin_cases b <;>
      first | exact absurd h (by decide) | (simp only [IsLowFii, posNFii, posNF, posNB7]; decide)
  · fin_cases a <;> simp only [IsLowFii, posNFii, posNF, posNB7] <;> decide
  · fin_cases a <;> simp only [IsLowFii, posNFii, posNF, posNB7] <;> decide
  · simp only [IsLowFii]; decide
  · simp only [IsLowFii]; decide
  · simp only [IsLowFii]; decide
  · simp only [IsLowFii]
    rw [posNFii_V]
    have key : ∀ S < 8, ∀ d : Bool, (sAtF S 0 = false ↔ 22 ≤ posTabFii.getD (vposNF S d) 0) := by
      decide
    have k := key _ (idxSF_lt s) d
    rwa [sAtF_idxSF] at k

/-! ### Weights and heights -/

/-- The weights are additive in the table: if the position `p` occurs in the bracket of the positions
`m`, `n`, its weight is the sum of theirs (`wZF` is twice the weight). -/
theorem chk_wtFii : (List.range 40).all (fun m => (List.range 40).all fun n =>
    (brNF m n).all fun p => (List.range 4).all fun i => wZF i p.1 == wZF i m + wZF i n) = true := by
  decide +kernel

/-- **Weights are additive**: if `w` occurs in `[x, u]`, then `wt w = wt x + wt u` (twice the weights). -/
theorem bZF_wtFii {x u w : GenF} (h : bZF x u w ≠ 0) {i : ℕ} (hi : i < 4) :
    wZF i (posNF w) = wZF i (posNF x) + wZF i (posNF u) := by
  unfold bZF at h
  obtain ⟨p, hp, e⟩ : ∃ p ∈ brNF (posNF x) (posNF u), p.1 = posNF w := by
    by_contra hc
    simp only [not_exists, not_and] at hc
    exact h (cfF_eq_zero hc)
  have k := chk_wtFii
  simp only [List.all_eq_true, beq_iff_eq] at k
  rw [← e]
  exact k _ (mem_range40F x) _ (mem_range40F u) p hp i (List.mem_range.mpr hi)

theorem bZF_ne_zero_of_bcF {x u w : GenF} (h : bcF x u w ≠ 0) : bZF x u w ≠ 0 :=
  fun h' => h (by simp [bcF, h'])

/-- **Weights are additive**: if `w` occurs in `[x, u]`, then `wt w = wt x + wt u`. -/
theorem bcF_wtFii {K : Type u} [Field K] {x u w : GenF} (h : bcF x u w ≠ 0) (i : Fin 4) :
    wtStF K i w = wtStF K i x + wtStF K i u := by
  simp only [wtStF, bZF_wtFii (bZF_ne_zero_of_bcF h) i.isLt, Int.cast_add, add_div]

/-- Four times the (ii)-height of the weight of the basis element at the position `n` (of row (i)):
`12 w₀ + 4 w₁ + 2 w₂ + w₃` for twice the weight `w`. -/
def htZFii (n : ℕ) : ℤ := 12 * wZF 0 n + 4 * wZF 1 n + 2 * wZF 2 n + wZF 3 n

/-- Four times the (ii)-height of the weight of a basis element. -/
def htFii (x : GenF) : ℤ := htZFii (posNF x)

/-- `htFii x / 4` is the (ii)-height `6 x₁ + 2 x₂ + x₃ + h / 2` of the weight `(x₁, x₂, x₃, h)` of `x`, the
sum of its coefficients in the simple roots `½(ε_1 - ε_2 - ε_3 - δ)`, `δ`, `ε_2 - ε_3`, `ε_3`. -/
theorem htFii_eq {K : Type u} [Field K] [CharZero K] (x : GenF) :
    (htFii x : K) / 4
      = 6 * wtStF K 0 x + 2 * wtStF K 1 x + wtStF K 2 x + wtStF K 3 x / 2 := by
  have e0 : wtStF K 0 x = (wZF 0 (posNF x) : K) / 2 := rfl
  have e1 : wtStF K 1 x = (wZF 1 (posNF x) : K) / 2 := rfl
  have e2 : wtStF K 2 x = (wZF 2 (posNF x) : K) / 2 := rfl
  have e3 : wtStF K 3 x = (wZF 3 (posNF x) : K) / 2 := rfl
  rw [e0, e1, e2, e3, htFii, htZFii]
  push_cast
  ring

theorem chk_htFii : (List.range 40).all (fun n =>
    (decide (posTabFii.getD n 0 < 18) == decide (0 < htZFii n)) &&
      (decide (22 ≤ posTabFii.getD n 0) == decide (htZFii n < 0))) = true := by
  decide +kernel

theorem chk_sortFii : (List.range 40).all (fun m => (List.range 40).all fun n =>
    !decide (htZFii m < htZFii n) || decide (posTabFii.getD n 0 < posTabFii.getD m 0)) = true := by
  decide +kernel

/-- **The positive generators of row (ii) are the basis elements of positive height.** -/
theorem htFii_pos_iff (x : GenF) : 0 < htFii x ↔ IsPosFii x := by
  have h := chk_htFii
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at h
  rw [isPosFii_iff]
  exact (h _ (mem_range40F x)).1.symm

/-- **The lowering generators of row (ii) are the basis elements of negative height.** -/
theorem htFii_neg_iff (x : GenF) : htFii x < 0 ↔ IsLowFii x := by
  have h := chk_htFii
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at h
  rw [isLowFii_iff]
  exact (h _ (mem_range40F x)).2.symm

/-- The positions decrease with the height. -/
theorem posNFii_lt_of_htFii {u w : GenF} (h : htFii u < htFii w) : posNFii w < posNFii u := by
  have k := chk_sortFii
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, not_lt] at k
  exact (k _ (mem_range40F u) _ (mem_range40F w)).resolve_left (not_le.mpr h)

/-- The height is additive in the brackets. -/
theorem htFii_add {x u w : GenF} (h : bcF x u w ≠ 0) : htFii w = htFii x + htFii u := by
  have h' := bZF_ne_zero_of_bcF h
  simp only [htFii, htZFii, bZF_wtFii h' (show 0 < 4 by omega), bZF_wtFii h' (show 1 < 4 by omega),
    bZF_wtFii h' (show 2 < 4 by omega), bZF_wtFii h' (show 3 < 4 by omega)]
  ring

/-! ### The triangular shape -/

/-- The positive generators of row (ii) raise the position: `[x, u]` has its components at smaller
positions. -/
theorem bcF_upperFii {x : GenF} (hx : IsPosFii x) {u w : GenF} (h : bcF x u w ≠ 0) :
    posNFii w < posNFii u := by
  refine posNFii_lt_of_htFii ?_
  rw [htFii_add h]
  have := (htFii_pos_iff x).mpr hx
  omega

/-- The lowering generators of row (ii) lower the position. -/
theorem bcF_lowerFii {x : GenF} (hx : IsLowFii x) {u w : GenF} (h : bcF x u w ≠ 0) :
    posNFii u < posNFii w := by
  refine posNFii_lt_of_htFii ?_
  rw [htFii_add h]
  have := (htFii_neg_iff x).mpr hx
  omega

end OddSingularVector
