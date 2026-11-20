/-
The structure constants of `F(4)` and its adjoint matrices.

* The tables of `F4/Table.lean` as functions of positions: `brNF m n` (the bracket of the basis
  elements at the positions `m`, `n`, a sparse vector with coefficients times `2`), `mZF n i j`
  (the entry `(i, j)` of the matrix of the element of `so(7)` at the position `n`), `gZF P i j`
  (the Clifford matrix `γ(e_p)`, `P = idxWF p`), `spZF n i j` (the spin matrix, times `2`),
  `mu7NF`, `omZF`, `wZF` (twice the weights), `kindNF`, `oddNF`.
* `bcF x y z : ℚ`, the coefficient of `z` in `[x, y]` (`bZF x y z / 2`: the denominator of the
  table is `denomF = 2`), and `adF K x`, the matrix of `ad x` (`adF K x w u = bcF x u w`);
  `sum_bcF_smul`: a sum against `bcF x y ·` is a sum over the support of the table.
* The data of `Defs/F4.lean` from the tables (`[CharZero K]`), from the same identities over `ℚ`
  (checked by the kernel) and the fact that the definitions commute with `Rat.cast`:
  `matB7_eq`, `gamF_eq`, `omF_eq`, and `spinF_eq`:
  `spinF K x t s = spZF (posNB7 x) (idxSF t) (idxSF s) / 2`; for the last one the products of
  the Clifford matrices are computed through `sum_SpinF` and an integer kernel check
  (`chk_spinF`), so the kernel never sums over the functions `Fin 3 → Bool`.
* Kernel checks of the shape of the table and their consequences: the indices are positions
  (`chk_wfF`), the parities (`bcF_parity`), super antisymmetry (`bcF_antisymm`), the triangular
  shape for the positive and the lowering generators (`bcF_upper`, `bcF_lower`), the Cartan
  elements (`bcF_cart`).
* `jacLF m n k`: the super Jacobi identity on the positions `(m, n, k)` as a sparse vector, and the
  row check `jacRowChkF m` (run by the kernel in `F4/Jacobi{A..E}.lean`).

This follows `G3/Struct.lean`.
-/
import OddSingularVector.F4.Index

namespace OddSingularVector

open Finset

universe u

/-! ### The tables as functions of positions -/

/-- The bracket of the basis elements at the positions `m`, `n` (coefficients times `2`). -/
def brNF (m n : ℕ) : List (ℕ × ℤ) := (brTabF.getD m []).getD n []

/-- The kind of a position: `0` for `G _`, `1` for `E`, `2` for `F`, `3` for `H`, `4` for
`V _ _`. -/
def kindNF (n : ℕ) : ℕ := kindTabF.getD n 5

/-- The parity of a position. -/
def oddNF (n : ℕ) : Bool := kindNF n == 4

/-- The positions of the basis elements of `so(7)`. -/
def isGNF (n : ℕ) : Bool := kindNF n == 0

/-- The sign `(-1)^{|m||n|}` of two positions. -/
def sZF (m n : ℕ) : ℤ := if oddNF m && oddNF n then -1 else 1

/-- The entry at the index `k = 7 i + j` of the matrix of the element of `so(7)` at the position
`n`. -/
def mZkF (n k : ℕ) : ℤ := cfF (matTabF.getD n []) k

/-- The entry `(i, j)` of the matrix of the element of `so(7)` at the position `n`. -/
def mZF (n i j : ℕ) : ℤ := mZkF n (7 * i + j)

/-- The entry `(i, j)` of the Clifford matrix `γ(e_p)`, `P = idxWF p`. -/
def gZF (P i j : ℕ) : ℤ := cfF (gamTabF.getD P []) (8 * i + j)

/-- The entry `(i, j)` of the spin matrix of the element of `so(7)` at the position `n` (times
`2`). -/
def spZF (n i j : ℕ) : ℤ := cfF (spinTabF.getD n []) (8 * i + j)

/-- `μ₇(s, t)` for the indices `S`, `T` (coefficients times `4`). -/
def mu7NF (S T : ℕ) : List (ℕ × ℤ) := mu7TabF.getD (8 * S + T) []

/-- `omF` on the indices: `T = 7 - S` is the complement of `S`. -/
def omZF (S T : ℕ) : ℤ := if S + T = 7 then omTabF.getD S 0 else 0

/-- Twice the coordinate `i` of the weight of the basis element at the position `n`. -/
def wZF (i n : ℕ) : ℤ :=
  match wtTabF.getD n (0, 0, 0, 0) with
  | (a, b, c, d) => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

/-- `psiF` with integer values. -/
def psiZF : Bool → Bool → ℤ
  | false, true => 1
  | true, false => -1
  | _, _ => 0

/-- The positions of the basis elements of `so(7)`. -/
def gposLF : List ℕ := (List.range 40).filter fun n => isGNF n

/-- `tr(mat y · mat z)` for the elements of `so(7)` at the positions `Y`, `Z`. -/
def gramZF (Y Z : ℕ) : ℤ := sum7F fun I => sum7F fun R => mZF Y I R * mZF Z R I

/-! ### The structure constants -/

/-- Twice the coefficient of `z` in `[x, y]`. -/
def bZF (x y z : GenF) : ℤ := cfF (brNF (posNF x) (posNF y)) (posNF z)

/-- **The structure constants**: `bcF x y z` is the coefficient of `z` in `[x, y]`. -/
def bcF (x y z : GenF) : ℚ := (bZF x y z : ℚ) / 2

/-- The common denominator of the table `brNF`: `bcF = bZF / denomF`. -/
def denomF : ℕ := 2

theorem bcF_eq_denomF (x y z : GenF) : bcF x y z = (bZF x y z : ℚ) / denomF := by
  simp [bcF, denomF]

variable (K : Type u) [Field K]

/-- The matrix of `ad x`: the entry `(w, u)` is the coefficient of `w` in `[x, u]`. -/
def adF (x : GenF) : Matrix GenF GenF K := fun w u => (bcF x u w : K)

variable {K}

theorem adF_apply (x w u : GenF) : adF K x w u = (bcF x u w : K) := rfl

theorem bcF_cast [CharZero K] (x y z : GenF) : ((bcF x y z : ℚ) : K) = (bZF x y z : K) / 2 := by
  simp [bcF]

/-! ### The matrices, the spin module and the forms -/

theorem chk_matB7_rat : posListB7F.all (fun g => listW7F.all fun i => listW7F.all fun j =>
    decide (matB7 ℚ g i j = (mZF (posNB7 g) (idxWF i) (idxWF j) : ℚ))) = true := by
  decide +kernel

/-- The matrices of `so(7)` over `ℚ`, from the table. -/
theorem matB7_rat (g : GenB7) (i j : W7F) :
    matB7 ℚ g i j = (mZF (posNB7 g) (idxWF i) (idxWF j) : ℚ) := by
  have h := chk_matB7_rat
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h g (mem_posListB7F g) i (mem_listW7F i) j (mem_listW7F j)

theorem mat_map_ratF [CharZero K] (g : Gen 0 3) (i j : W7F) :
    ((mat ℚ true g i j : ℚ) : K) = mat K true g i j := by
  cases g <;> simp only [mat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.single_apply, sigT, tauP, tauQ, rhoP, smul_eq_mul, ite_true] <;> push_cast <;>
    split_ifs <;> simp

/-- The matrices of `so(7)` over `K` are the images of the matrices over `ℚ`. -/
theorem matB7_map_rat [CharZero K] (g : GenB7) (i j : W7F) :
    ((matB7 ℚ g i j : ℚ) : K) = matB7 K g i j := by
  rcases g with ⟨a, b⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | a | a
  · exact mat_map_ratF (K := K) (.T a b) i j
  · exact mat_map_ratF (K := K) (.P a b) i j
  · exact mat_map_ratF (K := K) (.Q a b) i j
  · exact mat_map_ratF (K := K) (.Rp a) i j
  · exact mat_map_ratF (K := K) (.Rm a) i j

/-- **The matrices of `so(7)`, from the table.** -/
theorem matB7_eq [CharZero K] (g : GenB7) (i j : W7F) :
    matB7 K g i j = (mZF (posNB7 g) (idxWF i) (idxWF j) : K) := by
  rw [← matB7_map_rat, matB7_rat]
  push_cast
  rfl

theorem chk_gamF_rat : listW7F.all (fun p => listSF.all fun t => listSF.all fun s =>
    decide (gamF ℚ p t s = (gZF (idxWF p) (idxSF t) (idxSF s) : ℚ))) = true := by
  decide +kernel

theorem gamF_rat (p : W7F) (t s : SpinF) :
    gamF ℚ p t s = (gZF (idxWF p) (idxSF t) (idxSF s) : ℚ) := by
  have h := chk_gamF_rat
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h p (mem_listW7F p) t (mem_listSF t) s (mem_listSF s)

theorem creF_map_rat [CharZero K] (a : Idx 0 3) (t s : SpinF) :
    ((creF ℚ a t s : ℚ) : K) = creF K a t s := by
  unfold creF
  split_ifs <;> push_cast <;> rfl

theorem parF_map_rat [CharZero K] (t s : SpinF) : ((parF ℚ t s : ℚ) : K) = parF K t s := by
  unfold parF
  simp only [Matrix.diagonal_apply]
  split_ifs <;> push_cast <;> rfl

theorem gamF_map_rat [CharZero K] (p : W7F) (t s : SpinF) :
    ((gamF ℚ p t s : ℚ) : K) = gamF K p t s := by
  rcases p with _ | ⟨_ | _, a⟩
  · exact parF_map_rat t s
  · simp only [gamF, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [creF_map_rat]
  · simp only [gamF, Matrix.transpose_apply]
    exact creF_map_rat a s t

/-- **The Clifford matrices, from the table.** -/
theorem gamF_eq [CharZero K] (p : W7F) (t s : SpinF) :
    gamF K p t s = (gZF (idxWF p) (idxSF t) (idxSF s) : K) := by
  rw [← gamF_map_rat, gamF_rat]
  push_cast
  rfl

/-- The spin matrices from the Clifford matrices: `2 σ(u ∧ v) = ½ (γ u γ v - γ v γ u)`, checked
with integers. -/
theorem chk_spinF : posListB7F.all (fun g => (List.range 8).all fun T => (List.range 8).all fun S =>
    2 * spZF (posNB7 g) T S == sum8F (fun R =>
      gZF (idxWF (wedgeB7 g).1) T R * gZF (idxWF (wedgeB7 g).2) R S
        - gZF (idxWF (wedgeB7 g).2) T R * gZF (idxWF (wedgeB7 g).1) R S)) = true := by
  decide +kernel

/-- **The spin representation, from the table.** -/
theorem spinF_eq [CharZero K] (x : GenB7) (t s : SpinF) :
    spinF K x t s = (spZF (posNB7 x) (idxSF t) (idxSF s) : K) / 2 := by
  have h := chk_spinF
  simp only [List.all_eq_true, beq_iff_eq] at h
  have c := h x (mem_posListB7F x) _ (List.mem_range.mpr (idxSF_lt t)) _
    (List.mem_range.mpr (idxSF_lt s))
  have c' := congrArg (fun z : ℤ => (z : K)) c
  simp only [sum8F] at c'
  push_cast at c'
  simp only [spinF, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, gamF_eq, smul_eq_mul]
  rw [sum_SpinF (fun R => (gZF (idxWF (wedgeB7 x).1) (idxSF t) R : K) *
      (gZF (idxWF (wedgeB7 x).2) R (idxSF s) : K)),
    sum_SpinF (fun R => (gZF (idxWF (wedgeB7 x).2) (idxSF t) R : K) *
      (gZF (idxWF (wedgeB7 x).1) R (idxSF s) : K))]
  simp only [sum8F]
  linear_combination (-1 / 4 : K) * c'

theorem chk_omF_rat : listSF.all (fun s => listSF.all fun t =>
    decide (omF ℚ s t = (omZF (idxSF s) (idxSF t) : ℚ))) = true := by
  decide +kernel

theorem omF_map_rat [CharZero K] (s t : SpinF) : ((omF ℚ s t : ℚ) : K) = omF K s t := by
  unfold omF
  split_ifs <;> push_cast <;> rfl

/-- **The invariant form of the spin module, from the table.** -/
theorem omF_eq [CharZero K] (s t : SpinF) : omF K s t = (omZF (idxSF s) (idxSF t) : K) := by
  have h := chk_omF_rat
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  rw [← omF_map_rat, h s (mem_listSF s) t (mem_listSF t)]
  push_cast
  rfl

theorem psiF_eq (d d' : Bool) : psiF K d d' = (psiZF d d' : K) := by
  cases d <;> cases d' <;> simp [psiF, psiZF]

/-! ### Kernel checks of the shape of the table -/

theorem chk_wfF : (List.range 40).all (fun m => (List.range 40).all fun n =>
    (brNF m n).all fun p => decide (p.1 < 40)) = true := by
  decide +kernel

theorem chk_parF : (List.range 40).all (fun m => (List.range 40).all fun n =>
    (brNF m n).all fun p => oddNF p.1 == xor (oddNF m) (oddNF n)) = true := by
  decide +kernel

theorem chk_antisymmF : (List.range 40).all (fun m => (List.range 40).all fun n =>
    eqCfF (brNF n m) (scaleF (-sZF m n) (brNF m n))) = true := by
  decide +kernel

theorem chk_triF : (List.range 40).all (fun m => (List.range 40).all fun n =>
    (brNF m n).all fun p => (!decide (m < 18) || decide (p.1 < n)) &&
      (!decide (22 ≤ m) || decide (n < p.1))) = true := by
  decide +kernel

theorem chk_cartF : (List.range 4).all (fun i => (List.range 40).all fun n =>
    brNF (18 + i) n == if wZF i n = 0 then [] else [(n, wZF i n)]) = true := by
  decide +kernel

theorem chk_gparF : posListF.all (fun x => gparF x == oddNF (posNF x)) = true := by
  decide +kernel

/-- The super Jacobi identity on the positions `(m, n, k)`, as a sparse vector:
`[x, [y, u]] - (-1)^{|x||y|} [y, [x, u]] - [[x, y], u]` (times `4`). -/
def jacLF (m n k : ℕ) : List (ℕ × ℤ) :=
  actF (fun v => brNF m v) (brNF n k) ++ scaleF (-sZF m n) (actF (fun v => brNF n v) (brNF m k))
    ++ scaleF (-1) (actF (fun v => brNF v k) (brNF m n))

/-- The super Jacobi identity for the first argument at the position `m` (checked in
`F4/Jacobi{A..E}.lean`). -/
def jacRowChkF (m : ℕ) : Bool :=
  (List.range 40).all fun n => (List.range 40).all fun k => eqCfF (jacLF m n k) []

/-! ### Consequences -/

theorem mem_range40F (x : GenF) : posNF x ∈ List.range 40 := List.mem_range.mpr (posNF_lt x)

theorem brNF_wf (m n : ℕ) (hm : m < 40) (hn : n < 40) : ∀ p ∈ brNF m n, p.1 < 40 := by
  have h := chk_wfF
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h m (List.mem_range.mpr hm) n (List.mem_range.mpr hn)

theorem brNF_pos (x y : GenF) : ∀ p ∈ brNF (posNF x) (posNF y), posNF (genAtF p.1) = p.1 :=
  fun p hp => posNF_genAtF (brNF_wf _ _ (posNF_lt x) (posNF_lt y) p hp)

/-- A sum against the structure constants is a sum over the support of the table. -/
theorem sum_bZF_smul {M : Type*} [AddCommGroup M] [Module K M] (x y : GenF) (g : GenF → M) :
    ∑ z, (bZF x y z : K) • g z
      = ((brNF (posNF x) (posNF y)).map fun p => ((p.2 : ℤ) : K) • g (genAtF p.1)).sum :=
  sum_cfF_smul posNF genAtF genAtF_posNF g _ (brNF_pos x y)

theorem sum_bcF_smul [CharZero K] {M : Type*} [AddCommGroup M] [Module K M] (x y : GenF)
    (g : GenF → M) :
    ∑ z, (bcF x y z : K) • g z
      = (2 : K)⁻¹ •
          ((brNF (posNF x) (posNF y)).map fun p => ((p.2 : ℤ) : K) • g (genAtF p.1)).sum := by
  rw [← sum_bZF_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [bcF_cast, smul_smul, div_eq_inv_mul]

theorem gparF_eq (x : GenF) : gparF x = oddNF (posNF x) := by
  have h := chk_gparF
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h x (mem_posListF x)

theorem sgF_eq_cast (x y : GenF) : sgF K x y = ((sZF (posNF x) (posNF y) : ℤ) : K) := by
  unfold sgF sZF
  rw [gparF_eq, gparF_eq]
  split_ifs <;> simp

theorem sgF_mul_self (x y : GenF) : sgF K x y * sgF K x y = 1 := by
  unfold sgF
  split_ifs <;> simp

theorem sgF_comm (x y : GenF) : sgF K y x = sgF K x y := by
  unfold sgF
  rw [Bool.and_comm]

/-- The parities: `[x, y]` has the parity `|x| + |y|`. -/
theorem bZF_parity {x y z : GenF} (h : bZF x y z ≠ 0) : gparF z = xor (gparF x) (gparF y) := by
  rw [gparF_eq, gparF_eq, gparF_eq]
  unfold bZF at h
  by_contra hc
  apply h
  apply cfF_eq_zero
  intro p hp e
  have k := chk_parF
  simp only [List.all_eq_true, beq_iff_eq] at k
  have k' := k _ (mem_range40F x) _ (mem_range40F y) p hp
  rw [e] at k'
  exact hc k'

theorem bcF_parity {x y z : GenF} (h : bcF x y z ≠ 0) : gparF z = xor (gparF x) (gparF y) := by
  refine bZF_parity fun h' => h ?_
  simp [bcF, h']

theorem cfF_antisymm (m n : ℕ) (hm : m < 40) (hn : n < 40) (k : ℕ) :
    cfF (brNF n m) k = -sZF m n * cfF (brNF m n) k := by
  have h := chk_antisymmF
  simp only [List.all_eq_true] at h
  rw [cfF_eq_of_eqCfF (h m (List.mem_range.mpr hm) n (List.mem_range.mpr hn)) k, cfF_scaleF]

theorem bZF_antisymm (x y z : GenF) :
    bZF y x z = -sZF (posNF x) (posNF y) * bZF x y z :=
  cfF_antisymm _ _ (posNF_lt x) (posNF_lt y) _

/-- **Super antisymmetry** of the structure constants. -/
theorem bcF_antisymm [CharZero K] (x y z : GenF) :
    (bcF y x z : K) = -(sgF K x y) * (bcF x y z : K) := by
  rw [bcF_cast, bcF_cast, bZF_antisymm, sgF_eq_cast]
  push_cast
  ring

/-! ### Positive, lowering and Cartan generators -/

/-- The lowering generators: the negative root vectors of `so(7)` (`T a b` with `a > b`, `Q a b`,
`Rm a`), `F`, and the `V s true`. -/
def IsLowF : GenF → Prop
  | .G (.T a b) => b < a
  | .G (.P _ _ _) => False
  | .G (.Q _ _ _) => True
  | .G (.Rp _) => False
  | .G (.Rm _) => True
  | .E => False
  | .F => True
  | .H => False
  | .V _ d => d = true

theorem isPosF_iff (x : GenF) : IsPosF x ↔ posNF x < 18 := by
  rcases x with (⟨a, b⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | a | a) | _ | _ | _ | ⟨s, d⟩
  · fin_cases a <;> fin_cases b <;> simp only [IsPosF, posNF, posNB7] <;> decide
  · fin_cases a <;> fin_cases b <;>
      first | exact absurd h (by decide) | (simp only [IsPosF, posNF, posNB7]; decide)
  · fin_cases a <;> fin_cases b <;>
      first | exact absurd h (by decide) | (simp only [IsPosF, posNF, posNB7]; decide)
  · fin_cases a <;> simp only [IsPosF, posNF, posNB7] <;> decide
  · fin_cases a <;> simp only [IsPosF, posNF, posNB7] <;> decide
  · simp only [IsPosF]; decide
  · simp only [IsPosF]; decide
  · simp only [IsPosF]; decide
  · simp only [IsPosF]
    rw [posNF_V]
    have key : ∀ S < 8, ∀ d : Bool, (d = false ↔ vposNF S d < 18) := by decide
    exact key _ (idxSF_lt s) d

theorem isLowF_iff (x : GenF) : IsLowF x ↔ 22 ≤ posNF x := by
  rcases x with (⟨a, b⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | a | a) | _ | _ | _ | ⟨s, d⟩
  · fin_cases a <;> fin_cases b <;> simp only [IsLowF, posNF, posNB7] <;> decide
  · fin_cases a <;> fin_cases b <;>
      first | exact absurd h (by decide) | (simp only [IsLowF, posNF, posNB7]; decide)
  · fin_cases a <;> fin_cases b <;>
      first | exact absurd h (by decide) | (simp only [IsLowF, posNF, posNB7]; decide)
  · fin_cases a <;> simp only [IsLowF, posNF, posNB7] <;> decide
  · fin_cases a <;> simp only [IsLowF, posNF, posNB7] <;> decide
  · simp only [IsLowF]; decide
  · simp only [IsLowF]; decide
  · simp only [IsLowF]; decide
  · simp only [IsLowF]
    rw [posNF_V]
    have key : ∀ S < 8, ∀ d : Bool, (d = true ↔ 22 ≤ vposNF S d) := by decide
    exact key _ (idxSF_lt s) d

theorem posNF_cartF (i : Fin 4) : posNF (cartF i) = 18 + i.val := by
  fin_cases i <;> rfl

theorem bZF_tri {x u w : GenF} (h : bZF x u w ≠ 0) :
    (IsPosF x → posNF w < posNF u) ∧ (IsLowF x → posNF u < posNF w) := by
  unfold bZF at h
  obtain ⟨p, hp, e⟩ : ∃ p ∈ brNF (posNF x) (posNF u), p.1 = posNF w := by
    by_contra hc
    simp only [not_exists, not_and] at hc
    exact h (cfF_eq_zero hc)
  have k := chk_triF
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, not_lt] at k
  obtain ⟨k1, k2⟩ := k _ (mem_range40F x) _ (mem_range40F u) p hp
  rw [e] at k1 k2
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [isPosF_iff] at hx
    exact k1.resolve_left (not_le.mpr hx)
  · rw [isLowF_iff] at hx
    exact k2.resolve_left (not_not.mpr hx)

/-- The positive generators raise the position: `[x, u]` has its components at smaller
positions. -/
theorem bcF_upper {x : GenF} (hx : IsPosF x) {u w : GenF} (h : bcF x u w ≠ 0) :
    posNF w < posNF u :=
  (bZF_tri (fun h' => h (by simp [bcF, h']))).1 hx

/-- The lowering generators lower the position. -/
theorem bcF_lower {x : GenF} (hx : IsLowF x) {u w : GenF} (h : bcF x u w ≠ 0) :
    posNF u < posNF w :=
  (bZF_tri (fun h' => h (by simp [bcF, h']))).2 hx

variable (K) in
/-- The value `μ(cartF i)` of the weight `μ` of a basis element (`wZF` is twice the weight). -/
def wtStF (i : Fin 4) (u : GenF) : K := (wZF i.val (posNF u) : K) / 2

/-- The Cartan elements act diagonally, by the weights. -/
theorem bcF_cart [CharZero K] (i : Fin 4) (u w : GenF) :
    (bcF (cartF i) u w : K) = if w = u then wtStF K i u else 0 := by
  have h := chk_cartF
  simp only [List.all_eq_true, beq_iff_eq] at h
  have e := h i.val (List.mem_range.mpr i.isLt) (posNF u) (mem_range40F u)
  rw [bcF_cast]
  unfold bZF
  rw [posNF_cartF, e]
  split_ifs with h1 h2 h2
  · subst h2
    simp [wtStF, h1]
  · simp
  · subst h2
    simp [cfF, wtStF]
  · rw [cfF_cons, ite_eq_right (fun e' => h2 (posNF_injective e'.symm))]
    simp

end OddSingularVector
