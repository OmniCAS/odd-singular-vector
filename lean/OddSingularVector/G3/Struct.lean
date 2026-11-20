/-
The structure constants of `G(3)` and its adjoint matrices.

* The tables of `G3/Table.lean` as functions of positions: `brNG m n` (the bracket of the basis
  elements at the positions `m`, `n`, a sparse vector with coefficients times `2`), `mZG n i j`
  (the entry `(i, j)` of the matrix of the element of `G_2` at the position `n`, times `2`),
  `mu7NG`, `wZG` (weights), `kindNG`, `oddNG`.
* `bcG x y z : ℚ`, the coefficient of `z` in `[x, y]` (`bZG x y z / 2`), and `adG K x`, the matrix
  of `ad x` (`adG K x w u = bcG x u w`); `sum_bcG_smul`: a sum against `bcG x y ·` is a sum over
  the support of the table.
* `matG2_eq`: `matG2 K g i j = mZG (posN2 g) (idxWG i) (idxWG j) / 2` (`[CharZero K]`), from the
  same identity over `ℚ` (checked by the kernel) and `matG2 K g = (matG2 ℚ g).map Rat.cast`
  (`matG2_map_rat`).
* Kernel checks of the shape of the table and their consequences: the indices are positions
  (`chk_wfG`), the parities (`bcG_parity`), super antisymmetry (`bcG_antisymm`), the triangular
  shape for the positive and the lowering generators (`bcG_upper`, `bcG_lower`), the Cartan
  elements (`bcG_cart`).
* `jacLG m n k`: the super Jacobi identity on the positions `(m, n, k)` as a sparse vector, and the
  row check `jacRowChkG m` (run by the kernel in `G3/Jacobi{A..D}.lean`).
-/
import OddSingularVector.G3.Index

namespace OddSingularVector

open Finset

universe u

/-! ### The tables as functions of positions -/

/-- The bracket of the basis elements at the positions `m`, `n` (coefficients times `2`). -/
def brNG (m n : ℕ) : List (ℕ × ℤ) := (brTabG.getD m []).getD n []

/-- The kind of a position: `0` for `G _`, `1` for `E`, `2` for `F`, `3` for `H`, `4` for
`V _ _`. -/
def kindNG (n : ℕ) : ℕ := kindTabG.getD n 5

/-- The parity of a position. -/
def oddNG (n : ℕ) : Bool := kindNG n == 4

/-- The positions of the basis elements of `G_2`. -/
def isGNG (n : ℕ) : Bool := kindNG n == 0

/-- The sign `(-1)^{|m||n|}` of two positions. -/
def sZG (m n : ℕ) : ℤ := if oddNG m && oddNG n then -1 else 1

/-- The entry at the index `k = 7 i + j` of the matrix of the element of `G_2` at the position `n`
(times `2`). -/
def mZkG (n k : ℕ) : ℤ := cfG (matTabG.getD n []) k

/-- The entry `(i, j)` of the matrix of the element of `G_2` at the position `n` (times `2`). -/
def mZG (n i j : ℕ) : ℤ := mZkG n (7 * i + j)

/-- `μ₇(p, q)` for the indices `P`, `Q` (coefficients times `6`). -/
def mu7NG (P Q : ℕ) : List (ℕ × ℤ) := mu7TabG.getD (7 * P + Q) []

/-- The coordinate `i` of the weight of the basis element at the position `n`. -/
def wZG (i n : ℕ) : ℤ :=
  match wtTabG.getD n (0, 0, 0) with
  | (a, b, c) => if i = 0 then a else if i = 1 then b else c

/-- `psiG` with integer values. -/
def psiZG : Bool → Bool → ℤ
  | false, true => 1
  | true, false => -1
  | _, _ => 0

/-- `bW7` on the indices. -/
def bW7ZG (P Q : ℕ) : ℤ :=
  if (P < 3 ∧ Q = P + 3) ∨ (3 ≤ P ∧ P < 6 ∧ P = Q + 3) ∨ (P = 6 ∧ Q = 6) then 1 else 0

/-- The positions of the basis elements of `G_2`. -/
def gposLG : List ℕ := (List.range 31).filter fun n => isGNG n

/-- `4 tr(mat y · mat z)` for the elements of `G_2` at the positions `Y`, `Z`. -/
def gramZG (Y Z : ℕ) : ℤ := sum7G fun I => sum7G fun R => mZG Y I R * mZG Z R I

/-! ### The structure constants -/

/-- Twice the coefficient of `z` in `[x, y]`. -/
def bZG (x y z : GenG) : ℤ := cfG (brNG (posNG x) (posNG y)) (posNG z)

/-- **The structure constants**: `bcG x y z` is the coefficient of `z` in `[x, y]`. -/
def bcG (x y z : GenG) : ℚ := (bZG x y z : ℚ) / 2

variable (K : Type u) [Field K]

/-- The matrix of `ad x`: the entry `(w, u)` is the coefficient of `w` in `[x, u]`. -/
def adG (x : GenG) : Matrix GenG GenG K := fun w u => (bcG x u w : K)

variable {K}

theorem adG_apply (x w u : GenG) : adG K x w u = (bcG x u w : K) := rfl

theorem bcG_cast [CharZero K] (x y z : GenG) : ((bcG x y z : ℚ) : K) = (bZG x y z : K) / 2 := by
  simp [bcG]

/-! ### The matrices and the forms -/

theorem mem_listW7G (p : W7) : p ∈ listW7G := by
  rcases p with _ | ⟨_ | _, a⟩
  · simp [listW7G]
  · fin_cases a <;> simp [listW7G]
  · fin_cases a <;> simp [listW7G]

theorem chk_matG2_rat : posList2G.all (fun g => listW7G.all fun i => listW7G.all fun j =>
    decide (matG2 ℚ g i j = (mZG (posN2 g) (idxWG i) (idxWG j) : ℚ) / 2)) = true := by
  decide +kernel

/-- The matrices of `G_2` over `ℚ`, from the table. -/
theorem matG2_rat (g : GenG2) (i j : W7) :
    matG2 ℚ g i j = (mZG (posN2 g) (idxWG i) (idxWG j) : ℚ) / 2 := by
  have h := chk_matG2_rat
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h g (mem_posList2G g) i (mem_listW7G i) j (mem_listW7G j)

theorem mat_map_rat [CharZero K] (g : Gen 0 3) (i j : W7) :
    ((mat ℚ true g i j : ℚ) : K) = mat K true g i j := by
  cases g <;> simp only [mat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.single_apply, sigT, tauP, tauQ, rhoP, smul_eq_mul, ite_true] <;> push_cast <;>
    split_ifs <;> simp

/-- The matrices of `G_2` over `K` are the images of the matrices over `ℚ`. -/
theorem matG2_map_rat [CharZero K] (g : GenG2) (i j : W7) :
    ((matG2 ℚ g i j : ℚ) : K) = matG2 K g i j := by
  rcases g with ⟨a, b, h⟩ | ⟨_ | _, a⟩ | j
  · exact mat_map_rat (K := K) (.T a b) i j
  · simp only [matG2, Matrix.add_apply]
    push_cast
    rw [mat_map_rat, mat_map_rat]
  · simp only [matG2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [mat_map_rat, mat_map_rat]
  · fin_cases j <;> simp only [matG2, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul] <;> push_cast <;> simp only [mat_map_rat]

theorem matG2_map [CharZero K] (g : GenG2) : (matG2 ℚ g).map (Rat.cast : ℚ → K) = matG2 K g := by
  ext i j
  exact matG2_map_rat g i j

/-- **The matrices of `G_2`, from the table.** -/
theorem matG2_eq [CharZero K] (g : GenG2) (i j : W7) :
    matG2 K g i j = (mZG (posN2 g) (idxWG i) (idxWG j) : K) / 2 := by
  rw [← matG2_map_rat, matG2_rat]
  push_cast
  ring

theorem psiG_eq (d d' : Bool) : psiG K d d' = (psiZG d d' : K) := by
  cases d <;> cases d' <;> simp [psiG, psiZG]

theorem chk_bW7_rat : listW7G.all (fun p => listW7G.all fun q =>
    decide (bW7 ℚ p q = (bW7ZG (idxWG p) (idxWG q) : ℚ))) = true := by
  decide +kernel

theorem bW7_map_rat [CharZero K] (p q : W7) : ((bW7 ℚ p q : ℚ) : K) = bW7 K p q := by
  rcases p with _ | ⟨_, _⟩ <;> rcases q with _ | ⟨_, _⟩ <;> simp only [bW7] <;>
    (try split_ifs) <;> simp

theorem bW7_eq [CharZero K] (p q : W7) : bW7 K p q = (bW7ZG (idxWG p) (idxWG q) : K) := by
  have h := chk_bW7_rat
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  rw [← bW7_map_rat, h p (mem_listW7G p) q (mem_listW7G q)]
  push_cast
  rfl

/-! ### Kernel checks of the shape of the table -/

theorem chk_wfG : (List.range 31).all (fun m => (List.range 31).all fun n =>
    (brNG m n).all fun p => decide (p.1 < 31)) = true := by
  decide +kernel

theorem chk_parG : (List.range 31).all (fun m => (List.range 31).all fun n =>
    (brNG m n).all fun p => oddNG p.1 == xor (oddNG m) (oddNG n)) = true := by
  decide +kernel

theorem chk_antisymmG : (List.range 31).all (fun m => (List.range 31).all fun n =>
    eqCfG (brNG n m) (scaleG (-sZG m n) (brNG m n))) = true := by
  decide +kernel

theorem chk_triG : (List.range 31).all (fun m => (List.range 31).all fun n =>
    (brNG m n).all fun p => (!decide (m < 14) || decide (p.1 < n)) &&
      (!decide (17 ≤ m) || decide (n < p.1))) = true := by
  decide +kernel

theorem chk_cartG : (List.range 3).all (fun i => (List.range 31).all fun n =>
    brNG (14 + i) n == if wZG i n = 0 then [] else [(n, 2 * wZG i n)]) = true := by
  decide +kernel

theorem chk_gparG : posListG.all (fun x => gparG x == oddNG (posNG x)) = true := by
  decide +kernel

/-- The super Jacobi identity on the positions `(m, n, k)`, as a sparse vector:
`[x, [y, u]] - (-1)^{|x||y|} [y, [x, u]] - [[x, y], u]` (times `4`). -/
def jacLG (m n k : ℕ) : List (ℕ × ℤ) :=
  actG (fun v => brNG m v) (brNG n k) ++ scaleG (-sZG m n) (actG (fun v => brNG n v) (brNG m k))
    ++ scaleG (-1) (actG (fun v => brNG v k) (brNG m n))

/-- The super Jacobi identity for the first argument at the position `m` (checked in
`G3/Jacobi{A..D}.lean`). -/
def jacRowChkG (m : ℕ) : Bool :=
  (List.range 31).all fun n => (List.range 31).all fun k => eqCfG (jacLG m n k) []

/-! ### Consequences -/

theorem mem_range31 (x : GenG) : posNG x ∈ List.range 31 := List.mem_range.mpr (posNG_lt x)

theorem brNG_wf (m n : ℕ) (hm : m < 31) (hn : n < 31) : ∀ p ∈ brNG m n, p.1 < 31 := by
  have h := chk_wfG
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h m (List.mem_range.mpr hm) n (List.mem_range.mpr hn)

theorem brNG_pos (x y : GenG) : ∀ p ∈ brNG (posNG x) (posNG y), posNG (genAtG p.1) = p.1 :=
  fun p hp => posNG_genAtG (brNG_wf _ _ (posNG_lt x) (posNG_lt y) p hp)

/-- A sum against the structure constants is a sum over the support of the table. -/
theorem sum_bZG_smul {M : Type*} [AddCommGroup M] [Module K M] (x y : GenG) (g : GenG → M) :
    ∑ z, (bZG x y z : K) • g z
      = ((brNG (posNG x) (posNG y)).map fun p => ((p.2 : ℤ) : K) • g (genAtG p.1)).sum :=
  sum_cfG_smul posNG genAtG genAtG_posNG g _ (brNG_pos x y)

theorem sum_bcG_smul [CharZero K] {M : Type*} [AddCommGroup M] [Module K M] (x y : GenG)
    (g : GenG → M) :
    ∑ z, (bcG x y z : K) • g z
      = (2 : K)⁻¹ •
          ((brNG (posNG x) (posNG y)).map fun p => ((p.2 : ℤ) : K) • g (genAtG p.1)).sum := by
  rw [← sum_bZG_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [bcG_cast, smul_smul, div_eq_inv_mul]

theorem gparG_eq (x : GenG) : gparG x = oddNG (posNG x) := by
  have h := chk_gparG
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h x (mem_posListG x)

theorem sgG_eq_cast (x y : GenG) : sgG K x y = ((sZG (posNG x) (posNG y) : ℤ) : K) := by
  unfold sgG sZG
  rw [gparG_eq, gparG_eq]
  split_ifs <;> simp

theorem sgG_mul_self (x y : GenG) : sgG K x y * sgG K x y = 1 := by
  unfold sgG
  split_ifs <;> simp

theorem sgG_comm (x y : GenG) : sgG K y x = sgG K x y := by
  unfold sgG
  rw [Bool.and_comm]

/-- The parities: `[x, y]` has the parity `|x| + |y|`. -/
theorem bZG_parity {x y z : GenG} (h : bZG x y z ≠ 0) : gparG z = xor (gparG x) (gparG y) := by
  rw [gparG_eq, gparG_eq, gparG_eq]
  unfold bZG at h
  by_contra hc
  apply h
  apply cfG_eq_zero
  intro p hp e
  have k := chk_parG
  simp only [List.all_eq_true, beq_iff_eq] at k
  have k' := k _ (mem_range31 x) _ (mem_range31 y) p hp
  rw [e] at k'
  exact hc k'

theorem bcG_parity {x y z : GenG} (h : bcG x y z ≠ 0) : gparG z = xor (gparG x) (gparG y) := by
  refine bZG_parity fun h' => h ?_
  simp [bcG, h']

theorem cfG_antisymm (m n : ℕ) (hm : m < 31) (hn : n < 31) (k : ℕ) :
    cfG (brNG n m) k = -sZG m n * cfG (brNG m n) k := by
  have h := chk_antisymmG
  simp only [List.all_eq_true] at h
  rw [cfG_eq_of_eqCfG (h m (List.mem_range.mpr hm) n (List.mem_range.mpr hn)) k, cfG_scaleG]

theorem bZG_antisymm (x y z : GenG) :
    bZG y x z = -sZG (posNG x) (posNG y) * bZG x y z :=
  cfG_antisymm _ _ (posNG_lt x) (posNG_lt y) _

/-- **Super antisymmetry** of the structure constants. -/
theorem bcG_antisymm [CharZero K] (x y z : GenG) :
    (bcG y x z : K) = -(sgG K x y) * (bcG x y z : K) := by
  rw [bcG_cast, bcG_cast, bZG_antisymm, sgG_eq_cast]
  push_cast
  ring

/-! ### Positive, lowering and Cartan generators -/

/-- The lowering generators: the negative root vectors of `G_2`, `F`, and the `V p true`. -/
def IsLowG : GenG → Prop
  | .G (.L a b _) => (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1)
  | .G (.S b a) => (b = true ∧ a ≠ 2) ∨ (b = false ∧ a = 2)
  | .G (.K _) => False
  | .E => False
  | .F => True
  | .H => False
  | .V _ d => d = true

theorem isPosG_iff (x : GenG) : IsPosG x ↔ posNG x < 14 := by
  rcases x with (⟨a, b, h⟩ | ⟨b, a⟩ | j) | _ | _ | _ | ⟨p, d⟩
  · fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl h | (simp only [IsPosG, posNG, posN2]; decide)
  · cases b <;> fin_cases a <;> simp only [IsPosG] <;> decide
  · fin_cases j <;> simp only [IsPosG] <;> decide
  · simp only [IsPosG]; decide
  · simp only [IsPosG]; decide
  · simp only [IsPosG]; decide
  · simp only [IsPosG]
    rcases p with _ | ⟨_ | _, a⟩
    · cases d <;> decide
    · fin_cases a <;> cases d <;> decide
    · fin_cases a <;> cases d <;> decide

theorem isLowG_iff (x : GenG) : IsLowG x ↔ 17 ≤ posNG x := by
  rcases x with (⟨a, b, h⟩ | ⟨b, a⟩ | j) | _ | _ | _ | ⟨p, d⟩
  · fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl h | (simp only [IsLowG, posNG, posN2]; decide)
  · cases b <;> fin_cases a <;> simp only [IsLowG] <;> decide
  · fin_cases j <;> simp only [IsLowG] <;> decide
  · simp only [IsLowG]; decide
  · simp only [IsLowG]; decide
  · simp only [IsLowG]; decide
  · simp only [IsLowG]
    rcases p with _ | ⟨_ | _, a⟩
    · cases d <;> decide
    · fin_cases a <;> cases d <;> decide
    · fin_cases a <;> cases d <;> decide

theorem posNG_cartG (i : Fin 3) : posNG (cartG i) = 14 + i.val := by
  fin_cases i <;> rfl

theorem bZG_tri {x u w : GenG} (h : bZG x u w ≠ 0) :
    (IsPosG x → posNG w < posNG u) ∧ (IsLowG x → posNG u < posNG w) := by
  unfold bZG at h
  obtain ⟨p, hp, e⟩ : ∃ p ∈ brNG (posNG x) (posNG u), p.1 = posNG w := by
    by_contra hc
    simp only [not_exists, not_and] at hc
    exact h (cfG_eq_zero hc)
  have k := chk_triG
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, not_lt] at k
  obtain ⟨k1, k2⟩ := k _ (mem_range31 x) _ (mem_range31 u) p hp
  rw [e] at k1 k2
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [isPosG_iff] at hx
    exact k1.resolve_left (not_le.mpr hx)
  · rw [isLowG_iff] at hx
    exact k2.resolve_left (not_not.mpr hx)

/-- The positive generators raise the position: `[x, u]` has its components at smaller
positions. -/
theorem bcG_upper {x : GenG} (hx : IsPosG x) {u w : GenG} (h : bcG x u w ≠ 0) :
    posNG w < posNG u :=
  (bZG_tri (fun h' => h (by simp [bcG, h']))).1 hx

/-- The lowering generators lower the position. -/
theorem bcG_lower {x : GenG} (hx : IsLowG x) {u w : GenG} (h : bcG x u w ≠ 0) :
    posNG u < posNG w :=
  (bZG_tri (fun h' => h (by simp [bcG, h']))).2 hx

variable (K) in
/-- The value `μ(cartG i)` of the weight `μ` of a basis element. -/
def wtStG (i : Fin 3) (u : GenG) : K := (wZG i.val (posNG u) : K)

/-- The Cartan elements act diagonally, by the weights. -/
theorem bcG_cart [CharZero K] (i : Fin 3) (u w : GenG) :
    (bcG (cartG i) u w : K) = if w = u then wtStG K i u else 0 := by
  have h := chk_cartG
  simp only [List.all_eq_true, beq_iff_eq] at h
  have e := h i.val (List.mem_range.mpr i.isLt) (posNG u) (mem_range31 u)
  rw [bcG_cast]
  unfold bZG
  rw [posNG_cartG, e]
  split_ifs with h1 h2 h2
  · subst h2
    simp [wtStG, h1]
  · simp
  · subst h2
    simp [cfG, wtStG]
  · rw [cfG_cons, ite_eq_right (fun e' => h2 (posNG_injective e'.symm))]
    simp

end OddSingularVector
