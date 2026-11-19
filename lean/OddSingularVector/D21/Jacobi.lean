/-
The super Jacobi identity of `D(2,1;α)`, in matrix form (`adD_bracket`), for every `α`.

The entry `(w, u)` of `adD_bracket` is `jacKD α x y u w = 0`, the super Jacobi identity on the
basis triple `(x, y, u)`, component `w`. With `bcD = bPD + bQD α` (`bcD_eq`) it is a polynomial
of degree `≤ 2` in `α` whose coefficients are integer sums (`jacKD_eq`, `jfD`). These are checked
by the kernel:

* the tables have the right parities (`parD_bPD`, `parD_bQD`), so the coefficients vanish when
  `w` has the wrong parity (`jfD_wrong`), and otherwise the sums can be restricted to the basis
  elements of the parity that occurs (`jfD_eq_jgD`);
* the restricted sums vanish for all `u`, `w` and all pairs `(x, y)` with
  `posND x ≤ posND y` (`chkSlD`, one kernel check per pair in `D21/Jacobi{A..F}.lean`);
* the tables are super antisymmetric (`bcD_antisymm`), so that `jacKD α y x u w` is
  `-(-1)^{|x||y|} jacKD α x y u w` (`jacKD_swap`), which gives the other pairs.

The constants enter only through `cD K α = (-(1+α), 1, α)`; the odd-odd-odd case uses
`c_0 + c_1 + c_2 = 0`, which the computation sees as the coefficients of `1` and `α` vanishing.
-/
import OddSingularVector.D21.JacobiA
import OddSingularVector.D21.JacobiB
import OddSingularVector.D21.JacobiC
import OddSingularVector.D21.JacobiD
import OddSingularVector.D21.JacobiE
import OddSingularVector.D21.JacobiF

namespace OddSingularVector

open Finset

universe u

/-! ### Parity and super antisymmetry of the integer tables -/

/-- A table has the parities of a Lie superalgebra: `[x, y]` has the parity `|x| + |y|`. -/
def ParD (A : GenD → GenD → GenD → ℤ) : Prop :=
  ∀ x y z, A x y z ≠ 0 → gparD z = xor (gparD x) (gparD y)

theorem chk_parD : (allD.all fun x => allD.all fun y => allD.all fun z =>
    (bPD x y z == 0 || gparD z == xor (gparD x) (gparD y)) &&
      (bQD x y z == 0 || gparD z == xor (gparD x) (gparD y))) = true := by
  decide +kernel

theorem chk_antisymmD : (allD.all fun x => allD.all fun y => allD.all fun z =>
    bPD y x z == -(sgZD x y) * bPD x y z && bQD y x z == -(sgZD x y) * bQD x y z) = true := by
  decide +kernel

theorem parD_both (x y z : GenD) :
    (bPD x y z = 0 ∨ gparD z = xor (gparD x) (gparD y)) ∧
      (bQD x y z = 0 ∨ gparD z = xor (gparD x) (gparD y)) := by
  have h := chk_parD
  simp only [List.all_eq_true] at h
  have h' := h x (mem_allD x) y (mem_allD y) z (mem_allD z)
  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using h'

theorem parD_bPD : ParD bPD := fun x y z h => ((parD_both x y z).1.resolve_left h)

theorem parD_bQD : ParD bQD := fun x y z h => ((parD_both x y z).2.resolve_left h)

theorem antisymmD (x y z : GenD) :
    bPD y x z = -(sgZD x y) * bPD x y z ∧ bQD y x z = -(sgZD x y) * bQD x y z := by
  have h := chk_antisymmD
  simp only [List.all_eq_true] at h
  have h' := h x (mem_allD x) y (mem_allD y) z (mem_allD z)
  simpa only [Bool.and_eq_true, beq_iff_eq] using h'

/-! ### The integer form of the super Jacobi identity -/

/-- The three terms of the super Jacobi identity on `(x, y, u)`, component `w`, for the tables
`A` (outer bracket) and `B` (inner bracket). -/
def jfD (A B : GenD → GenD → GenD → ℤ) (x y u w : GenD) : ℤ :=
  ∑ v, A x v w * B y u v - sgZD x y * ∑ v, A y v w * B x u v - ∑ v, A x y v * B v u w

/-- A sum over the basis whose terms vanish off the parity `p`. -/
theorem sum_eq_sumLD {f : GenD → ℤ} {p : Bool} (hf : ∀ v, gparD v ≠ p → f v = 0) :
    ∑ v, f v = sumLD (LpD p) f := by
  rw [sum_genD_list]
  have hz : ∀ l : List GenD, (∀ v ∈ l, gparD v ≠ p) → (l.map f).sum = 0 := by
    intro l hl
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact hf v (hl v hv)
  unfold allD sumLD
  rw [List.map_append, List.sum_append]
  cases p
  · rw [hz odD (fun v hv => by rw [gparD_of_mem_LpD (p := true) hv]; decide), add_zero]
    rfl
  · rw [hz evD (fun v hv => by rw [gparD_of_mem_LpD (p := false) hv]; decide), zero_add]
    rfl

theorem jfD_eq_jgD {A B : GenD → GenD → GenD → ℤ} (hA : ParD A) (hB : ParD B)
    (x y u w : GenD) :
    jfD A B x y u w = jgD A B x y u w := by
  unfold jfD jgD
  rw [sum_eq_sumLD (p := xor (gparD y) (gparD u)), sum_eq_sumLD (p := xor (gparD x) (gparD u)),
    sum_eq_sumLD (p := xor (gparD x) (gparD y))]
  all_goals
    intro v hv
    by_contra h
    first
    | exact hv (hB _ _ _ (right_ne_zero_of_mul h))
    | exact hv (hA _ _ _ (left_ne_zero_of_mul h))

theorem jfD_wrong {A B : GenD → GenD → GenD → ℤ} (hA : ParD A) (hB : ParD B)
    {x y u w : GenD} (hw : gparD w ≠ xor (gparD x) (xor (gparD y) (gparD u))) :
    jfD A B x y u w = 0 := by
  have key : ∀ a b c d : Bool, d ≠ xor a (xor b c) →
      (∀ e, d = xor a e → e = xor b c → False) ∧
        (∀ e, d = xor b e → e = xor a c → False) ∧
        (∀ e, e = xor a b → d = xor e c → False) := by decide
  obtain ⟨k1, k2, k3⟩ := key _ _ _ _ hw
  have e1 : ∀ v, A x v w * B y u v = 0 := fun v => by
    by_contra h
    exact k1 _ (hA _ _ _ (left_ne_zero_of_mul h)) (hB _ _ _ (right_ne_zero_of_mul h))
  have e2 : ∀ v, A y v w * B x u v = 0 := fun v => by
    by_contra h
    exact k2 _ (hA _ _ _ (left_ne_zero_of_mul h)) (hB _ _ _ (right_ne_zero_of_mul h))
  have e3 : ∀ v, A x y v * B v u w = 0 := fun v => by
    by_contra h
    exact k3 _ (hA _ _ _ (left_ne_zero_of_mul h)) (hB _ _ _ (right_ne_zero_of_mul h))
  simp only [jfD, e1, e2, e3, Finset.sum_const_zero, mul_zero, sub_zero]

/-- All pairs are covered by the kernel checks, in one order or the other. -/
theorem chkSlD_pos (m n : ℕ) (h : m ≤ n) (hn : n < 17) : chkSlD (genAtD m) (genAtD n) = true :=
  match m with
  | 0 => jacRowD_0 n h hn
  | 1 => jacRowD_1 n h hn
  | 2 => jacRowD_2 n h hn
  | 3 => jacRowD_3 n h hn
  | 4 => jacRowD_4 n h hn
  | 5 => jacRowD_5 n h hn
  | 6 => jacRowD_6 n h hn
  | 7 => jacRowD_7 n h hn
  | 8 => jacRowD_8 n h hn
  | 9 => jacRowD_9 n h hn
  | 10 => jacRowD_10 n h hn
  | 11 => jacRowD_11 n h hn
  | 12 => jacRowD_12 n h hn
  | 13 => jacRowD_13 n h hn
  | 14 => jacRowD_14 n h hn
  | 15 => jacRowD_15 n h hn
  | 16 => jacRowD_16 n h hn
  | _ + 17 => absurd (lt_of_le_of_lt h hn) (by omega)

theorem chkSlD_all (x y : GenD) : chkSlD x y = true ∨ chkSlD y x = true := by
  rcases le_total (posND x) (posND y) with h | h
  · left
    have e := chkSlD_pos (posND x) (posND y) h (posND_lt y)
    rwa [genAtD_posND, genAtD_posND] at e
  · right
    have e := chkSlD_pos (posND y) (posND x) h (posND_lt x)
    rwa [genAtD_posND, genAtD_posND] at e

theorem chkD_of_chkSlD {x y : GenD} (h : chkSlD x y = true) (u w : GenD)
    (hw : gparD w = xor (gparD x) (xor (gparD y) (gparD u))) : chkD x y u w = true := by
  unfold chkSlD at h
  rw [List.all_eq_true] at h
  have h2 := h u (mem_allD u)
  rw [List.all_eq_true] at h2
  exact h2 w (hw ▸ mem_LpD w)

theorem jfD_zero_of {x y : GenD} (h : chkSlD x y = true) (u w : GenD) :
    jfD bPD bPD x y u w = 0 ∧ jfD bPD bQD x y u w + jfD bQD bPD x y u w = 0 ∧
      jfD bQD bQD x y u w = 0 := by
  by_cases hw : gparD w = xor (gparD x) (xor (gparD y) (gparD u))
  · have hc := chkD_of_chkSlD h u w hw
    simp only [chkD, Bool.and_eq_true, beq_iff_eq] at hc
    rw [jfD_eq_jgD parD_bPD parD_bPD, jfD_eq_jgD parD_bPD parD_bQD,
      jfD_eq_jgD parD_bQD parD_bPD, jfD_eq_jgD parD_bQD parD_bQD]
    exact ⟨hc.1.1, hc.1.2, hc.2⟩
  · rw [jfD_wrong parD_bPD parD_bPD hw, jfD_wrong parD_bPD parD_bQD hw,
      jfD_wrong parD_bQD parD_bPD hw, jfD_wrong parD_bQD parD_bQD hw]
    exact ⟨rfl, rfl, rfl⟩

/-! ### Back to the field -/

section Field

variable {K : Type u} [Field K]

/-- The super Jacobi identity on `(x, y, u)`, component `w`: the entry `(w, u)` of
`[ad x, ad y] - ad [x, y]`. -/
def jacKD (α : K) (x y u w : GenD) : K :=
  ∑ v, bcD α x v w * bcD α y u v - sgD K x y * ∑ v, bcD α y v w * bcD α x u v
    - ∑ v, bcD α x y v * bcD α v u w

theorem sgD_eq_cast (x y : GenD) : sgD K x y = ((sgZD x y : ℤ) : K) := by
  unfold sgD sgZD
  split_ifs <;> simp

theorem sgD_mul_self (x y : GenD) : sgD K x y * sgD K x y = 1 := by
  unfold sgD
  split_ifs <;> simp

theorem sgD_comm (x y : GenD) : sgD K y x = sgD K x y := by
  unfold sgD
  rw [Bool.and_comm]

theorem sum_lin2D (α : K) (a b c d : GenD → ℤ) :
    ∑ v, ((a v : K) + (b v : K) * α) * ((c v : K) + (d v : K) * α) =
      ((∑ v, a v * c v : ℤ) : K)
        + (((∑ v, a v * d v : ℤ) : K) + ((∑ v, b v * c v : ℤ) : K)) * α
        + ((∑ v, b v * d v : ℤ) : K) * α ^ 2 := by
  simp only [Int.cast_sum, Int.cast_mul, add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem jacKD_eq (α : K) (x y u w : GenD) :
    jacKD α x y u w = (jfD bPD bPD x y u w : K)
      + ((jfD bPD bQD x y u w + jfD bQD bPD x y u w : ℤ) : K) * α
      + (jfD bQD bQD x y u w : K) * α ^ 2 := by
  simp only [jacKD, bcD_eq, sum_lin2D, sgD_eq_cast, jfD, Int.cast_sub, Int.cast_mul,
    Int.cast_add]
  ring

theorem jacKD_zero_of {α : K} {x y : GenD} (h : chkSlD x y = true) (u w : GenD) :
    jacKD α x y u w = 0 := by
  obtain ⟨h1, h2, h3⟩ := jfD_zero_of h u w
  rw [jacKD_eq, h1, h2, h3]
  simp

/-- **Super antisymmetry** of the structure constants. -/
theorem bcD_antisymm (α : K) (x y z : GenD) : bcD α y x z = -(sgD K x y) * bcD α x y z := by
  obtain ⟨h1, h2⟩ := antisymmD x y z
  rw [bcD_eq, bcD_eq, h1, h2, sgD_eq_cast]
  push_cast
  ring

theorem jacKD_swap (α : K) (x y u w : GenD) :
    jacKD α y x u w = -(sgD K x y) * jacKD α x y u w := by
  have h3 : ∑ v, bcD α y x v * bcD α v u w
      = -(sgD K x y) * ∑ v, bcD α x y v * bcD α v u w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [bcD_antisymm]
    ring
  unfold jacKD
  rw [h3, sgD_comm]
  linear_combination (-(∑ v, bcD α y v w * bcD α x u v)) * sgD_mul_self (K := K) x y

theorem jacKD_zero (α : K) (x y u w : GenD) : jacKD α x y u w = 0 := by
  rcases chkSlD_all x y with h | h
  · exact jacKD_zero_of h u w
  · rw [jacKD_swap α y x u w, jacKD_zero_of h u w, mul_zero]

/-- **The super Jacobi identity**, in matrix form: `[ad x, ad y] = ad [x, y]` for the super
bracket of matrices. -/
theorem adD_bracket (α : K) (x y : GenD) :
    adD α x * adD α y - sgD K x y • (adD α y * adD α x)
      = ∑ z, bcD α x y z • adD α z := by
  ext w u
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.sum_apply, adD_apply,
    smul_eq_mul]
  have h := jacKD_zero α x y u w
  unfold jacKD at h
  linear_combination h

/-- The matrix of `x` has the parity of `x`. -/
theorem adD_parity (α : K) {x w u : GenD} (h : adD α x w u ≠ 0) :
    gparD w = xor (gparD x) (gparD u) := by
  rw [adD_apply, bcD_eq] at h
  by_cases hP : bPD x u w = 0
  · by_cases hQ : bQD x u w = 0
    · simp [hP, hQ] at h
    · exact parD_bQD x u w hQ
  · exact parD_bPD x u w hP

end Field

end OddSingularVector
