/-
The super Jacobi identity of `G(3)`, in matrix form (`adG_bracket`), over every field of
characteristic zero.

The entry `(w, u)` of `adG_bracket` is the super Jacobi identity on the basis triple `(x, y, u)`,
component `w`:

  `∑ v [x, v]_w [y, u]_v - (-1)^{|x||y|} ∑ v [y, v]_w [x, u]_v - ∑ v [x, y]_v [v, u]_w = 0`.

With the structure constants read off the table (`bcG = bZG / 2`), each of the three sums is a sum
over the support of a sparse vector of the table (`sum_bcG_mul_left`, `sum_bcG_mul_right`), so
the left-hand side is `1/4` of the coefficient of `w` in the sparse vector `jacLG x y u`. The
kernel checks that these vectors vanish for all positions (`jacRowG_m`, one theorem per position
of `x` in `G3/Jacobi{A..D}.lean`).
-/
import OddSingularVector.G3.JacobiA
import OddSingularVector.G3.JacobiB
import OddSingularVector.G3.JacobiC
import OddSingularVector.G3.JacobiD

namespace OddSingularVector

open Finset

universe u

/-- All positions are covered by the kernel checks. -/
theorem jacRowChkG_all : ∀ m : ℕ, m < 31 → jacRowChkG m = true
  | 0, _ => jacRowG_0
  | 1, _ => jacRowG_1
  | 2, _ => jacRowG_2
  | 3, _ => jacRowG_3
  | 4, _ => jacRowG_4
  | 5, _ => jacRowG_5
  | 6, _ => jacRowG_6
  | 7, _ => jacRowG_7
  | 8, _ => jacRowG_8
  | 9, _ => jacRowG_9
  | 10, _ => jacRowG_10
  | 11, _ => jacRowG_11
  | 12, _ => jacRowG_12
  | 13, _ => jacRowG_13
  | 14, _ => jacRowG_14
  | 15, _ => jacRowG_15
  | 16, _ => jacRowG_16
  | 17, _ => jacRowG_17
  | 18, _ => jacRowG_18
  | 19, _ => jacRowG_19
  | 20, _ => jacRowG_20
  | 21, _ => jacRowG_21
  | 22, _ => jacRowG_22
  | 23, _ => jacRowG_23
  | 24, _ => jacRowG_24
  | 25, _ => jacRowG_25
  | 26, _ => jacRowG_26
  | 27, _ => jacRowG_27
  | 28, _ => jacRowG_28
  | 29, _ => jacRowG_29
  | 30, _ => jacRowG_30
  | _ + 31, h => absurd h (by omega)

theorem jacLG_zero (x y u : GenG) (n : ℕ) : cfG (jacLG (posNG x) (posNG y) (posNG u)) n = 0 := by
  have h := jacRowChkG_all _ (posNG_lt x)
  unfold jacRowChkG at h
  simp only [List.all_eq_true] at h
  simpa using cfG_eq_of_eqCfG (h _ (mem_range31 y) _ (mem_range31 u)) n

section Field

variable {K : Type u} [Field K] [CharZero K]

/-- `∑ v [x, v]_w [y, u]_v`, from the table. -/
theorem sum_bcG_mul_left (x y u w : GenG) :
    ∑ v, (bcG x v w : K) * (bcG y u v : K)
      = (cfG (actG (fun v => brNG (posNG x) v) (brNG (posNG y) (posNG u))) (posNG w) : K) / 4 := by
  have h := sum_cfG_mul (R := K) posNG genAtG genAtG_posNG
    (fun n => (cfG (brNG (posNG x) n) (posNG w) : K)) (brNG (posNG y) (posNG u)) (brNG_pos y u)
  simp only [bcG_cast, bZG]
  rw [cfG_actG, Int.cast_list_sum, List.map_map]
  simp only [Function.comp_def, Int.cast_mul]
  rw [← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- `∑ v [x, y]_v [v, u]_w`, from the table. -/
theorem sum_bcG_mul_right (x y u w : GenG) :
    ∑ v, (bcG x y v : K) * (bcG v u w : K)
      = (cfG (actG (fun v => brNG v (posNG u)) (brNG (posNG x) (posNG y))) (posNG w) : K) / 4 := by
  have h := sum_cfG_mul (R := K) posNG genAtG genAtG_posNG
    (fun n => (cfG (brNG n (posNG u)) (posNG w) : K)) (brNG (posNG x) (posNG y)) (brNG_pos x y)
  simp only [bcG_cast, bZG]
  rw [cfG_actG, Int.cast_list_sum, List.map_map]
  simp only [Function.comp_def, Int.cast_mul]
  rw [← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- The super Jacobi identity on `(x, y, u)`, component `w`. -/
theorem jacG_zero (x y u w : GenG) :
    ∑ v, (bcG x v w : K) * (bcG y u v : K)
      - sgG K x y * ∑ v, (bcG y v w : K) * (bcG x u v : K)
      - ∑ v, (bcG x y v : K) * (bcG v u w : K) = 0 := by
  rw [sum_bcG_mul_left, sum_bcG_mul_left, sum_bcG_mul_right, sgG_eq_cast]
  have h := jacLG_zero x y u (posNG w)
  unfold jacLG at h
  rw [cfG_append, cfG_append, cfG_scaleG, cfG_scaleG] at h
  have h' := congrArg (fun t : ℤ => (t : K)) h
  push_cast at h'
  linear_combination h' / 4

/-- **The super Jacobi identity**, in matrix form: `[ad x, ad y] = ad [x, y]` for the super
bracket of matrices. -/
theorem adG_bracket (x y : GenG) :
    adG K x * adG K y - sgG K x y • (adG K y * adG K x) = ∑ z, (bcG x y z : K) • adG K z := by
  ext w u
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.sum_apply, adG_apply,
    smul_eq_mul]
  linear_combination jacG_zero (K := K) x y u w

omit [CharZero K] in
/-- The matrix of `x` has the parity of `x`. -/
theorem adG_parity {x w u : GenG} (h : adG K x w u ≠ 0) : gparG w = xor (gparG x) (gparG u) :=
  bcG_parity fun h' => h (by rw [adG_apply, h', Rat.cast_zero])

end Field

end OddSingularVector
