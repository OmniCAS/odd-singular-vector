/-
The super Jacobi identity of `F(4)`, in matrix form (`adF_bracket`), over every field of
characteristic zero.

The entry `(w, u)` of `adF_bracket` is the super Jacobi identity on the basis triple `(x, y, u)`,
component `w`:

  `∑ v [x, v]_w [y, u]_v - (-1)^{|x||y|} ∑ v [y, v]_w [x, u]_v - ∑ v [x, y]_v [v, u]_w = 0`.

With the structure constants read off the table (`bcF = bZF / 2`), each of the three sums is a sum
over the support of a sparse vector of the table (`sum_bcF_mul_left`, `sum_bcF_mul_right`), so
the left-hand side is `1/4` of the coefficient of `w` in the sparse vector `jacLF x y u`. The
kernel checks that these vectors vanish for all positions (`jacRowF_m`, one theorem per position
of `x` in `F4/Jacobi{A..E}.lean`).

This follows `G3/Jacobi.lean`.
-/
import OddSingularVector.F4.JacobiA
import OddSingularVector.F4.JacobiB
import OddSingularVector.F4.JacobiC
import OddSingularVector.F4.JacobiD
import OddSingularVector.F4.JacobiE

namespace OddSingularVector

open Finset

universe u

/-- All positions are covered by the kernel checks. -/
theorem jacRowChkF_all : ∀ m : ℕ, m < 40 → jacRowChkF m = true
  | 0, _ => jacRowF_0
  | 1, _ => jacRowF_1
  | 2, _ => jacRowF_2
  | 3, _ => jacRowF_3
  | 4, _ => jacRowF_4
  | 5, _ => jacRowF_5
  | 6, _ => jacRowF_6
  | 7, _ => jacRowF_7
  | 8, _ => jacRowF_8
  | 9, _ => jacRowF_9
  | 10, _ => jacRowF_10
  | 11, _ => jacRowF_11
  | 12, _ => jacRowF_12
  | 13, _ => jacRowF_13
  | 14, _ => jacRowF_14
  | 15, _ => jacRowF_15
  | 16, _ => jacRowF_16
  | 17, _ => jacRowF_17
  | 18, _ => jacRowF_18
  | 19, _ => jacRowF_19
  | 20, _ => jacRowF_20
  | 21, _ => jacRowF_21
  | 22, _ => jacRowF_22
  | 23, _ => jacRowF_23
  | 24, _ => jacRowF_24
  | 25, _ => jacRowF_25
  | 26, _ => jacRowF_26
  | 27, _ => jacRowF_27
  | 28, _ => jacRowF_28
  | 29, _ => jacRowF_29
  | 30, _ => jacRowF_30
  | 31, _ => jacRowF_31
  | 32, _ => jacRowF_32
  | 33, _ => jacRowF_33
  | 34, _ => jacRowF_34
  | 35, _ => jacRowF_35
  | 36, _ => jacRowF_36
  | 37, _ => jacRowF_37
  | 38, _ => jacRowF_38
  | 39, _ => jacRowF_39
  | _ + 40, h => absurd h (by omega)

theorem jacLF_zero (x y u : GenF) (n : ℕ) : cfF (jacLF (posNF x) (posNF y) (posNF u)) n = 0 := by
  have h := jacRowChkF_all _ (posNF_lt x)
  unfold jacRowChkF at h
  simp only [List.all_eq_true] at h
  simpa using cfF_eq_of_eqCfF (h _ (mem_range40F y) _ (mem_range40F u)) n

section Field

variable {K : Type u} [Field K] [CharZero K]

/-- `∑ v [x, v]_w [y, u]_v`, from the table. -/
theorem sum_bcF_mul_left (x y u w : GenF) :
    ∑ v, (bcF x v w : K) * (bcF y u v : K)
      = (cfF (actF (fun v => brNF (posNF x) v) (brNF (posNF y) (posNF u))) (posNF w) : K) / 4 := by
  have h := sum_cfF_mul (R := K) posNF genAtF genAtF_posNF
    (fun n => (cfF (brNF (posNF x) n) (posNF w) : K)) (brNF (posNF y) (posNF u)) (brNF_pos y u)
  simp only [bcF_cast, bZF]
  rw [cfF_actF, Int.cast_list_sum, List.map_map]
  simp only [Function.comp_def, Int.cast_mul]
  rw [← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- `∑ v [x, y]_v [v, u]_w`, from the table. -/
theorem sum_bcF_mul_right (x y u w : GenF) :
    ∑ v, (bcF x y v : K) * (bcF v u w : K)
      = (cfF (actF (fun v => brNF v (posNF u)) (brNF (posNF x) (posNF y))) (posNF w) : K) / 4 := by
  have h := sum_cfF_mul (R := K) posNF genAtF genAtF_posNF
    (fun n => (cfF (brNF n (posNF u)) (posNF w) : K)) (brNF (posNF x) (posNF y)) (brNF_pos x y)
  simp only [bcF_cast, bZF]
  rw [cfF_actF, Int.cast_list_sum, List.map_map]
  simp only [Function.comp_def, Int.cast_mul]
  rw [← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- The super Jacobi identity on `(x, y, u)`, component `w`. -/
theorem jacF_zero (x y u w : GenF) :
    ∑ v, (bcF x v w : K) * (bcF y u v : K)
      - sgF K x y * ∑ v, (bcF y v w : K) * (bcF x u v : K)
      - ∑ v, (bcF x y v : K) * (bcF v u w : K) = 0 := by
  rw [sum_bcF_mul_left, sum_bcF_mul_left, sum_bcF_mul_right, sgF_eq_cast]
  have h := jacLF_zero x y u (posNF w)
  unfold jacLF at h
  rw [cfF_append, cfF_append, cfF_scaleF, cfF_scaleF] at h
  have h' := congrArg (fun t : ℤ => (t : K)) h
  push_cast at h'
  linear_combination h' / 4

/-- **The super Jacobi identity**, in matrix form: `[ad x, ad y] = ad [x, y]` for the super
bracket of matrices. -/
theorem adF_bracket (x y : GenF) :
    adF K x * adF K y - sgF K x y • (adF K y * adF K x) = ∑ z, (bcF x y z : K) • adF K z := by
  ext w u
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.sum_apply, adF_apply,
    smul_eq_mul]
  linear_combination jacF_zero (K := K) x y u w

omit [CharZero K] in
/-- The matrix of `x` has the parity of `x`. -/
theorem adF_parity {x w u : GenF} (h : adF K x w u ≠ 0) : gparF w = xor (gparF x) (gparF u) :=
  bcF_parity fun h' => h (by rw [adF_apply, h', Rat.cast_zero])

end Field

end OddSingularVector
