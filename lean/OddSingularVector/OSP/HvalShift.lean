/-
The Casimir scalar and the shift of the weight by `β = δ_s + ε_t`.

`Hval (Sall odd) (hatv lam)` is the scalar by which `Cas (Sall odd)` acts on `U(osp) · vac` for the
highest weight `λ` (`Cas_repO`). This file computes its change when `λ` is replaced by `λ - β`.

* `hv_Hval_eq`: `Hval S v` is the sum of the quadratic form `∑ σ_i v_i²` and of the linear form
  `∑ v_k ℓ_k`, where `ℓ_k` (`hv_ell`) is the sum of `σ_j - [j = \bar k]` over the indices `j` of `S`
  after `k`, minus the same sum over the indices before `k`.
* `hv_ell_false_lt`, `hv_ell_false_ge`, `hv_ell_true`: the values of `ℓ` for the set of all the
  indices: `ℓ_{(0,a)} = 2a - 2N + 2M + o` for a `δ`, `2M + 2N - 2 - 2a + o` for an `ε`
  (`o = 1` or `0` as `odd` or not), and `ℓ_{(1,a)} = -ℓ_{(0,a)}`.
* `hv_Hval_hatv`: `Hval (Sall odd) (hatv mu) = ∑_a 2 μ_a (σ_a μ_a + ℓ_{(0,a)})`.
* `Hval_shiftPlus`: the scalars of `λ` and of `λ - β` differ by `-4` times the left-hand side of the
  atypicality condition `AtypicalPlus`.
-/
import OddSingularVector.OSP.CasScalar

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Sums over all the indices -/

theorem hv_sum_univ (f : IdxO N M → K) :
    ∑ i : IdxO N M, f i
      = ∑ a : Idx N M, f (some (false, a)) + ∑ a : Idx N M, f (some (true, a)) + f none := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- A sum over `Sall odd`: the indices `(0,a)`, the indices `(1,a)`, and `none` if `odd`. -/
theorem hv_sum_Sall (odd : Bool) (f : IdxO N M → K) :
    ∑ i ∈ Sall odd, f i
      = ∑ a : Idx N M, f (some (false, a)) + ∑ a : Idx N M, f (some (true, a))
        + (if odd then f none else 0) := by
  unfold Sall
  cases odd
  · rw [ite_neg' Bool.false_ne_true, ite_neg' Bool.false_ne_true,
      Finset.sum_erase_eq_sub (Finset.mem_univ _), hv_sum_univ]
    ring
  · rw [ite_pos' rfl, ite_pos' rfl, hv_sum_univ]

/-! ### The linear part of `Hval` -/

variable (K) in
/-- The coefficient of `v k` in the part of `Hval S v` which is linear in `v`. -/
def hv_ell (S : Finset (IdxO N M)) (k : IdxO N M) : K :=
  ∑ j ∈ S, (if (posV k : Idx (DV N M) 0) < posV j then
      sgp K j - (if j = barO k then 1 else 0) else 0)
    - ∑ i ∈ S, (if (posV i : Idx (DV N M) 0) < posV k then
        sgp K i - (if k = barO i then 1 else 0) else 0)

theorem hv_sgp_mul_ccO (i j : IdxO N M) :
    sgp K j * ccO K i j = sgp K j - (if j = barO i then 1 else 0) := by
  unfold ccO
  by_cases h : j = barO i
  · rw [ite_pos' h, ite_pos' h, h, thO_bar_right, sgp_barO]
    linear_combination (-1 : K) * sgp_mul_self (K := K) i
  · rw [ite_neg' h, ite_neg' h, sub_zero, sub_zero, mul_one]

theorem hv_sgp_mul_ccO' (i j : IdxO N M) :
    sgp K i * ccO K i j = sgp K i - (if j = barO i then 1 else 0) := by
  unfold ccO
  by_cases h : j = barO i
  · rw [ite_pos' h, ite_pos' h, h, thO_bar_right]
    linear_combination (-1 : K) * sgp_mul_self (K := K) i
  · rw [ite_neg' h, ite_neg' h, sub_zero, sub_zero, mul_one]

/-- `Hval S v` is the sum of a diagonal quadratic form and of a linear form in `v`. -/
theorem hv_Hval_eq (S : Finset (IdxO N M)) (v : IdxO N M → K) :
    Hval S v = ∑ i ∈ S, sgp K i * v i * v i + ∑ k ∈ S, v k * hv_ell K S k := by
  have h : ∀ i j : IdxO N M,
      (if (posV i : Idx (DV N M) 0) < posV j then
          sgp K j * ccO K i j * (v i - ssO K i j * v j) else 0)
        = v i * (if (posV i : Idx (DV N M) 0) < posV j then
            sgp K j - (if j = barO i then 1 else 0) else 0)
          - v j * (if (posV i : Idx (DV N M) 0) < posV j then
            sgp K i - (if j = barO i then 1 else 0) else 0) := by
    intro i j
    by_cases hlt : (posV i : Idx (DV N M) 0) < posV j
    · rw [ite_pos' hlt, ite_pos' hlt, ite_pos' hlt, ← hv_sgp_mul_ccO, ← hv_sgp_mul_ccO',
        ← sgp_mul_ssO (K := K) i j]
      ring
    · rw [ite_neg' hlt, ite_neg' hlt, ite_neg' hlt, mul_zero, mul_zero, sub_zero]
  unfold Hval hv_ell
  congr 1
  simp only [h]
  simp only [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

/-! ### The order of the positions -/

theorem hv_lt_ff (a b : Idx N M) :
    (posV (some (false, a)) : Idx (DV N M) 0) < posV (some (false, b)) ↔ (a : ℕ) < (b : ℕ) := by
  rw [Fin.lt_def, posV_false, posV_false]

theorem hv_lt_ft (a b : Idx N M) :
    (posV (some (false, a)) : Idx (DV N M) 0) < posV (some (true, b)) := by
  rw [Fin.lt_def, posV_false, posV_true]
  have := a.isLt
  have := b.isLt
  omega

theorem hv_lt_fn (a : Idx N M) :
    (posV (some (false, a)) : Idx (DV N M) 0) < posV (none : IdxO N M) := by
  rw [Fin.lt_def, posV_false, posV_none]
  exact a.isLt

theorem hv_not_lt_tf (a b : Idx N M) :
    ¬ (posV (some (true, a)) : Idx (DV N M) 0) < posV (some (false, b)) := by
  rw [Fin.lt_def, posV_true, posV_false]
  have := a.isLt
  have := b.isLt
  omega

theorem hv_lt_tt (a b : Idx N M) :
    (posV (some (true, a)) : Idx (DV N M) 0) < posV (some (true, b)) ↔ (b : ℕ) < (a : ℕ) := by
  rw [Fin.lt_def, posV_true, posV_true]
  have := a.isLt
  have := b.isLt
  omega

theorem hv_not_lt_tn (a : Idx N M) :
    ¬ (posV (some (true, a)) : Idx (DV N M) 0) < posV (none : IdxO N M) := by
  rw [Fin.lt_def, posV_true, posV_none]
  have := a.isLt
  omega

theorem hv_not_lt_nf (a : Idx N M) :
    ¬ (posV (none : IdxO N M) : Idx (DV N M) 0) < posV (some (false, a)) := by
  rw [Fin.lt_def, posV_none, posV_false]
  have := a.isLt
  omega

theorem hv_lt_nt (a : Idx N M) :
    (posV (none : IdxO N M) : Idx (DV N M) 0) < posV (some (true, a)) := by
  rw [Fin.lt_def, posV_none, posV_true]
  have := a.isLt
  omega

/-! ### The signs, the opposite indices and the values of `hatv` -/

theorem hv_sgp_some (c : Bool) (a : Idx N M) :
    sgp K (some (c, a) : IdxO N M) = if (a : ℕ) < N then -1 else 1 := by
  unfold sgp pO
  simp

theorem hv_sgp_none : sgp K (none : IdxO N M) = 1 := by
  unfold sgp pO
  simp

theorem hv_barO_false (a : Idx N M) : barO (some (false, a) : IdxO N M) = some (true, a) := rfl

theorem hv_barO_true (a : Idx N M) : barO (some (true, a) : IdxO N M) = some (false, a) := rfl

theorem hv_barO_none : barO (none : IdxO N M) = none := rfl

theorem hv_hatv_false (mu : Idx N M → K) (a : Idx N M) : hatv mu (some (false, a)) = mu a := rfl

theorem hv_hatv_true (mu : Idx N M → K) (a : Idx N M) : hatv mu (some (true, a)) = -mu a := rfl

theorem hv_hatv_none (mu : Idx N M → K) : hatv mu none = 0 := rfl

/-! ### Sums of signs -/

/-- The sum of the signs of the first `a` positions: `-1` for the `δ`'s, `1` for the `ε`'s. -/
theorem hv_sum_range_sg (a : ℕ) :
    ∑ b ∈ range a, (if b < N then (-1 : K) else 1) = (a : K) - 2 * ((min a N : ℕ) : K) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : a < N
    · rw [ite_pos' h, min_eq_left (le_of_lt h), min_eq_left (Nat.succ_le_of_lt h)]
      push_cast
      ring
    · rw [ite_neg' h, min_eq_right (not_lt.mp h), min_eq_right (by omega)]
      push_cast
      ring

theorem hv_sum_range_lt (f : ℕ → K) {a n : ℕ} (h : a ≤ n) :
    ∑ b ∈ range n, (if b < a then f b else 0) = ∑ b ∈ range a, f b := by
  rw [← Finset.sum_filter]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem hv_sum_sg :
    ∑ b : Idx N M, (if (b : ℕ) < N then (-1 : K) else 1) = (M : K) - (N : K) := by
  rw [Fin.sum_univ_eq_sum_range (fun b => if b < N then (-1 : K) else 1) (N + M), hv_sum_range_sg,
    min_eq_right (Nat.le_add_right N M)]
  push_cast
  ring

theorem hv_sum_sg_lt (a : Idx N M) :
    ∑ b : Idx N M, (if (b : ℕ) < (a : ℕ) then (if (b : ℕ) < N then (-1 : K) else 1) else 0)
      = ((a : ℕ) : K) - 2 * ((min (a : ℕ) N : ℕ) : K) := by
  rw [Fin.sum_univ_eq_sum_range
      (fun b => if b < (a : ℕ) then (if b < N then (-1 : K) else 1) else 0) (N + M),
    hv_sum_range_lt _ (le_of_lt a.isLt), hv_sum_range_sg]

/-- The sum over the positions after `a` is the total minus the sum up to `a`. -/
theorem hv_sum_gt (f : Idx N M → K) (a : Idx N M) :
    ∑ b : Idx N M, (if (a : ℕ) < (b : ℕ) then f b else 0)
      = ∑ b : Idx N M, f b - ∑ b : Idx N M, (if (b : ℕ) < (a : ℕ) then f b else 0) - f a := by
  calc ∑ b : Idx N M, (if (a : ℕ) < (b : ℕ) then f b else 0)
      = ∑ b : Idx N M, (f b - (if (b : ℕ) < (a : ℕ) then f b else 0)
          - (if b = a then f b else 0)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rcases lt_trichotomy (b : ℕ) (a : ℕ) with h | h | h
        · rw [ite_neg' (by omega), ite_pos' h,
            ite_neg' (fun e : b = a => by rw [e] at h; exact lt_irrefl _ h), sub_self, sub_zero]
        · rw [ite_neg' (by omega), ite_neg' (by omega), ite_pos' (Fin.ext h), sub_zero, sub_self]
        · rw [ite_pos' h, ite_neg' (by omega),
            ite_neg' (fun e : b = a => by rw [e] at h; exact lt_irrefl _ h), sub_zero, sub_zero]
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          ite_pos' (Finset.mem_univ a)]

/-! ### The coefficients of the linear part for the set of all the indices -/

/-- The coefficient of an index `(0,a)`. After it come the `(0,b)` with `a < b`, `none` if `odd`,
and all the `(1,b)`, among them the opposite index `(1,a)`; before it come the `(0,b)` with
`b < a`. -/
theorem hv_ell_false (odd : Bool) (a : Idx N M) :
    hv_ell K (Sall odd) (some (false, a))
      = 2 * ((M : K) - (N : K)) - 2 * (((a : ℕ) : K) - 2 * ((min (a : ℕ) N : ℕ) : K))
        - (if (a : ℕ) < N then -1 else 1) - 1 + (if odd then 1 else 0) := by
  unfold hv_ell
  rw [hv_sum_Sall, hv_sum_Sall]
  simp only [hv_lt_ff, hv_lt_ft, hv_lt_fn, hv_not_lt_tf, hv_not_lt_nf, hv_sgp_some, hv_sgp_none,
    hv_barO_false, hv_barO_true, hv_barO_none, Option.some.injEq, Prod.mk.injEq,
    Bool.false_eq_true, false_and, true_and, ite_true, ite_false, reduceCtorEq,
    sub_zero, Finset.sum_const_zero, add_zero, ite_self]
  rw [hv_sum_gt (fun b : Idx N M => if (b : ℕ) < N then (-1 : K) else 1) a,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_pos' (Finset.mem_univ a), hv_sum_sg,
    hv_sum_sg_lt]
  ring

/-- The coefficient of an index `(1,a)` is the opposite of the coefficient of `(0,a)`. -/
theorem hv_ell_true (odd : Bool) (a : Idx N M) :
    hv_ell K (Sall odd) (some (true, a)) = -hv_ell K (Sall odd) (some (false, a)) := by
  rw [hv_ell_false]
  unfold hv_ell
  rw [hv_sum_Sall, hv_sum_Sall]
  simp only [hv_lt_tt, hv_lt_ft, hv_lt_nt, hv_not_lt_tf, hv_not_lt_tn, hv_sgp_some, hv_sgp_none,
    hv_barO_false, hv_barO_true, hv_barO_none, Option.some.injEq, Prod.mk.injEq,
    Bool.true_eq_false, false_and, true_and, ite_true, ite_false, reduceCtorEq,
    sub_zero, Finset.sum_const_zero, add_zero, zero_add, ite_self]
  rw [hv_sum_gt (fun b : Idx N M => if (b : ℕ) < N then (-1 : K) else 1) a,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_pos' (Finset.mem_univ a), hv_sum_sg,
    hv_sum_sg_lt]
  ring

/-- The coefficient of `(0,a)` for a `δ`. -/
theorem hv_ell_false_lt (odd : Bool) {a : Idx N M} (h : (a : ℕ) < N) :
    hv_ell K (Sall odd) (some (false, a))
      = 2 * ((a : ℕ) : K) - 2 * (N : K) + 2 * (M : K) + (if odd then 1 else 0) := by
  rw [hv_ell_false, ite_pos' h, min_eq_left (le_of_lt h)]
  ring

/-- The coefficient of `(0,a)` for an `ε`. -/
theorem hv_ell_false_ge (odd : Bool) {a : Idx N M} (h : N ≤ (a : ℕ)) :
    hv_ell K (Sall odd) (some (false, a))
      = 2 * (M : K) + 2 * (N : K) - 2 - 2 * ((a : ℕ) : K) + (if odd then 1 else 0) := by
  rw [hv_ell_false, ite_neg' (not_lt.mpr h), min_eq_right h]
  ring

/-! ### The value of `Hval` on a weight -/

/-- `Hval (Sall odd) (hatv mu)` as a sum over the positions. -/
theorem hv_Hval_hatv (odd : Bool) (mu : Idx N M → K) :
    Hval (Sall odd) (hatv mu)
      = ∑ a : Idx N M, 2 * mu a * ((if (a : ℕ) < N then -1 else 1) * mu a
          + hv_ell K (Sall odd) (some (false, a))) := by
  rw [hv_Hval_eq, hv_sum_Sall, hv_sum_Sall]
  simp only [hv_hatv_false, hv_hatv_true, hv_hatv_none, hv_ell_true, hv_sgp_some, mul_zero,
    zero_mul, ite_self, add_zero]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ### The shift of the weight -/

theorem hv_shiftPlus_left (lam : Idx N M → K) {p q : Idx N M} (h : p ≠ q) :
    shiftPlus lam p q p = lam p - 1 := by
  unfold shiftPlus
  rw [ite_pos' (rfl : p = p), ite_neg' h, sub_zero]

theorem hv_shiftPlus_right (lam : Idx N M → K) {p q : Idx N M} (h : p ≠ q) :
    shiftPlus lam p q q = lam q - 1 := by
  unfold shiftPlus
  rw [ite_neg' h.symm, ite_pos' (rfl : q = q), sub_zero]

theorem hv_shiftPlus_of_ne (lam : Idx N M → K) {p q a : Idx N M} (hp : a ≠ p) (hq : a ≠ q) :
    shiftPlus lam p q a = lam a := by
  unfold shiftPlus
  rw [ite_neg' hp, ite_neg' hq, sub_zero, sub_zero]

/-- The values of `Hval` on `λ` and on `λ - β`, `β = δ_s + ε_t` (positions `p < N ≤ q`), differ by
`-4` times the left-hand side of the atypicality condition `AtypicalPlus`. -/
theorem Hval_shiftPlus (odd : Bool) (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) :
    Hval (Sall odd) (hatv lam) - Hval (Sall odd) (hatv (shiftPlus lam p q))
      = -4 * (lam p - lam q + ((N : K) - ((p : ℕ) : K)) + (((q : ℕ) : K) - (N : K) + 1)
          - (2 * (M : K) + (if odd then 1 else 0))) := by
  have hpq : p ≠ q := by
    intro e
    rw [e] at hp
    omega
  rw [hv_Hval_hatv, hv_Hval_hatv, ← Finset.sum_sub_distrib, Fintype.sum_eq_add p q hpq]
  · rw [hv_shiftPlus_left lam hpq, hv_shiftPlus_right lam hpq, hv_ell_false_lt odd hp,
      hv_ell_false_ge odd hq, ite_pos' hp, ite_neg' (not_lt.mpr hq)]
    ring
  · intro a ha
    rw [hv_shiftPlus_of_ne lam ha.1 ha.2, sub_self]

end OddSingularVector
