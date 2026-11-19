/-
The Casimir scalar of the Borel subalgebra (II) and the shifts of the weight by `ε_p ± δ_q`.

`OSP/HvalShift.lean` with the order `posE`.

* `hvE_Hval_eq`: `HvalE S v = ∑ σ_i v_i² + ∑ v_k ℓ_k`, where `ℓ_k` (`hv_ellE`) is the sum of
  `σ_j - [j = \bar k]` over the indices `j` of `S` after `k` minus the same sum over those before.
* `hv_ellE_false`, `hv_ellE_true`: for the set of all the indices, `ℓ_{(0,a)} = 2a - 2N` for a
  `δ`, `2M - 2 - 2a` for an `ε`, and `ℓ_{(1,a)} = -ℓ_{(0,a)}`; so
  `HvalE (Sall false) (hatv μ) = 2 (μ, μ + 2ρ)` with the `ρ` of (II).
* `HvalE_shiftPlus`, `HvalE_shift`: the scalars of `λ` and of `λ - β` differ by `4` times the
  left-hand side of `AtypicalPlusE`, resp. `AtypicalMinusE`.
-/
import OddSingularVector.OSPE.CasScalar
import OddSingularVector.OSP.HvalShift
import OddSingularVector.OSP.ChainScalar

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The linear part of `HvalE` -/

variable (K) in
/-- The coefficient of `v k` in the part of `HvalE S v` which is linear in `v`. -/
def hv_ellE (S : Finset (IdxO N M)) (k : IdxO N M) : K :=
  ∑ j ∈ S, (if posE k < posE j then sgp K j - (if j = barO k then 1 else 0) else 0)
    - ∑ i ∈ S, (if posE i < posE k then sgp K i - (if k = barO i then 1 else 0) else 0)

/-- `HvalE S v` is the sum of a diagonal quadratic form and of a linear form in `v`. -/
theorem hvE_Hval_eq (S : Finset (IdxO N M)) (v : IdxO N M → K) :
    HvalE S v = ∑ i ∈ S, sgp K i * v i * v i + ∑ k ∈ S, v k * hv_ellE K S k := by
  have h : ∀ i j : IdxO N M,
      (if posE i < posE j then sgp K j * ccO K i j * (v i - ssO K i j * v j) else 0)
        = v i * (if posE i < posE j then sgp K j - (if j = barO i then 1 else 0) else 0)
          - v j * (if posE i < posE j then sgp K i - (if j = barO i then 1 else 0) else 0) := by
    intro i j
    by_cases hlt : posE i < posE j
    · rw [ite_pos' hlt, ite_pos' hlt, ite_pos' hlt, ← hv_sgp_mul_ccO, ← hv_sgp_mul_ccO',
        ← sgp_mul_ssO (K := K) i j]
      ring
    · rw [ite_neg' hlt, ite_neg' hlt, ite_neg' hlt, mul_zero, mul_zero, sub_zero]
  unfold HvalE hv_ellE
  congr 1
  simp only [h]
  simp only [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

/-! ### The order of the positions -/

theorem hvE_lt_ff (a b : Idx N M) :
    posE (some (false, a) : IdxO N M) < posE (some (false, b)) ↔ ordE a < ordE b := by
  rw [posE_false, posE_false]

theorem hvE_lt_ft (a b : Idx N M) : posE (some (false, a) : IdxO N M) < posE (some (true, b)) :=
  posE_lt_ft a b

theorem hvE_not_lt_tf (a b : Idx N M) :
    ¬ posE (some (true, a) : IdxO N M) < posE (some (false, b)) :=
  not_lt.mpr (le_of_lt (posE_lt_ft b a))

theorem hvE_lt_tt (a b : Idx N M) :
    posE (some (true, a) : IdxO N M) < posE (some (true, b)) ↔ ordE b < ordE a := by
  have := ordE_lt a
  have := ordE_lt b
  rw [posE_true, posE_true]
  omega

/-! ### Counting along `ordE` -/

theorem cntE_range (n c : ℕ) :
    ∑ x ∈ range n, (if x < c then (1 : K) else 0) = ((min n c : ℕ) : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : n < c
    · rw [ite_pos' h, min_eq_left (le_of_lt h), min_eq_left (Nat.succ_le_of_lt h)]
      push_cast
      ring
    · rw [ite_neg' h, min_eq_right (not_lt.mp h), min_eq_right (by omega), add_zero]

/-- The sum of the signs over the positions before `a` in the order (II). -/
theorem sumE_lt (a : Idx N M) :
    ∑ b : Idx N M, (if ordE b < ordE a then (if (b : ℕ) < N then (-1 : K) else 1) else 0)
      = if (a : ℕ) < N then (M : K) - ((a : ℕ) : K) else ((a : ℕ) : K) - (N : K) := by
  set c := ordE a with hc
  unfold ordE
  rw [Fin.sum_univ_eq_sum_range
      (fun b => if (if b < N then M + b else b - N) < c then
        (if b < N then (-1 : K) else 1) else 0) (N + M), Finset.sum_range_add]
  have e1 : ∑ x ∈ range N, (if (if x < N then M + x else x - N) < c then
      (if x < N then (-1 : K) else 1) else 0)
      = -∑ x ∈ range N, (if x < c - M then (1 : K) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    rw [ite_pos' hx', ite_pos' hx']
    by_cases h : M + x < c
    · rw [ite_pos' h, ite_pos' (by omega)]
    · rw [ite_neg' h, ite_neg' (by omega), neg_zero]
  have e2 : ∑ x ∈ range M, (if (if N + x < N then M + (N + x) else N + x - N) < c then
      (if N + x < N then (-1 : K) else 1) else 0)
      = ∑ x ∈ range M, (if x < c then (1 : K) else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : ¬ (N + x < N) := by omega
    simp only [h1, ite_false, Nat.add_sub_cancel_left]
  rw [e1, e2, cntE_range, cntE_range]
  by_cases ha : (a : ℕ) < N
  · rw [ite_pos' ha]
    have e : c = M + (a : ℕ) := by rw [hc, ordE_lt_N a ha]
    rw [e, show M + (a : ℕ) - M = a by omega, min_eq_right (le_of_lt ha),
      min_eq_left (Nat.le_add_right M a)]
    ring
  · rw [ite_neg' ha]
    have hal := a.isLt
    have e : c = (a : ℕ) - N := by rw [hc, ordE_ge_N a (not_lt.mp ha)]
    rw [e, show (a : ℕ) - N - M = 0 by omega, min_eq_right (Nat.zero_le N),
      min_eq_right (by omega : (a : ℕ) - N ≤ M)]
    push_cast [Nat.cast_sub (not_lt.mp ha)]
    ring

/-- The sum over the positions after `a` in the order (II). -/
theorem sumE_gt (f : Idx N M → K) (a : Idx N M) :
    ∑ b : Idx N M, (if ordE a < ordE b then f b else 0)
      = ∑ b : Idx N M, f b - ∑ b : Idx N M, (if ordE b < ordE a then f b else 0) - f a := by
  calc ∑ b : Idx N M, (if ordE a < ordE b then f b else 0)
      = ∑ b : Idx N M, (f b - (if ordE b < ordE a then f b else 0)
          - (if b = a then f b else 0)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rcases lt_trichotomy (ordE b) (ordE a) with h | h | h
        · rw [ite_neg' (by omega), ite_pos' h,
            ite_neg' (fun e : b = a => by rw [e] at h; exact lt_irrefl _ h), sub_self, sub_zero]
        · rw [ite_neg' (by omega), ite_neg' (by omega), ite_pos' (ordE_injective h), sub_zero,
            sub_self]
        · rw [ite_pos' h, ite_neg' (by omega),
            ite_neg' (fun e : b = a => by rw [e] at h; exact lt_irrefl _ h), sub_zero, sub_zero]
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          ite_pos' (Finset.mem_univ a)]

/-! ### The coefficients of the linear part for the set of all the indices -/

/-- The value of `sumE_lt`, as a function of the position. -/
def cntE (a : Idx N M) : K :=
  if (a : ℕ) < N then (M : K) - ((a : ℕ) : K) else ((a : ℕ) : K) - (N : K)

/-- The coefficient of an index `(0,a)`: after it come the `(0,b)` with `ordE a < ordE b` and all
the `(1,b)`, among them the opposite index `(1,a)`; before it come the `(0,b)` with
`ordE b < ordE a`. -/
theorem hv_ellE_false (a : Idx N M) :
    hv_ellE K (Sall false) (some (false, a))
      = 2 * ((M : K) - (N : K)) - 2 * cntE a - (if (a : ℕ) < N then -1 else 1) - 1 := by
  unfold hv_ellE cntE
  rw [hv_sum_Sall, hv_sum_Sall]
  simp only [hvE_lt_ff, hvE_lt_ft, hvE_not_lt_tf, hv_sgp_some,
    hv_barO_false, hv_barO_true, Option.some.injEq, Prod.mk.injEq,
    Bool.false_eq_true, false_and, true_and, ite_true, ite_false, reduceCtorEq,
    sub_zero, Finset.sum_const_zero, add_zero, ite_self]
  rw [sumE_gt (fun b : Idx N M => if (b : ℕ) < N then (-1 : K) else 1) a,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_pos' (Finset.mem_univ a), hv_sum_sg,
    sumE_lt]
  ring

/-- The coefficient of an index `(1,a)` is the opposite of the coefficient of `(0,a)`. -/
theorem hv_ellE_true (a : Idx N M) :
    hv_ellE K (Sall false) (some (true, a)) = -hv_ellE K (Sall false) (some (false, a)) := by
  rw [hv_ellE_false]
  unfold hv_ellE cntE
  rw [hv_sum_Sall, hv_sum_Sall]
  simp only [hvE_lt_tt, hvE_lt_ft, hvE_not_lt_tf, hv_sgp_some,
    hv_barO_false, hv_barO_true, Option.some.injEq, Prod.mk.injEq,
    Bool.true_eq_false, false_and, true_and, ite_true, ite_false, reduceCtorEq,
    sub_zero, Finset.sum_const_zero, add_zero, zero_add, ite_self]
  rw [sumE_gt (fun b : Idx N M => if (b : ℕ) < N then (-1 : K) else 1) a,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_pos' (Finset.mem_univ a), hv_sum_sg,
    sumE_lt]
  ring

theorem hv_ellE_false_lt {a : Idx N M} (h : (a : ℕ) < N) :
    hv_ellE K (Sall false) (some (false, a)) = 2 * ((a : ℕ) : K) - 2 * (N : K) := by
  rw [hv_ellE_false, cntE, ite_pos' h, ite_pos' h]
  ring

theorem hv_ellE_false_ge {a : Idx N M} (h : N ≤ (a : ℕ)) :
    hv_ellE K (Sall false) (some (false, a)) = 2 * (M : K) - 2 - 2 * ((a : ℕ) : K) := by
  rw [hv_ellE_false, cntE, ite_neg' (not_lt.mpr h), ite_neg' (not_lt.mpr h)]
  ring

/-! ### The value of `HvalE` on a weight -/

/-- `HvalE (Sall false) (hatv mu)` as a sum over the positions. -/
theorem hvE_Hval_hatv (mu : Idx N M → K) :
    HvalE (Sall false) (hatv mu)
      = ∑ a : Idx N M, 2 * mu a * ((if (a : ℕ) < N then -1 else 1) * mu a
          + hv_ellE K (Sall false) (some (false, a))) := by
  rw [hvE_Hval_eq, hv_sum_Sall, hv_sum_Sall]
  simp only [hv_hatv_false, hv_hatv_true, hv_ellE_true, hv_sgp_some, mul_zero,
    zero_mul, ite_self, add_zero, Bool.false_eq_true, ite_false]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ### The shifts of the weight -/

/-- The values of `HvalE` on `λ` and on `λ - (ε_p + δ_q)` (positions `d < N ≤ e`). -/
theorem HvalE_shiftPlus (lam : Idx N M → K) {e d : Idx N M} (he : N ≤ (e : ℕ))
    (hd : (d : ℕ) < N) :
    HvalE (Sall false) (hatv lam) - HvalE (Sall false) (hatv (shiftPlus lam d e))
      = 4 * (lam e - lam d + ((M : K) - (N : K) - ((e : ℕ) : K) + ((d : ℕ) : K) - 1)) := by
  have hde : d ≠ e := by
    intro h
    rw [h] at hd
    omega
  rw [hvE_Hval_hatv, hvE_Hval_hatv, ← Finset.sum_sub_distrib, Fintype.sum_eq_add d e hde]
  · rw [hv_shiftPlus_left lam hde, hv_shiftPlus_right lam hde, hv_ellE_false_lt hd,
      hv_ellE_false_ge he, ite_pos' hd, ite_neg' (not_lt.mpr he)]
    ring
  · intro a ha
    rw [hv_shiftPlus_of_ne lam ha.1 ha.2, sub_self]

/-- The values of `HvalE` on `λ` and on `λ - (ε_p - δ_q)` (positions `d < N ≤ e`). -/
theorem HvalE_shift (lam : Idx N M → K) {e d : Idx N M} (he : N ≤ (e : ℕ))
    (hd : (d : ℕ) < N) :
    HvalE (Sall false) (hatv lam) - HvalE (Sall false) (hatv (shift lam e d))
      = 4 * (lam e + lam d + ((M : K) + (N : K) - ((e : ℕ) : K) - ((d : ℕ) : K) - 1)) := by
  have hed : e ≠ d := by
    intro h
    rw [h] at he
    omega
  rw [hvE_Hval_hatv, hvE_Hval_hatv, ← Finset.sum_sub_distrib, Fintype.sum_eq_add e d hed]
  · rw [cs_shift_left lam hed, cs_shift_right lam hed, hv_ellE_false_lt hd,
      hv_ellE_false_ge he, ite_pos' hd, ite_neg' (not_lt.mpr he)]
    ring
  · intro a ha
    rw [cs_shift_of_ne lam ha.1 ha.2, sub_self]

end OddSingularVector
