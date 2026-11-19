/-
The scalars of the chain formula.

The candidate of `OSP/Exist.lean` is built with the scalars `cgl lam j` and `cso odd lam i` by
which `Cas Sd` and `Cas (Se odd)` act on the columns and on the rows. This file computes them, and
the change of the scalar of `Cas (Sall odd)` under the shifts of the weight by `δ_s - ε_t` and by
`δ_s`.

* `cs_ell_Sd`, `cs_ell_Se_false`, `cs_ell_Se_true`: the coefficients `hv_ell` of the linear part
  of `Hval` for the two blocks `Sd` and `Se odd`.
* `cgl_eq`, `cgl_sub`: `cgl lam (0,k) = Hval Sd (hatv lam) + 2 λ_k - 2 k + N - 2`, so the
  differences are twice the scalars `B` of the chain formula.
* `cso_eq`, `cso_sub`: `cso odd lam i = Hval (Se odd) (hatv lam) + 4 ℓ(i) + 2` with `ℓ = ellO`, so
  the differences are four times the scalars `A` of the chain formula.
* `Hval_shift`, `Hval_shiftZero`: the scalars of `λ` and of `λ - β` differ by `-4` times the
  left-hand side of the atypicality condition `Atypical` (`β = δ_s - ε_t`), resp. `AtypicalZero`
  (`β = δ_s`, for `osp(2M+1|2N)`).
-/
import OddSingularVector.OSP.Family
import OddSingularVector.Defs.OSPChain

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Sums over the two blocks -/

/-- A sum over `Sd`: the indices `(0,a)` with `a` a `δ`. -/
theorem cs_sum_Sd (f : IdxO N M → K) :
    ∑ i ∈ (Sd : Finset (IdxO N M)), f i
      = ∑ a : Idx N M, (if (a : ℕ) < N then f (some (false, a)) else 0) := by
  have h1 : ∀ a : Idx N M,
      (if dO (some (false, a) : IdxO N M) = 1 then f (some (false, a)) else 0)
        = (if (a : ℕ) < N then f (some (false, a)) else 0) := by
    intro a
    rw [dO_f]
    by_cases h : (a : ℕ) < N
    · rw [ite_pos' h, ite_pos' h, ite_pos' rfl]
    · rw [ite_neg' h, ite_neg' h, ite_neg' (by norm_num : ¬ (0 : ℤ) = 1)]
  have h2 : ∀ a : Idx N M,
      (if dO (some (true, a) : IdxO N M) = 1 then f (some (true, a)) else 0) = 0 := by
    intro a
    rw [dO_t]
    by_cases h : (a : ℕ) < N
    · rw [ite_pos' h, ite_neg' (by norm_num : ¬ (-1 : ℤ) = 1)]
    · rw [ite_neg' h, ite_neg' (by norm_num : ¬ (0 : ℤ) = 1)]
  unfold Sd
  rw [Finset.sum_filter, hv_sum_univ, dO_n, ite_neg' (by norm_num : ¬ (0 : ℤ) = 1), add_zero,
    Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_congr rfl fun a _ => h2 a,
    Finset.sum_const_zero, add_zero]

/-- A sum over `Se odd`: the indices `(0,a)` and `(1,a)` with `a` an `ε`, and `none` if `odd`. -/
theorem cs_sum_Se (odd : Bool) (f : IdxO N M → K) :
    ∑ i ∈ Se odd, f i
      = ∑ a : Idx N M, (if N ≤ (a : ℕ) then f (some (false, a)) else 0)
        + ∑ a : Idx N M, (if N ≤ (a : ℕ) then f (some (true, a)) else 0)
        + (if odd then f none else 0) := by
  have h1 : ∀ a : Idx N M,
      (if dO (some (false, a) : IdxO N M) = 0 then f (some (false, a)) else 0)
        = (if N ≤ (a : ℕ) then f (some (false, a)) else 0) := by
    intro a
    rw [dO_f]
    by_cases h : (a : ℕ) < N
    · rw [ite_pos' h, ite_neg' (by norm_num : ¬ (1 : ℤ) = 0), ite_neg' (not_le.mpr h)]
    · rw [ite_neg' h, ite_pos' rfl, ite_pos' (not_lt.mp h)]
  have h2 : ∀ a : Idx N M,
      (if dO (some (true, a) : IdxO N M) = 0 then f (some (true, a)) else 0)
        = (if N ≤ (a : ℕ) then f (some (true, a)) else 0) := by
    intro a
    rw [dO_t]
    by_cases h : (a : ℕ) < N
    · rw [ite_pos' h, ite_neg' (by norm_num : ¬ (-1 : ℤ) = 0), ite_neg' (not_le.mpr h)]
    · rw [ite_neg' h, ite_pos' rfl, ite_pos' (not_lt.mp h)]
  unfold Se
  rw [Finset.sum_filter, hv_sum_Sall, dO_n, ite_pos' rfl,
    Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_congr rfl fun a _ => h2 a]

/-! ### Counting positions -/

/-- The sum of a constant over the positions of an interval. -/
theorem cs_count (c : K) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ N + M) :
    ∑ a : Idx N M, (if m ≤ (a : ℕ) ∧ (a : ℕ) < n then c else 0) = c * ((n : K) - (m : K)) := by
  have h : ∀ k : ℕ, k ≤ N + M →
      ∑ a : Idx N M, (if (a : ℕ) < k then c else 0) = c * (k : K) := by
    intro k hk
    rw [Fin.sum_univ_eq_sum_range (fun b => if b < k then c else 0) (N + M),
      hv_sum_range_lt _ hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  rw [mul_sub, ← h n hn, ← h m (le_trans hmn hn), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h1 : (a : ℕ) < m
  · rw [ite_neg' (fun h' : m ≤ (a : ℕ) ∧ (a : ℕ) < n => by omega),
      ite_pos' (by omega : (a : ℕ) < n), ite_pos' h1, sub_self]
  · by_cases h2 : (a : ℕ) < n
    · rw [ite_pos' (⟨by omega, h2⟩ : m ≤ (a : ℕ) ∧ (a : ℕ) < n), ite_pos' h2, ite_neg' h1,
        sub_zero]
    · rw [ite_neg' (fun h' : m ≤ (a : ℕ) ∧ (a : ℕ) < n => h2 h'.2), ite_neg' h2, ite_neg' h1,
        sub_zero]

/-- The `δ`'s after the position `k`. -/
theorem cs_count_d_gt (c : K) {k : Idx N M} (hk : (k : ℕ) < N) :
    ∑ a : Idx N M, (if (a : ℕ) < N then (if (k : ℕ) < (a : ℕ) then c else 0) else 0)
      = c * ((N : K) - 1 - ((k : ℕ) : K)) := by
  calc ∑ a : Idx N M, (if (a : ℕ) < N then (if (k : ℕ) < (a : ℕ) then c else 0) else 0)
      = ∑ a : Idx N M, (if (k : ℕ) + 1 ≤ (a : ℕ) ∧ (a : ℕ) < N then c else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> first | rfl | (exfalso; omega)
    _ = c * ((N : K) - 1 - ((k : ℕ) : K)) := by
        rw [cs_count c (m := (k : ℕ) + 1) (n := N) (by omega) (by omega)]
        push_cast
        ring

/-- The `δ`'s before the position `k`. -/
theorem cs_count_d_lt (c : K) {k : Idx N M} (hk : (k : ℕ) < N) :
    ∑ a : Idx N M, (if (a : ℕ) < N then (if (a : ℕ) < (k : ℕ) then c else 0) else 0)
      = c * ((k : ℕ) : K) := by
  calc ∑ a : Idx N M, (if (a : ℕ) < N then (if (a : ℕ) < (k : ℕ) then c else 0) else 0)
      = ∑ a : Idx N M, (if 0 ≤ (a : ℕ) ∧ (a : ℕ) < (k : ℕ) then c else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> first | rfl | (exfalso; omega)
    _ = c * ((k : ℕ) : K) := by
        rw [cs_count c (m := 0) (n := (k : ℕ)) (by omega) (by omega)]
        push_cast
        ring

/-- The `ε`'s after the position `q`. -/
theorem cs_count_e_gt (c : K) {q : Idx N M} (hq : N ≤ (q : ℕ)) :
    ∑ a : Idx N M, (if N ≤ (a : ℕ) then (if (q : ℕ) < (a : ℕ) then c else 0) else 0)
      = c * ((N : K) + (M : K) - 1 - ((q : ℕ) : K)) := by
  have hq' := q.isLt
  calc ∑ a : Idx N M, (if N ≤ (a : ℕ) then (if (q : ℕ) < (a : ℕ) then c else 0) else 0)
      = ∑ a : Idx N M, (if (q : ℕ) + 1 ≤ (a : ℕ) ∧ (a : ℕ) < N + M then c else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha := a.isLt
        split_ifs <;> first | rfl | (exfalso; omega)
    _ = c * ((N : K) + (M : K) - 1 - ((q : ℕ) : K)) := by
        rw [cs_count c (m := (q : ℕ) + 1) (n := N + M) (by omega) (by omega)]
        push_cast
        ring

/-- The `ε`'s before the position `q`. -/
theorem cs_count_e_lt (c : K) {q : Idx N M} (hq : N ≤ (q : ℕ)) :
    ∑ a : Idx N M, (if N ≤ (a : ℕ) then (if (a : ℕ) < (q : ℕ) then c else 0) else 0)
      = c * (((q : ℕ) : K) - (N : K)) := by
  have hq' := q.isLt
  calc ∑ a : Idx N M, (if N ≤ (a : ℕ) then (if (a : ℕ) < (q : ℕ) then c else 0) else 0)
      = ∑ a : Idx N M, (if N ≤ (a : ℕ) ∧ (a : ℕ) < (q : ℕ) then c else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> first | rfl | (exfalso; omega)
    _ = c * (((q : ℕ) : K) - (N : K)) :=
        cs_count c (m := N) (n := (q : ℕ)) hq (by omega)

/-- The `ε`'s other than the position `q`. -/
theorem cs_count_e_ne {q : Idx N M} (hq : N ≤ (q : ℕ)) :
    ∑ a : Idx N M, (if N ≤ (a : ℕ) then (1 : K) - (if a = q then 1 else 0) else 0)
      = (M : K) - 1 := by
  calc ∑ a : Idx N M, (if N ≤ (a : ℕ) then (1 : K) - (if a = q then 1 else 0) else 0)
      = ∑ a : Idx N M, ((if N ≤ (a : ℕ) ∧ (a : ℕ) < N + M then (1 : K) else 0)
          - (if a = q then 1 else 0)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : N ≤ (a : ℕ)
        · rw [ite_pos' h, ite_pos' (⟨h, a.isLt⟩ : N ≤ (a : ℕ) ∧ (a : ℕ) < N + M)]
        · have hne : ¬ a = q := fun e => h (by rw [e]; exact hq)
          rw [ite_neg' h, ite_neg' (fun h' : N ≤ (a : ℕ) ∧ (a : ℕ) < N + M => h h'.1),
            ite_neg' hne, sub_zero]
    _ = (M : K) - 1 := by
        rw [Finset.sum_sub_distrib, cs_count 1 (m := N) (n := N + M) (Nat.le_add_right N M) le_rfl,
          Finset.sum_ite_eq', ite_pos' (Finset.mem_univ q)]
        push_cast
        ring

/-- The `ε`'s other than the position `q`, with the equality written the other way. -/
theorem cs_count_e_ne' {q : Idx N M} (hq : N ≤ (q : ℕ)) :
    ∑ a : Idx N M, (if N ≤ (a : ℕ) then (1 : K) - (if q = a then 1 else 0) else 0)
      = (M : K) - 1 := by
  rw [← cs_count_e_ne hq]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a = q
  · rw [ite_pos' h, ite_pos' h.symm]
  · rw [ite_neg' h, ite_neg' (Ne.symm h)]

/-! ### The coefficients of the linear part of `Hval` for the two blocks -/

/-- The coefficient `hv_ell` for a set of indices on which the sign is constant. -/
theorem cs_ell_const (S : Finset (IdxO N M)) (c : K) (hS : ∀ j ∈ S, sgp K j = c)
    (k : IdxO N M) :
    hv_ell K S k
      = ∑ j ∈ S, (if (posV k : Idx (DV N M) 0) < posV j then
            c - (if j = barO k then 1 else 0) else 0)
        - ∑ i ∈ S, (if (posV i : Idx (DV N M) 0) < posV k then
            c - (if k = barO i then 1 else 0) else 0) := by
  unfold hv_ell
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [hS j hj]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [hS i hi]

/-- The coefficient of `(0,k)`, `k` a `δ`, for the block `Sd`: after it come the `(0,a)` with
`k < a < N`, before it the `(0,a)` with `a < k`. -/
theorem cs_ell_Sd {k : Idx N M} (hk : (k : ℕ) < N) :
    hv_ell K (Sd : Finset (IdxO N M)) (some (false, k))
      = 2 * ((k : ℕ) : K) - (N : K) + 1 := by
  rw [cs_ell_const Sd (-1) (fun j hj => sgp_Sd hj), cs_sum_Sd, cs_sum_Sd]
  simp only [hv_lt_ff, hv_barO_false, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true,
    false_and, ite_false, sub_zero]
  rw [cs_count_d_gt (-1) hk, cs_count_d_lt (-1) hk]
  ring

/-- The coefficient of `(0,q)`, `q` an `ε`, for the block `Se odd`: after it come the `(0,a)` with
`q < a`, `none` if `odd`, and all the `(1,a)`, among them the opposite index `(1,q)`; before it
come the `(0,a)` with `N ≤ a < q`. -/
theorem cs_ell_Se_false (odd : Bool) {q : Idx N M} (hq : N ≤ (q : ℕ)) :
    hv_ell K (Se odd) (some (false, q))
      = 2 * ((N : K) + (M : K) - 1 - ((q : ℕ) : K)) + (if odd then 1 else 0) := by
  rw [cs_ell_const (Se odd) 1 (fun j hj => sgp_Se hj), cs_sum_Se, cs_sum_Se]
  simp only [hv_lt_ff, hv_lt_ft, hv_lt_fn, hv_not_lt_tf, hv_not_lt_nf, hv_barO_false,
    hv_barO_true, hv_barO_none, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true,
    false_and, true_and, ite_true, ite_false, reduceCtorEq, sub_zero, Finset.sum_const_zero,
    add_zero, ite_self]
  rw [cs_count_e_gt 1 hq, cs_count_e_lt 1 hq, cs_count_e_ne hq]
  ring

/-- The coefficient of `(1,q)`, `q` an `ε`, for the block `Se odd`: after it come the `(1,a)` with
`N ≤ a < q`; before it come all the `(0,a)`, among them the opposite index `(0,q)`, `none` if
`odd`, and the `(1,a)` with `q < a`. -/
theorem cs_ell_Se_true (odd : Bool) {q : Idx N M} (hq : N ≤ (q : ℕ)) :
    hv_ell K (Se odd) (some (true, q))
      = -(2 * ((N : K) + (M : K) - 1 - ((q : ℕ) : K)) + (if odd then 1 else 0)) := by
  rw [cs_ell_const (Se odd) 1 (fun j hj => sgp_Se hj), cs_sum_Se, cs_sum_Se]
  simp only [hv_lt_tt, hv_lt_ft, hv_lt_nt, hv_not_lt_tf, hv_not_lt_tn, hv_barO_false,
    hv_barO_true, hv_barO_none, Option.some.injEq, Prod.mk.injEq, Bool.true_eq_false,
    false_and, true_and, ite_true, ite_false, reduceCtorEq, sub_zero, Finset.sum_const_zero,
    add_zero, zero_add, ite_self]
  rw [cs_count_e_gt 1 hq, cs_count_e_lt 1 hq, cs_count_e_ne' hq]
  ring

/-! ### The change of `Hval` with the eigenvalues -/

/-- The difference of two values of `Hval S`, as a sum over `S`. -/
theorem cs_Hval_sub (S : Finset (IdxO N M)) (v' v : IdxO N M → K) :
    Hval S v' - Hval S v
      = ∑ a ∈ S, (sgp K a * (v' a * v' a - v a * v a) + (v' a - v a) * hv_ell K S a) := by
  rw [hv_Hval_eq, hv_Hval_eq, add_sub_add_comm, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The eigenvalues at opposite indices are opposite. -/
theorem cs_hatv_barO (lam : Idx N M → K) (i : IdxO N M) : hatv lam (barO i) = -hatv lam i := by
  rcases i with _ | ⟨_ | _, a⟩
  · exact neg_zero.symm
  · rfl
  · exact (neg_neg (lam a)).symm

/-- The scalar of `Cas Sd` on a column, in terms of the coefficient `hv_ell`. -/
theorem cs_cgl_sub (lam : Idx N M → K) {j : IdxO N M} (hj : j ∈ (Sd : Finset (IdxO N M))) :
    cgl lam j - Hval Sd (hatv lam) = 2 * hatv lam j - 1 - hv_ell K Sd j := by
  unfold cgl
  rw [cs_Hval_sub, Finset.sum_eq_single_of_mem j hj]
  · rw [ite_pos' rfl, sgp_Sd hj]
    ring
  · intro a _ ha
    rw [ite_neg' ha]
    ring

/-- The scalar of `Cas Se` on a row other than the row of weight zero, in terms of the
coefficients `hv_ell`. -/
theorem cs_cso_sub (odd : Bool) (lam : Idx N M → K) {i : IdxO N M} (hi : i ∈ Se odd)
    (hne : i ≠ barO i) :
    cso odd lam i - Hval (Se odd) (hatv lam)
      = 4 * hatv lam i + 2 + hv_ell K (Se odd) i - hv_ell K (Se odd) (barO i) := by
  unfold cso
  rw [cs_Hval_sub, Finset.sum_eq_add_of_mem i (barO i) hi (barO_mem_Se hi) hne]
  · rw [barO_barO, ite_pos' rfl, ite_neg' (Ne.symm hne), sgp_Se hi, sgp_Se (barO_mem_Se hi),
      cs_hatv_barO]
    ring
  · intro a _ ha
    have h2 : ¬ barO a = i := fun e => ha.2 (by rw [← e, barO_barO])
    rw [ite_neg' ha.1, ite_neg' h2]
    ring

/-- An index `(b,q)` of the block `Se odd` is at an `ε`. -/
theorem cs_le_of_mem_Se {odd b : Bool} {q : Idx N M}
    (h : (some (b, q) : IdxO N M) ∈ Se odd) : N ≤ (q : ℕ) := by
  have hd := (mem_Se.mp h).2
  by_contra hlt
  cases b
  · rw [dO_f, ite_pos' (not_le.mp hlt)] at hd
    omega
  · rw [dO_t, ite_pos' (not_le.mp hlt)] at hd
    omega

/-! ### The scalars of the chain formula -/

/-- The scalar of `Cas Se` on a row, in closed form. -/
theorem cso_eq [CharZero K] (odd : Bool) (lam : Idx N M → K) {i : IdxO N M} (hi : i ∈ Se odd) :
    cso odd lam i = Hval (Se odd) (hatv lam) + 4 * ellO odd lam i + 2 := by
  rcases i with _ | ⟨_ | _, q⟩
  · have h : cso odd lam none = Hval (Se odd) (hatv lam) := by
      unfold cso
      refine congrArg (Hval (Se odd)) (funext fun a => ?_)
      rcases a with _ | ⟨b, x⟩
      · rw [hv_barO_none, ite_pos' rfl, add_sub_cancel_right]
      · have h1 : ¬ (some (b, x) : IdxO N M) = none := Option.some_ne_none _
        have h2 : ¬ barO (some (b, x) : IdxO N M) = none := Option.some_ne_none _
        rw [ite_neg' h1, ite_neg' h2, add_zero, sub_zero]
    rw [h]
    show Hval (Se odd) (hatv lam) = Hval (Se odd) (hatv lam) + 4 * (-(1 / 2 : K)) + 2
    ring
  · have hq := cs_le_of_mem_Se hi
    have h := cs_cso_sub odd lam hi
      (fun e => Bool.false_ne_true (congrArg Prod.fst (Option.some.inj e)))
    rw [hv_barO_false, cs_ell_Se_false odd hq, cs_ell_Se_true odd hq, hv_hatv_false] at h
    unfold ellO
    cases odd
    · rw [ite_neg' Bool.false_ne_true] at h ⊢
      linear_combination h
    · rw [ite_pos' rfl] at h ⊢
      linear_combination h
  · have hq := cs_le_of_mem_Se hi
    have h := cs_cso_sub odd lam hi
      (fun e => Bool.false_ne_true (congrArg Prod.fst (Option.some.inj e)).symm)
    rw [hv_barO_true, cs_ell_Se_false odd hq, cs_ell_Se_true odd hq, hv_hatv_true] at h
    unfold ellO
    cases odd
    · rw [ite_neg' Bool.false_ne_true] at h ⊢
      linear_combination h
    · rw [ite_pos' rfl] at h ⊢
      linear_combination h

/-- The differences of the scalars of `Cas Se` are four times the differences of `ellO`. -/
theorem cso_sub [CharZero K] (odd : Bool) (lam : Idx N M → K) {i x : IdxO N M}
    (hi : i ∈ Se odd) (hx : x ∈ Se odd) :
    cso odd lam i - cso odd lam x = 4 * (ellO odd lam i - ellO odd lam x) := by
  rw [cso_eq odd lam hi, cso_eq odd lam hx]
  ring

/-- The scalar of `Cas Sd` on a column, in closed form. -/
theorem cgl_eq (lam : Idx N M → K) {k : Idx N M} (hk : (k : ℕ) < N) :
    cgl lam (some (false, k))
      = Hval Sd (hatv lam) + 2 * lam k - 2 * ((k : ℕ) : K) + (N : K) - 2 := by
  have h := cs_cgl_sub lam (fp_mem_Sd hk)
  rw [cs_ell_Sd hk, hv_hatv_false] at h
  linear_combination h

/-- The differences of the scalars of `Cas Sd` are twice the scalars `B` of the chain formula. -/
theorem cgl_sub (lam : Idx N M → K) {p k : Idx N M} (hp : (p : ℕ) < N) (hk : (k : ℕ) < N) :
    cgl lam (some (false, p)) - cgl lam (some (false, k))
      = 2 * (lam p - lam k + (((k : ℕ) : K) - ((p : ℕ) : K))) := by
  rw [cgl_eq lam hp, cgl_eq lam hk]
  ring

/-! ### The shifts of the weight -/

/-- The weight `λ - (δ_s - ε_t)` at the position of `δ_s`. -/
theorem cs_shift_left (lam : Idx N M → K) {p q : Idx N M} (h : p ≠ q) :
    shift lam p q p = lam p - 1 := by
  unfold shift
  rw [ite_pos' (rfl : p = p), ite_neg' h, add_zero]

/-- The weight `λ - (δ_s - ε_t)` at the position of `ε_t`. -/
theorem cs_shift_right (lam : Idx N M → K) {p q : Idx N M} (h : p ≠ q) :
    shift lam p q q = lam q + 1 := by
  unfold shift
  rw [ite_neg' h.symm, ite_pos' (rfl : q = q), sub_zero]

/-- The weight `λ - (δ_s - ε_t)` at the other positions. -/
theorem cs_shift_of_ne (lam : Idx N M → K) {p q a : Idx N M} (hp : a ≠ p) (hq : a ≠ q) :
    shift lam p q a = lam a := by
  unfold shift
  rw [ite_neg' hp, ite_neg' hq, sub_zero, add_zero]

/-- The weight `λ - δ_s` at the position of `δ_s`. -/
theorem cs_shiftZero_self (lam : Idx N M → K) (p : Idx N M) :
    shiftZero lam p p = lam p - 1 := by
  unfold shiftZero
  rw [ite_pos' (rfl : p = p)]

/-- The weight `λ - δ_s` at the other positions. -/
theorem cs_shiftZero_of_ne (lam : Idx N M → K) {p a : Idx N M} (hp : a ≠ p) :
    shiftZero lam p a = lam a := by
  unfold shiftZero
  rw [ite_neg' hp, sub_zero]

/-- The values of `Hval` on `λ` and on `λ - β`, `β = δ_s - ε_t` (positions `p < N ≤ q`). -/
theorem Hval_shift (odd : Bool) (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) :
    Hval (Sall odd) (hatv lam) - Hval (Sall odd) (hatv (shift lam p q))
      = -4 * (lam p + lam q + ((N : K) - ((p : ℕ) : K)) - (((q : ℕ) : K) - (N : K) + 1)) := by
  have hpq : p ≠ q := by
    intro e
    rw [e] at hp
    omega
  rw [hv_Hval_hatv, hv_Hval_hatv, ← Finset.sum_sub_distrib, Fintype.sum_eq_add p q hpq]
  · rw [cs_shift_left lam hpq, cs_shift_right lam hpq, hv_ell_false_lt odd hp,
      hv_ell_false_ge odd hq, ite_pos' hp, ite_neg' (not_lt.mpr hq)]
    ring
  · intro a ha
    rw [cs_shift_of_ne lam ha.1 ha.2, sub_self]

/-- The values of `Hval` on `λ` and on `λ - δ_s` (position `p < N`), for `osp(2M+1|2N)`. -/
theorem Hval_shiftZero (lam : Idx N M → K) {p : Idx N M} (hp : (p : ℕ) < N) :
    Hval (Sall true) (hatv lam) - Hval (Sall true) (hatv (shiftZero lam p))
      = -4 * (lam p + ((N : K) - ((p : ℕ) : K)) - (M : K) - 1) := by
  rw [hv_Hval_hatv, hv_Hval_hatv, ← Finset.sum_sub_distrib, Fintype.sum_eq_single p]
  · rw [cs_shiftZero_self, hv_ell_false_lt true hp, ite_pos' hp, ite_pos' rfl]
    ring
  · intro a ha
    rw [cs_shiftZero_of_ne lam ha, sub_self]

end OddSingularVector
