/-
The scalars `cspE` and `cglE` of the two Casimir operators of `g_0 = gl(M) ⊕ sp(2N)`
(`OSPE/ChainModel.lean`) in closed form.

* `hv_ellE_SeE_false`, `hv_ellE_SeE_true`: on the inner block `SeE` (the `(0,d)`, `(1,d)` with
  `d < N`, all odd), the coefficients of the linear part of `HvalE` are `ℓ_{(0,a)} = 2a - 2N` and
  `ℓ_{(1,a)} = 2N - 2a`.
* `hv_ellE_SdE`: on the outer positions `SdE` (the `(0,e)` with `N ≤ e`, all even),
  `ℓ_{(0,k)} = 2N + M - 1 - 2k`.
* `cspE_eq`: `cspE λ i = HvalE SeE (hatv λ) - 4 ellE λ i - 2`;
  `cglE_eq`: `cglE λ (0,k) = HvalE SdE (hatv λ) - 2 (λ_k - k) - (2N + M - 2)`.
* `cspE_sub`, `cglE_sub`: the differences of two such scalars.
-/
import OddSingularVector.OSPE.ChainModel

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The difference of two values of `HvalE` -/

/-- `HvalE S w - HvalE S v` through the quadratic and the linear part of `HvalE`. -/
theorem HvalE_sub_eq (S : Finset (IdxO N M)) (w v : IdxO N M → K) :
    HvalE S w - HvalE S v = ∑ a ∈ S, (sgp K a * (w a + v a) * (w a - v a)
      + (w a - v a) * hv_ellE K S a) := by
  rw [hvE_Hval_eq, hvE_Hval_eq, Finset.sum_add_distrib]
  have h1 : ∑ a ∈ S, sgp K a * (w a + v a) * (w a - v a)
      = ∑ a ∈ S, sgp K a * w a * w a - ∑ a ∈ S, sgp K a * v a * v a := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h2 : ∑ a ∈ S, (w a - v a) * hv_ellE K S a
      = ∑ a ∈ S, w a * hv_ellE K S a - ∑ a ∈ S, v a * hv_ellE K S a := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h1, h2]
  ring

/-! ### Sums over the two blocks -/

/-- A sum over the inner block, as a sum over the positions `c < N`. -/
theorem sum_SeE (g : IdxO N M → K) :
    ∑ j ∈ (SeE : Finset (IdxO N M)), g j
      = ∑ c : Fin N, (g (some (false, Fin.castAdd M c)) + g (some (true, Fin.castAdd M c))) := by
  unfold SeE
  rw [Finset.sum_filter, hv_sum_univ, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [isSe, Finset.sum_add_distrib]

/-- A sum over the outer positions, as a sum over the positions `N + c`. -/
theorem sum_SdE (g : IdxO N M → K) :
    ∑ j ∈ (SdE : Finset (IdxO N M)), g j = ∑ c : Fin M, g (some (false, Fin.natAdd N c)) := by
  unfold SdE
  rw [Finset.sum_filter, hv_sum_univ, Fin.sum_univ_add, Fin.sum_univ_add]
  have h : ∀ c : Fin N, ¬ N ≤ (c : ℕ) := fun c => not_le.mpr c.isLt
  simp [isSd, h]

theorem ordE_castAdd (c : Fin N) : ordE (Fin.castAdd M c : Idx N M) = M + (c : ℕ) :=
  ordE_lt_N _ c.isLt

theorem ordE_natAdd (c : Fin M) : ordE (Fin.natAdd N c : Idx N M) = (c : ℕ) := by
  rw [ordE_ge_N _ (by simp)]
  simp

/-! ### Counting -/

theorem cntF_lt {n : ℕ} (a : Fin n) (x : K) :
    ∑ c : Fin n, (if (c : ℕ) < (a : ℕ) then x else 0) = ((a : ℕ) : K) * x := by
  rw [Fin.sum_univ_eq_sum_range (fun y => if y < (a : ℕ) then x else 0) n,
    hv_sum_range_lt _ (le_of_lt a.isLt), Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem cntF_gt {n : ℕ} (a : Fin n) (x : K) :
    ∑ c : Fin n, (if (a : ℕ) < (c : ℕ) then x else 0) = ((n : K) - 1 - ((a : ℕ) : K)) * x := by
  rw [Fin.sum_univ_eq_sum_range (fun y => if (a : ℕ) < y then x else 0) n]
  have e : ∀ y ∈ range n,
      (if (a : ℕ) < y then x else 0) = x - (if y < (a : ℕ) + 1 then x else 0) := by
    intro y _
    by_cases h : (a : ℕ) < y
    · rw [ite_pos' h, ite_neg' (by omega), sub_zero]
    · rw [ite_neg' h, ite_pos' (by omega), sub_self]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, hv_sum_range_lt _ a.isLt, Finset.sum_const,
    Finset.sum_const, Finset.card_range, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-! ### The coefficients of the linear part on the two blocks -/

/-- On the inner block, after `(0,a)` come the `(0,c)` with `a < c` and all the `(1,c)`, among
them the opposite index `(1,a)`; before it come the `(0,c)` with `c < a`. All the signs are `-1`. -/
theorem hv_ellE_SeE_false (a : Fin N) :
    hv_ellE K SeE (some (false, Fin.castAdd M a) : IdxO N M) = 2 * ((a : ℕ) : K) - 2 * (N : K) := by
  unfold hv_ellE
  rw [sum_SeE, sum_SeE]
  simp only [hvE_lt_ff, hvE_lt_ft, hvE_not_lt_tf, ordE_castAdd, Nat.add_lt_add_iff_left,
    hv_sgp_some, Fin.val_castAdd, Fin.is_lt, ite_true, hv_barO_false, hv_barO_true,
    Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and, true_and,
    ite_false, sub_zero, Fin.castAdd_inj, add_zero]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, cntF_gt, cntF_lt, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    nsmul_eq_mul]
  ring

/-- On the inner block, after `(1,a)` come the `(1,c)` with `c < a`; before it come all the
`(0,c)`, among them the opposite index `(0,a)`, and the `(1,c)` with `a < c`. -/
theorem hv_ellE_SeE_true (a : Fin N) :
    hv_ellE K SeE (some (true, Fin.castAdd M a) : IdxO N M) = 2 * (N : K) - 2 * ((a : ℕ) : K) := by
  unfold hv_ellE
  rw [sum_SeE, sum_SeE]
  simp only [hvE_lt_ft, hvE_not_lt_tf, hvE_lt_tt, ordE_castAdd, Nat.add_lt_add_iff_left,
    hv_sgp_some, Fin.val_castAdd, Fin.is_lt, ite_true, hv_barO_false, hv_barO_true,
    Option.some.injEq, Prod.mk.injEq, Bool.true_eq_false, false_and, true_and,
    ite_false, sub_zero, Fin.castAdd_inj, zero_add]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, cntF_gt, cntF_lt, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    nsmul_eq_mul]
  ring

/-- On the outer positions, after `(0,N+e)` come the `(0,N+c)` with `e < c`, before it the
`(0,N+c)` with `c < e`; all the signs are `1` and no opposite index occurs. -/
theorem hv_ellE_SdE (e : Fin M) :
    hv_ellE K SdE (some (false, Fin.natAdd N e) : IdxO N M)
      = (M : K) - 1 - 2 * ((e : ℕ) : K) := by
  have h : ∀ x : ℕ, ¬ N + x < N := fun x => by omega
  unfold hv_ellE
  rw [sum_SdE, sum_SdE]
  simp only [hvE_lt_ff, ordE_natAdd, hv_sgp_some, Fin.val_natAdd, hv_barO_false,
    Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and, ite_false, sub_zero, h,
    cntF_gt, cntF_lt]
  ring

theorem hv_ellE_SeE_false' {a : Idx N M} (ha : (a : ℕ) < N) :
    hv_ellE K SeE (some (false, a) : IdxO N M) = 2 * ((a : ℕ) : K) - 2 * (N : K) := by
  rw [show (some (false, a) : IdxO N M) = some (false, Fin.castAdd M ⟨a, ha⟩) from rfl,
    hv_ellE_SeE_false]

theorem hv_ellE_SeE_true' {a : Idx N M} (ha : (a : ℕ) < N) :
    hv_ellE K SeE (some (true, a) : IdxO N M) = 2 * (N : K) - 2 * ((a : ℕ) : K) := by
  rw [show (some (true, a) : IdxO N M) = some (true, Fin.castAdd M ⟨a, ha⟩) from rfl,
    hv_ellE_SeE_true]

theorem hv_ellE_SdE' {k : Idx N M} (hk : N ≤ (k : ℕ)) :
    hv_ellE K SdE (some (false, k) : IdxO N M)
      = 2 * (N : K) + (M : K) - 1 - 2 * ((k : ℕ) : K) := by
  have hkl := k.isLt
  obtain ⟨c, rfl⟩ : ∃ c : Fin M, k = Fin.natAdd N c :=
    ⟨⟨(k : ℕ) - N, by omega⟩, by ext; simp only [Fin.val_natAdd]; omega⟩
  rw [hv_ellE_SdE, Fin.val_natAdd]
  push_cast
  ring

/-! ### The scalars `cspE` and `cglE` -/

/-- The scalar on a row `i` of the inner block, before the evaluation of the coefficients. -/
theorem cspE_sub_HvalE (lam : Idx N M → K) {i : IdxO N M} (hi : i ∈ (SeE : Finset (IdxO N M))) :
    cspE lam i - HvalE SeE (hatv lam)
      = -4 * hatv lam i - 2 + (hv_ellE K SeE i - hv_ellE K SeE (barO i)) := by
  have hne : i ≠ barO i := by
    obtain ⟨b, a, rfl, _⟩ := mem_SeE.mp hi
    cases b <;> simp [barO]
  have hv : ∀ a, vvi lam i a
      = hatv lam a + ((if a = i then 1 else 0) - (if a = barO i then 1 else 0)) := by
    intro a
    unfold vvi
    simp only [barO_eq_iff]
    ring
  unfold cspE
  rw [HvalE_sub_eq, Finset.sum_eq_add_of_mem i (barO i) hi (barO_mem_SeE hi) hne]
  · simp only [hv, ↓reduceIte, hne, Ne.symm hne]
    rw [sgp_SeE hi, sgp_SeE (barO_mem_SeE hi), cs_hatv_barO]
    ring
  · intro c _ hc
    rw [hv, ite_neg' hc.1, ite_neg' hc.2]
    ring

theorem cspE_eq (lam : Idx N M → K) {i : IdxO N M} (hi : i ∈ (SeE : Finset (IdxO N M))) :
    cspE lam i = HvalE SeE (hatv lam) - 4 * ellE lam i - 2 := by
  have h := cspE_sub_HvalE lam hi
  obtain ⟨b, a, rfl, ha⟩ := mem_SeE.mp hi
  cases b
  · rw [hv_barO_false, hv_ellE_SeE_false' ha, hv_ellE_SeE_true' ha, hv_hatv_false] at h
    show _ = _ - 4 * (lam a + ((N : K) - ((a : ℕ) : K))) - 2
    linear_combination h
  · rw [hv_barO_true, hv_ellE_SeE_true' ha, hv_ellE_SeE_false' ha, hv_hatv_true] at h
    show _ = _ - 4 * -(lam a + ((N : K) - ((a : ℕ) : K))) - 2
    linear_combination h

/-- The scalar on a column `(0,k)` of the outer positions. -/
theorem cglE_eq (lam : Idx N M → K) {k : Idx N M} (hk : N ≤ (k : ℕ)) :
    cglE lam (some (false, k)) = HvalE SdE (hatv lam) - 2 * (lam k - ((k : ℕ) : K))
      - (2 * (N : K) + (M : K) - 2) := by
  have hj : (some (false, k) : IdxO N M) ∈ (SdE : Finset (IdxO N M)) := mem_SdE.mpr ⟨k, rfl, hk⟩
  have hv : ∀ a ∈ (SdE : Finset (IdxO N M)), vvj lam (some (false, k)) a
      = hatv lam a - (if a = some (false, k) then 1 else 0) := by
    intro a ha
    unfold vvj
    rw [ite_neg' (SdE_ne_barO_SdE ha hj), add_zero]
  have h : cglE lam (some (false, k)) - HvalE SdE (hatv lam)
      = -(2 * lam k - 1) - hv_ellE K SdE (some (false, k)) := by
    unfold cglE
    rw [HvalE_sub_eq, Finset.sum_eq_single_of_mem _ hj]
    · rw [hv _ hj, ite_pos' rfl, sgp_SdE hj, hv_hatv_false]
      ring
    · intro c hc hne
      rw [hv c hc, ite_neg' hne]
      ring
  rw [hv_ellE_SdE' hk] at h
  linear_combination h

/-! ### The differences -/

theorem cspE_sub (lam : Idx N M → K) {i x : IdxO N M} (hi : i ∈ (SeE : Finset (IdxO N M)))
    (hx : x ∈ (SeE : Finset (IdxO N M))) :
    cspE lam i - cspE lam x = -4 * (ellE lam i - ellE lam x) := by
  rw [cspE_eq lam hi, cspE_eq lam hx]
  ring

theorem cglE_sub (lam : Idx N M → K) {e k : Idx N M} (he : N ≤ (e : ℕ)) (hk : N ≤ (k : ℕ)) :
    cglE lam (some (false, e)) - cglE lam (some (false, k))
      = -2 * (lam e - lam k + (((k : ℕ) : K) - ((e : ℕ) : K))) := by
  rw [cglE_eq lam he, cglE_eq lam hk]
  ring

end OddSingularVector
