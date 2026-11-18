/-
The scalar of the candidate along the line `λ + τ β`, `β = δ_p + ε_q`.

The scalar `kap` of `OSP/Exist.lean` is a product of differences of values of `Hval`. Along the
line each factor is an affine function of `τ` whose slope is `2`, `-4` or `-8`
(`cgl_line`, `cso_line`), so `kap` vanishes at finitely many points of the line
(`kap_line_finite`). Where it does not vanish the candidate is not zero (`wCas_ne_zero`).
-/
import OddSingularVector.OSP.Exist
import OddSingularVector.OSP.Limit

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The candidate is not zero when its scalar is not zero -/

theorem wCas_ne_zero [CharZero K] (odd : Bool) (lam : Idx N M → K) {i₀ j₀ : IdxO N M}
    (hi : i₀ ∈ Se odd) (hj : j₀ ∈ (Sd : Finset (IdxO N M))) (hk : kap odd lam i₀ j₀ ≠ 0) :
    wCas odd lam i₀ j₀ ≠ 0 := by
  intro h0
  have h := wCas_congr odd lam hi hj
  rw [h0, zero_sub] at h
  have h' := (Submodule.neg_mem_iff _).mp h
  exact hk (OLT_not_mem odd lam hi hj (fun hT => hT.elim (lt_irrefl _) (lt_irrefl _)) h')

/-! ### The direction of the line -/

variable (K) in
/-- The direction of the line: the weight `δ_p + ε_q`. -/
def betPQ (p q : Idx N M) : Idx N M → K :=
  fun a => (if a = p then 1 else 0) + (if a = q then 1 else 0)

theorem hatv_bet_fp {p q : Idx N M} (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) :
    hatv (betPQ K p q) (some (false, p)) = 1 := by
  have hpq : p ≠ q := fun e => by rw [e] at hp; omega
  show (if p = p then (1 : K) else 0) + (if p = q then 1 else 0) = 1
  rw [ite_pos' rfl, ite_neg' hpq, add_zero]

theorem hatv_bet_fq {p q : Idx N M} (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) :
    hatv (betPQ K p q) (some (false, q)) = 1 := by
  have hqp : q ≠ p := fun e => by rw [e] at hq; omega
  show (if q = p then (1 : K) else 0) + (if q = q then 1 else 0) = 1
  rw [ite_neg' hqp, ite_pos' rfl, zero_add]

theorem hatv_bet_tq {p q : Idx N M} (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) :
    hatv (betPQ K p q) (some (true, q)) = -1 := by
  have hqp : q ≠ p := fun e => by rw [e] at hq; omega
  show -((if q = p then (1 : K) else 0) + (if q = q then 1 else 0)) = -1
  rw [ite_neg' hqp, ite_pos' rfl, zero_add]

theorem hatv_bet_Sd {p q : Idx N M} (hq : N ≤ (q : ℕ)) {a : IdxO N M}
    (ha : a ∈ (Sd : Finset (IdxO N M))) (hne : a ≠ some (false, p)) :
    hatv (betPQ K p q) a = 0 := by
  have hd := mem_Sd.mp ha
  rcases a with _ | ⟨_ | _, b⟩
  · rfl
  · have hb : (b : ℕ) < N := by
      by_contra h
      rw [dO_f, ite_neg' h] at hd
      omega
    have h1 : b ≠ p := fun e => hne (by rw [e])
    have h2 : b ≠ q := fun e => by rw [e] at hb; omega
    show (if b = p then (1 : K) else 0) + (if b = q then 1 else 0) = 0
    rw [ite_neg' h1, ite_neg' h2, add_zero]
  · exfalso
    rw [dO_t] at hd
    split_ifs at hd
    omega

theorem hatv_bet_Se (odd : Bool) {p q : Idx N M} (hp : (p : ℕ) < N) {a : IdxO N M}
    (ha : a ∈ Se odd) (h1 : a ≠ some (false, q)) (h2 : a ≠ some (true, q)) :
    hatv (betPQ K p q) a = 0 := by
  have hd := (mem_Se.mp ha).2
  rcases a with _ | ⟨_ | _, b⟩
  · rfl
  · have hb : ¬ (b : ℕ) < N := by
      intro h
      rw [dO_f, ite_pos' h] at hd
      omega
    have e1 : b ≠ p := fun e => hb (by rw [e]; exact hp)
    have e2 : b ≠ q := fun e => h1 (by rw [e])
    show (if b = p then (1 : K) else 0) + (if b = q then 1 else 0) = 0
    rw [ite_neg' e1, ite_neg' e2, add_zero]
  · have hb : ¬ (b : ℕ) < N := by
      intro h
      rw [dO_t, ite_pos' h] at hd
      omega
    have e1 : b ≠ p := fun e => hb (by rw [e]; exact hp)
    have e2 : b ≠ q := fun e => h2 (by rw [e])
    show -((if b = p then (1 : K) else 0) + (if b = q then 1 else 0)) = 0
    rw [ite_neg' e1, ite_neg' e2, add_zero, neg_zero]

theorem sgp_Sd {a : IdxO N M} (ha : a ∈ (Sd : Finset (IdxO N M))) : sgp K a = -1 := by
  unfold sgp
  rw [ite_pos' ((pO_iff_dO a).mpr (by rw [mem_Sd.mp ha]; norm_num))]

theorem sgp_Se {odd : Bool} {a : IdxO N M} (ha : a ∈ Se odd) : sgp K a = 1 := by
  unfold sgp
  rw [ite_neg' (fun h => (pO_iff_dO a).mp h (mem_Se.mp ha).2)]

theorem fp_mem_Sd {p : Idx N M} (hp : (p : ℕ) < N) :
    (some (false, p) : IdxO N M) ∈ (Sd : Finset (IdxO N M)) :=
  mem_Sd.mpr (by rw [dO_f, ite_pos' hp])

theorem q_mem_Se (odd : Bool) (b : Bool) {q : Idx N M} (hq : N ≤ (q : ℕ)) :
    (some (b, q) : IdxO N M) ∈ Se odd := by
  refine mem_Se.mpr ⟨(mem_Sall_iff odd _).mpr (fun _ => Option.some_ne_none _), ?_⟩
  cases b
  · rw [dO_f, ite_neg' (by omega)]
  · rw [dO_t, ite_neg' (by omega)]

/-! ### The slopes -/

theorem slope_gl (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ))
    {j : IdxO N M} (hne : j ≠ some (false, p)) :
    ∑ a ∈ (Sd : Finset (IdxO N M)), sgp K a * hatv (betPQ K p q) a
        * ((hatv lam a - (if a = some (false, p) then 1 else 0))
          - (hatv lam a - (if a = j then 1 else 0))) = 1 := by
  rw [Finset.sum_eq_single (some (false, p))]
  · rw [sgp_Sd (fp_mem_Sd hp), hatv_bet_fp hp hq, ite_pos' rfl, ite_neg' (Ne.symm hne)]
    ring
  · intro a ha hane
    rw [hatv_bet_Sd hq ha hane, mul_zero, zero_mul]
  · intro h
    exact absurd (fp_mem_Sd hp) h

theorem slope_so (odd : Bool) (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) {i : IdxO N M} (hne : i ≠ some (true, q)) :
    ∑ a ∈ Se odd, sgp K a * hatv (betPQ K p q) a
        * ((hatv lam a + (if a = some (true, q) then 1 else 0)
            - (if barO a = some (true, q) then 1 else 0))
          - (hatv lam a + (if a = i then 1 else 0) - (if barO a = i then 1 else 0)))
      = -2 - 2 * (if i = some (false, q) then 1 else 0) := by
  classical
  have hsub : ({some (false, q), some (true, q)} : Finset (IdxO N M)) ⊆ Se odd := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact q_mem_Se odd false hq
    · rw [Finset.mem_singleton.mp ha]
      exact q_mem_Se odd true hq
  rw [← Finset.sum_subset hsub (fun a ha hna => by
    have h1 : a ≠ some (false, q) := fun e => hna (by rw [e]; exact Finset.mem_insert_self _ _)
    have h2 : a ≠ some (true, q) := fun e =>
      hna (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [hatv_bet_Se odd hp ha h1 h2, mul_zero, zero_mul])]
  have c1 : ¬ ((some (false, q) : IdxO N M) = some (true, q)) := by simp
  rw [Finset.sum_pair c1]
  rw [sgp_Se (q_mem_Se odd false hq), sgp_Se (q_mem_Se odd true hq), hatv_bet_fq hp hq,
    hatv_bet_tq hp hq]
  have b1 : barO (some (false, q) : IdxO N M) = some (true, q) := rfl
  have b2 : barO (some (true, q) : IdxO N M) = some (false, q) := rfl
  rw [b1, b2, ite_neg' c1, ite_pos' rfl, ite_neg' (Ne.symm hne)]
  by_cases hiq : i = some (false, q)
  · rw [ite_pos' hiq, ite_pos' hiq.symm]
    ring
  · rw [ite_neg' hiq, ite_neg' (Ne.symm hiq)]
    ring

/-! ### The factors along the line -/

theorem cgl_line (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ))
    {j : IdxO N M} (hne : j ≠ some (false, p)) (τ : K) :
    cgl (fun a => lam a + τ * betPQ K p q a) (some (false, p))
        - cgl (fun a => lam a + τ * betPQ K p q a) j
      = (cgl lam (some (false, p)) - cgl lam j) + τ * 2 := by
  have e : ∀ j' : IdxO N M, cgl (fun a => lam a + τ * betPQ K p q a) j'
      = Hval Sd (fun a => (hatv lam a - (if a = j' then 1 else 0))
          + τ * hatv (betPQ K p q) a) := by
    intro j'
    unfold cgl
    refine congrArg (Hval Sd) (funext fun a => ?_)
    rw [lim_hatv_add]
    ring
  rw [e, e, lim_Hval_sub, slope_gl lam hp hq hne, mul_one]
  rfl

theorem cso_line (odd : Bool) (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) {i : IdxO N M} (hne : i ≠ some (true, q)) (τ : K) :
    cso odd (fun a => lam a + τ * betPQ K p q a) (some (true, q))
        - cso odd (fun a => lam a + τ * betPQ K p q a) i
      = (cso odd lam (some (true, q)) - cso odd lam i)
        + τ * (2 * (-2 - 2 * (if i = some (false, q) then 1 else 0))) := by
  have e : ∀ i' : IdxO N M, cso odd (fun a => lam a + τ * betPQ K p q a) i'
      = Hval (Se odd) (fun a => (hatv lam a + (if a = i' then 1 else 0)
            - (if barO a = i' then 1 else 0)) + τ * hatv (betPQ K p q) a) := by
    intro i'
    unfold cso
    refine congrArg (Hval (Se odd)) (funext fun a => ?_)
    rw [lim_hatv_add]
    ring
  rw [e, e, lim_Hval_sub, slope_so odd lam hp hq hne]
  rfl

/-! ### The scalar vanishes at finitely many points of the line -/

theorem kap_eq (odd : Bool) (lam : Idx N M → K) (i₀ j₀ : IdxO N M) :
    kap odd lam i₀ j₀
      = (∏ j ∈ (Sd : Finset (IdxO N M)).filter
            (fun j => ((posV j₀ : Idx (DV N M) 0) : ℕ) < ((posV j : Idx (DV N M) 0) : ℕ)),
          (cgl lam j₀ - cgl lam j))
        * ∏ i ∈ (Se odd).filter
            (fun i => ((posV i : Idx (DV N M) 0) : ℕ) < ((posV i₀ : Idx (DV N M) 0) : ℕ)),
          (cso odd lam i₀ - cso odd lam i) := by
  unfold kap Pgl Pso
  rw [Polynomial.eval_prod, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- **The scalar of the candidate vanishes at finitely many points of the line `λ + τ β`.** -/
theorem kap_line_finite [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) :
    {τ : K | kap odd (fun a => lam a + τ * betPQ K p q a) (some (true, q)) (some (false, p))
      = 0}.Finite := by
  have h1 := lim_finite_zeros
    ((Sd : Finset (IdxO N M)).filter (fun j =>
      ((posV (some (false, p) : IdxO N M) : Idx (DV N M) 0) : ℕ)
        < ((posV j : Idx (DV N M) 0) : ℕ)))
    (fun j => cgl lam (some (false, p)) - cgl lam j) (fun _ => (2 : K))
    (fun _ _ => two_ne_zero)
  have h2 := lim_finite_zeros
    ((Se odd).filter (fun i =>
      ((posV i : Idx (DV N M) 0) : ℕ)
        < ((posV (some (true, q) : IdxO N M) : Idx (DV N M) 0) : ℕ)))
    (fun i => cso odd lam (some (true, q)) - cso odd lam i)
    (fun i => 2 * (-2 - 2 * (if i = some (false, q) then (1 : K) else 0)))
    (fun i _ => by split_ifs <;> norm_num)
  refine (h1.union h2).subset fun τ hτ => ?_
  rw [Set.mem_ofPred_eq, kap_eq, mul_eq_zero] at hτ
  rcases hτ with h | h
  · refine Or.inl ?_
    rw [Set.mem_ofPred_eq]
    refine (Finset.prod_congr rfl fun j hj => ?_).trans h
    have hlt := (Finset.mem_filter.mp hj).2
    exact (cgl_line lam hp hq (fun e => by rw [e] at hlt; exact lt_irrefl _ hlt) τ).symm
  · refine Or.inr ?_
    rw [Set.mem_ofPred_eq]
    refine (Finset.prod_congr rfl fun i hi => ?_).trans h
    have hlt := (Finset.mem_filter.mp hi).2
    exact (cso_line odd lam hp hq (fun e => by rw [e] at hlt; exact lt_irrefl _ hlt) τ).symm

end OddSingularVector
