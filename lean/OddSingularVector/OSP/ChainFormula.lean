/-
The chain-sum formula for the odd singular vectors of `osp`.

* `wCas_eq_chainO`: the Casimir candidate `wCas` of `Exist.lean` is a non-zero constant times the
  action on the vacuum of the chain-sum element `chainO` of `Defs/OSPChain.lean`.
* `lemmaA_gen`: Lemma A for a family of any weight `μ` with the same Casimir scalar as `λ`.
* `chainO_mem_Zs`: the vector `chainO • hwvO` of the Verma module has `δ`-degree `-1`.
* `chainO_spec`: it has the weight `μ = λ - β`, and it is annihilated by the positive generators
  when the Casimir scalars of `λ` and `μ` agree.
* `chainO_ne_zero`: it is not zero when none of the scalars `A`, `B` vanishes.
* `chainO_plus`, `chainO_minus`, `chainO_zero`: the three kinds of roots `δ_s + ε_t`, `δ_s - ε_t`,
  `δ_s`.
-/
import OddSingularVector.OSP.ChainModel
import OddSingularVector.OSP.ChainScalar

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The candidate and the chain-sum element -/

/-- **The Casimir candidate is a constant times the chain sum.** -/
theorem wCas_eq_chainO [CharZero K] (odd : Bool) (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ Se odd) {p : Idx N M} (hp : (p : ℕ) < N) :
    wCas odd lam i₀ (some (false, p))
      = ((4 : K) ^ (rowsO odd N M (posO i₀)).card * (2 : K) ^ (colsO p).card)
          • repO odd lam (chainO odd lam i₀ p) vac := by
  classical
  rw [wCas_eq_sum odd lam hi hp]
  unfold chainO
  rw [map_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [map_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_smul]
  have e1 : ∏ x ∈ rowsO odd N M (posO i₀) \ I, (cso odd lam i₀ - cso odd lam (atO x))
      = (4 : K) ^ (rowsO odd N M (posO i₀) \ I).card
        * ∏ x ∈ rowsO odd N M (posO i₀) \ I, (ellO odd lam i₀ - ellO odd lam (atO x)) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hx' : x ∈ rowsO odd N M (posO i₀) := (Finset.mem_sdiff.mp hx).1
    rw [rowsO_eq hi] at hx'
    exact cso_sub odd lam hi (atO_mem_Se (Finset.mem_filter.mp hx').1)
  have e2 : ∏ k ∈ colsO p \ J, (cgl lam (some (false, p)) - cgl lam (some (false, k)))
      = (2 : K) ^ (colsO p \ J).card
        * ∏ k ∈ colsO p \ J, (lam p - lam k + (((k : ℕ) : K) - ((p : ℕ) : K))) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k ∈ colsO p := (Finset.mem_sdiff.mp hk).1
    exact cgl_sub lam hp (Finset.mem_filter.mp hk').2.2
  have c1 := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hI)
  have c2 := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hJ)
  rw [e1, e2, ← c1, ← c2, pow_add, pow_add]
  unfold chainPairVec
  congr 1
  ring

/-! ### Lemma A for a general weight -/

/-- **Lemma A.** If the Casimir scalars of `λ` and `μ` agree, a vector of `δ`-degree `-1` and of
weight `μ` that is annihilated by the positive part of `g_0` is annihilated by all the positive
generators. -/
theorem lemmaA_gen [CharZero K] (odd : Bool) (lam mu : Idx N M → K)
    (P : LO odd N M → MvPolynomial (LE odd N M) K) (hs : IsSingFam odd lam mu P)
    (hH : Hval (Sall odd) (hatv lam) = Hval (Sall odd) (hatv mu))
    (e : Gen N M) (he : IsPos e) : Theta lam (mat K odd e) (Wof odd lam P) = 0 := by
  have key : ∀ j i : IdxO N M, (posV j : Idx (DV N M) 0) < posV i →
      (odd = false → j ≠ none ∧ i ≠ none) → ThF lam j i (Wof odd lam P) = 0 := by
    intro j i hlt hz
    have h5 := dO_anti hlt
    have hj : j ∈ Sall odd := (mem_Sall_iff odd j).mpr fun ho => (hz ho).1
    have hi : i ∈ Sall odd := (mem_Sall_iff odd i).mpr fun ho => (hz ho).2
    rcases (by omega : dO j = dO i ∨ dO j - dO i = 1 ∨ dO j - dO i = 2) with h6 | h6 | h6
    · exact ThF_deg_zero odd lam hs.sing hlt h6 hz
    · exact lemmaA_pos odd lam _ P hs hH j i hj hi h6
    · exact ThF_deg_two odd lam P j i hz h6
  cases e with
  | T a b =>
    rw [← FM_ff odd a b]
    exact key _ _ ((posV_lt_ff b a).mpr he)
      (fun _ => ⟨Option.some_ne_none _, Option.some_ne_none _⟩)
  | P a b =>
    rw [← FM_ft odd a b]
    exact key _ _ (posV_lt_tf b a) (fun _ => ⟨Option.some_ne_none _, Option.some_ne_none _⟩)
  | Rp a =>
    cases odd with
    | false =>
      have : mat K false (.Rp a : Gen N M) = 0 := rfl
      rw [this, map_zero, LinearMap.zero_apply]
    | true =>
      rw [← FM_fn a]
      exact key _ _ (posV_lt_nf a) (fun ho => Bool.noConfusion ho)
  | Q a b => exact he.elim
  | Rm a => exact he.elim

/-! ### The degree of the chain-sum vector -/

theorem dO_of_Se {odd : Bool} {i : IdxO N M} (hi : i ∈ Se odd) : dO i = 0 := (mem_Se.mp hi).2

/-- The elements `FO x y` shift the `δ`-degree by `dO x - dO y`. -/
theorem FO_smul_mem_Zs [CharZero K] (odd : Bool) (lam : Idx N M → K) (x y : IdxO N M) {d : ℤ}
    {z : VermaO odd lam} (hz : z ∈ Zs odd lam d) :
    FO K odd x y • z ∈ Zs odd lam (dO x - dO y + d) := by
  rcases x with _ | ⟨_ | _, a⟩ <;> rcases y with _ | ⟨_ | _, b⟩
  · show (0 : UO K odd N M) • z ∈ _
    rw [zero_smul]
    exact Submodule.zero_mem _
  · have e : dO (none : IdxO N M) - dO (some (false, b) : IdxO N M)
        = gdeg (.Rm b : Gen N M) := by
      rw [gdeg_Rm, dO_n, dO_f]
      split_ifs <;> omega
    show (-gen K odd (.Rm b)) • z ∈ _
    rw [neg_smul, e]
    exact Submodule.neg_mem _ (gen_Zs odd lam _ hz)
  · have e : dO (none : IdxO N M) - dO (some (true, b) : IdxO N M)
        = gdeg (.Rp b : Gen N M) := by
      show dO (none : IdxO N M) - dO (some (true, b) : IdxO N M)
        = dO (some (false, b) : IdxO N M) - dO (none : IdxO N M)
      rw [dO_n, dO_f, dO_t]
      split_ifs <;> omega
    show (rhoP K b • gen K odd (.Rp b)) • z ∈ _
    rw [smul_assoc, e]
    exact Submodule.smul_mem _ _ (gen_Zs odd lam _ hz)
  · exact gen_Zs odd lam (.Rp a) hz
  · exact gen_Zs odd lam (.T a b) hz
  · exact gen_Zs odd lam (.P a b) hz
  · exact gen_Zs odd lam (.Rm a) hz
  · exact gen_Zs odd lam (.Q a b) hz
  · have e : dO (some (true, a) : IdxO N M) - dO (some (true, b) : IdxO N M)
        = gdeg (.T b a : Gen N M) := by
      rw [gdeg_T, dO_t, dO_t]
      split_ifs <;> omega
    show (sigT K b a • gen K odd (.T b a)) • z ∈ _
    rw [smul_assoc, e]
    exact Submodule.smul_mem _ _ (gen_Zs odd lam _ hz)

theorem chainDownO_smul_mem_Zs [CharZero K] (odd : Bool) (lam : Idx N M → K) {d : ℤ}
    {z : VermaO odd lam} (hz : z ∈ Zs odd lam d) :
    ∀ (l : List ℕ) (n : ℕ), n ∈ SeN odd N M → (∀ x ∈ l, x ∈ SeN odd N M) →
      (chainDownO K odd (n :: l) : UO K odd N M) • z ∈ Zs odd lam d
  | [], n, _, _ => by
    show (1 : UO K odd N M) • z ∈ _
    rw [one_smul]
    exact hz
  | x :: xs, n, hn, hl => by
    have hx := hl x List.mem_cons_self
    have h1 := chainDownO_smul_mem_Zs odd lam hz xs x hx
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have h2 := FO_smul_mem_Zs odd lam (atO n) (atO x) h1
    rw [dO_of_Se (atO_mem_Se hn), dO_of_Se (atO_mem_Se hx), sub_self, zero_add] at h2
    show (FO K odd (atO n) (atO x) * chainDownO K odd (x :: xs)) • z ∈ _
    rw [mul_smul]
    exact h2

theorem chainUpO_smul_mem_Zs [CharZero K] (odd : Bool) (lam : Idx N M → K) {d : ℤ}
    {z : VermaO odd lam} (hz : z ∈ Zs odd lam d) :
    ∀ (l : List (Idx N M)) (p : Idx N M), (p : ℕ) < N → (∀ k ∈ l, (k : ℕ) < N) →
      (chainUpO K odd (p :: l) : UO K odd N M) • z ∈ Zs odd lam d
  | [], p, _, _ => by
    show (1 : UO K odd N M) • z ∈ _
    rw [one_smul]
    exact hz
  | k :: ks, p, hp, hl => by
    have hk := hl k List.mem_cons_self
    have h1 := chainUpO_smul_mem_Zs odd lam hz ks k hk
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have h2 := gen_Zs odd lam (.T k p) h1
    rw [gdeg_T, ite_pos' hk, ite_pos' hp, sub_self, zero_add] at h2
    show (gen K odd (.T k p) * chainUpO K odd (k :: ks)) • z ∈ _
    rw [mul_smul]
    exact h2

/-- The chain-sum vector has `δ`-degree `-1`. -/
theorem chainO_mem_Zs [CharZero K] (odd : Bool) (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ Se odd) {p : Idx N M} (hp : (p : ℕ) < N) :
    chainO odd lam i₀ p • hwvO odd lam ∈ Zs odd lam (-1) := by
  classical
  unfold chainO
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun I hI => ?_
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun J hJ => ?_
  have hn₀ : posO i₀ ∈ SeN odd N M := posO_mem_SeN hi
  have hIS : ∀ x ∈ I.sort (· ≥ ·), x ∈ SeN odd N M := by
    intro x hx
    have h1 : x ∈ rowsO odd N M (posO i₀) :=
      Finset.mem_powerset.mp hI ((Finset.mem_sort _).mp hx)
    rw [rowsO_eq hi] at h1
    exact (Finset.mem_filter.mp h1).1
  have hJS : ∀ k ∈ J.sort (· ≤ ·), (k : ℕ) < N := by
    intro k hk
    exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hJ ((Finset.mem_sort _).mp hk))).2.2
  have hlast : (atO ((I.sort (· ≥ ·)).getLastD (posO i₀)) : IdxO N M) ∈ Se odd :=
    atO_mem_Se (getLastD_ind (fun n => n ∈ SeN odd N M) _ _ hn₀ hIS)
  have hlastJ : (((J.sort (· ≤ ·)).getLastD p : Idx N M) : ℕ) < N :=
    getLastD_ind (fun k : Idx N M => (k : ℕ) < N) _ _ hp hJS
  have h0 := FO_smul_mem_Zs odd lam (atO ((I.sort (· ≥ ·)).getLastD (posO i₀)))
    (some (false, (J.sort (· ≤ ·)).getLastD p)) (hwvO_mem_Zs odd lam)
  rw [dO_of_Se hlast, dO_f, ite_pos' hlastJ] at h0
  have h1 := chainUpO_smul_mem_Zs odd lam h0 (J.sort (· ≤ ·)) p hp hJS
  have h2 := chainDownO_smul_mem_Zs odd lam h1 (I.sort (· ≥ ·)) (posO i₀) hn₀ hIS
  have e : (0 : ℤ) - 1 + 0 = -1 := by norm_num
  rw [e] at h2
  rw [smul_assoc]
  refine Submodule.smul_mem _ _ ?_
  rw [mul_smul, mul_smul]
  exact h2

/-! ### The chain-sum vector is primitive -/

/-- **The chain-sum vector** has the weight `μ` given by the diagonal scalars `vv`, and, if the
Casimir scalars of `λ` and `μ` agree, it is annihilated by all the positive generators. -/
theorem chainO_spec [CharZero K] (odd : Bool) (lam mu : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ Se odd) {p : Idx N M} (hp : (p : ℕ) < N)
    (hmu : ∀ a : Idx N M, vv lam i₀ (some (false, p)) (some (false, a)) = mu a) :
    HasWeightO K odd mu (chainO odd lam i₀ p • hwvO odd lam)
      ∧ (Hval (Sall odd) (hatv lam) = Hval (Sall odd) (hatv mu) →
          IsPrimitiveO K odd N M (chainO odd lam i₀ p • hwvO odd lam)) := by
  have hj : (some (false, p) : IdxO N M) ∈ (Sd : Finset (IdxO N M)) := fp_mem_Sd hp
  obtain ⟨y, hy⟩ : ∃ y : VermaO odd lam, y = chainO odd lam i₀ p • hwvO odd lam := ⟨_, rfl⟩
  rw [← hy]
  have hyZ : y ∈ Zs odd lam (-1) := by
    rw [hy]
    exact chainO_mem_Zs odd lam hi hp
  have hc : ((4 : K) ^ (rowsO odd N M (posO i₀)).card * (2 : K) ^ (colsO p).card) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hmodel : vermaOToModel odd lam y
      = toModelO odd lam (repO odd lam (chainO odd lam i₀ p) vac) := by
    rw [hy, map_smul, vermaOToModel_hwvO, smul_toModelO]
  have hW : repO odd lam (chainO odd lam i₀ p) vac
      = ((4 : K) ^ (rowsO odd N M (posO i₀)).card * (2 : K) ^ (colsO p).card)⁻¹
        • wCas odd lam i₀ (some (false, p)) := by
    rw [wCas_eq_chainO odd lam hi hp, smul_smul, inv_mul_cancel₀ hc, one_smul]
  obtain ⟨P, hP⟩ := wCas_eq_Wof odd lam hi hj
  have hwt : ∀ a : Idx N M, Theta lam (mat K odd (.T a a)) (wCas odd lam i₀ (some (false, p)))
      = mu a • wCas odd lam i₀ (some (false, p)) := by
    intro a
    have h := wCas_diag odd lam i₀ (some (false, p)) (some (false, a))
      ((mem_Sall_iff odd _).mpr (fun _ => Option.some_ne_none _))
      (by rw [dO_f]; split_ifs <;> simp)
    rw [hmu a] at h
    rw [← FM_ff odd a a]
    exact h
  have hs : IsSingFam odd lam mu P :=
    ⟨fun a => by rw [← hP]; exact hwt a, fun h => by rw [← hP]; exact wCas_sing odd lam hi hj h⟩
  constructor
  · intro a
    have hTW : Theta lam (mat K odd (.T a a)) (repO odd lam (chainO odd lam i₀ p) vac)
        = mu a • repO odd lam (chainO odd lam i₀ p) vac := by
      rw [hW, map_smul, hwt a, smul_comm]
    have h1 : gen K odd (.T a a) • y - algebraMap K (UO K odd N M) (mu a) • y
        ∈ Zs odd lam (-1) := by
      have h2 := gen_Zs odd lam (.T a a) hyZ
      rw [gdeg_Tdiag, zero_add] at h2
      refine Submodule.sub_mem _ h2 ?_
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ _ hyZ
    have h3 := inj_Zs odd lam (le_refl _) h1 (by
      rw [map_sub, map_smul, map_smul, hmodel, gen_smul_toModelO, algebraMap_smul, hTW,
        LinearEquiv.map_smul, sub_self])
    exact sub_eq_zero.mp h3
  · intro hH e he
    have hTe : Theta lam (mat K odd e) (repO odd lam (chainO odd lam i₀ p) vac) = 0 := by
      rw [hW, map_smul, hP, lemmaA_gen odd lam mu P hs hH e he, smul_zero]
    have h1 := gen_Zs odd lam e hyZ
    have hge := gdeg_pos he
    refine inj_Zs odd lam (by omega) h1 ?_
    rw [map_smul, hmodel, gen_smul_toModelO, hTe, map_zero]

/-- The chain-sum vector is not zero when none of the scalars `A`, `B` of the formula vanishes. -/
theorem chainO_ne_zero [CharZero K] (odd : Bool) (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ Se odd) {p : Idx N M} (hp : (p : ℕ) < N)
    (hA : ∀ n ∈ rowsO odd N M (posO i₀), ellO odd lam i₀ - ellO odd lam (atO n) ≠ 0)
    (hB : ∀ k ∈ colsO p, lam p - lam k + (((k : ℕ) : K) - ((p : ℕ) : K)) ≠ 0) :
    chainO odd lam i₀ p • hwvO odd lam ≠ 0 := by
  have hj : (some (false, p) : IdxO N M) ∈ (Sd : Finset (IdxO N M)) := fp_mem_Sd hp
  have hk : kap odd lam i₀ (some (false, p)) ≠ 0 := by
    unfold kap
    rw [Pgl_eq, Pso_eq odd lam hi, eval_prod_X_sub_C, eval_prod_X_sub_C]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k hk => ?_)
      (Finset.prod_ne_zero_iff.mpr fun n hn => ?_)
    · rw [cgl_sub lam hp (Finset.mem_filter.mp hk).2.2]
      exact mul_ne_zero (by norm_num) (hB k hk)
    · have hn' := hn
      rw [rowsO_eq hi] at hn'
      rw [cso_sub odd lam hi (atO_mem_Se (Finset.mem_filter.mp hn').1)]
      exact mul_ne_zero (by norm_num) (hA n hn)
  intro h0
  have h1 := congrArg (vermaOToModel odd lam) h0
  rw [map_smul, vermaOToModel_hwvO, smul_toModelO, map_zero] at h1
  have h2 : repO odd lam (chainO odd lam i₀ p) vac = 0 :=
    (toModelO odd lam).injective (h1.trans (map_zero _).symm)
  refine wCas_ne_zero odd lam hi hj hk ?_
  rw [wCas_eq_chainO odd lam hi hp, h2, smul_zero]

/-! ### The three kinds of roots -/

theorem vv_shift_minus (lam : Idx N M → K) (p q a : Idx N M) :
    vv lam (some (false, q)) (some (false, p)) (some (false, a)) = shift lam p q a := by
  unfold vv shift
  have b1 : barO (some (false, a) : IdxO N M) = some (true, a) := rfl
  have c1 : ¬ ((some (true, a) : IdxO N M) = some (false, q)) := by simp
  have c4 : ¬ ((some (true, a) : IdxO N M) = some (false, p)) := by simp
  have h3 : hatv lam (some (false, a) : IdxO N M) = lam a := rfl
  rw [b1, ite_neg' c1, ite_neg' c4, ite_some_eq, ite_some_eq, h3]
  ring

theorem vv_shift_zero (lam : Idx N M → K) (p a : Idx N M) :
    vv lam none (some (false, p)) (some (false, a)) = shiftZero lam p a := by
  unfold vv shiftZero
  have b1 : barO (some (false, a) : IdxO N M) = some (true, a) := rfl
  have c1 : ¬ ((some (false, a) : IdxO N M) = none) := by simp
  have c2 : ¬ ((some (true, a) : IdxO N M) = none) := by simp
  have c4 : ¬ ((some (true, a) : IdxO N M) = some (false, p)) := by simp
  have h3 : hatv lam (some (false, a) : IdxO N M) = lam a := rfl
  rw [b1, ite_neg' c1, ite_neg' c2, ite_neg' c4, ite_some_eq, h3]
  ring

/-- **The chain sum for `β = δ_s + ε_t`**: the weight, and the primitivity for a `β`-atypical
weight. -/
theorem chainO_plus [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) :
    HasWeightO K odd (shiftPlus lam p q) (chainO odd lam (some (true, q)) p • hwvO odd lam)
      ∧ (AtypicalPlus odd lam p q →
          IsPrimitiveO K odd N M (chainO odd lam (some (true, q)) p • hwvO odd lam)) := by
  obtain ⟨h1, h2⟩ := chainO_spec odd lam (shiftPlus lam p q) (q_mem_Se odd true hq) hp
    (fun a => vv_shift lam p q a)
  exact ⟨h1, fun hat => h2 (Hval_eq_of_atypical odd lam hp hq hat)⟩

/-- **The chain sum for `β = δ_s - ε_t`**. -/
theorem chainO_minus [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) :
    HasWeightO K odd (shift lam p q) (chainO odd lam (some (false, q)) p • hwvO odd lam)
      ∧ (Atypical lam p q →
          IsPrimitiveO K odd N M (chainO odd lam (some (false, q)) p • hwvO odd lam)) := by
  obtain ⟨h1, h2⟩ := chainO_spec odd lam (shift lam p q) (q_mem_Se odd false hq) hp
    (fun a => vv_shift_minus lam p q a)
  refine ⟨h1, fun hat => h2 ?_⟩
  have h := Hval_shift odd lam hp hq
  unfold Atypical at hat
  rw [hat, mul_zero] at h
  exact sub_eq_zero.mp h

theorem none_mem_Se_true : (none : IdxO N M) ∈ Se true :=
  mem_Se.mpr ⟨(mem_Sall_iff true _).mpr (fun h => absurd h (by decide)), rfl⟩

/-- **The chain sum for the non-isotropic root `β = δ_s` of `osp(2M+1|2N)`**. -/
theorem chainO_zero [CharZero K] (lam : Idx N M → K) {p : Idx N M} (hp : (p : ℕ) < N) :
    HasWeightO K true (shiftZero lam p) (chainO true lam none p • hwvO true lam)
      ∧ (AtypicalZero lam p →
          IsPrimitiveO K true N M (chainO true lam none p • hwvO true lam)) := by
  obtain ⟨h1, h2⟩ := chainO_spec true lam (shiftZero lam p) none_mem_Se_true hp
    (fun a => vv_shift_zero lam p a)
  refine ⟨h1, fun hat => h2 ?_⟩
  have h := Hval_shiftZero lam hp
  unfold AtypicalZero at hat
  rw [hat, mul_zero] at h
  exact sub_eq_zero.mp h

end OddSingularVector
