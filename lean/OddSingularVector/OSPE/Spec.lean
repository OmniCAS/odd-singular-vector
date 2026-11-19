/-
The chain-sum vector of the Borel subalgebra (II) in the Verma module: its `ε`-degree, and the
equations it satisfies in the model.

* `FO_smul_mem_ZsE`, `chainE_mem_ZsE`: the vector `chainE λ i₀ e • v_λ⁺` has `ε`-degree `-1`.
* `ThFE_chainE_g0`: in the model, `chainE λ i₀ e · vac` is annihilated by every raising operator
  `F_{j,i}` with `dE j = dE i` (the positive part of `g_0`), for every weight `λ`.
-/
import OddSingularVector.OSPE.ChainFormula
import OddSingularVector.OSPE.Inj

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The `ε`-degree of the chain-sum vector -/

theorem FO_smul_mem_ZsE [CharZero K] (lam : Idx N M → K) {x y : IdxO N M} (hx : x ≠ none)
    (hy : y ≠ none) {d : ℤ} {w : VermaE lam} (hw : w ∈ ZsE lam d) :
    FO K false x y • w ∈ ZsE lam (dE x - dE y + d) := by
  rcases x with _ | ⟨_ | _, a⟩
  · exact absurd rfl hx
  all_goals rcases y with _ | ⟨_ | _, b⟩
  · exact absurd rfl hy
  · exact gen_ZsE lam (.T a b) hw
  · exact gen_ZsE lam (.P a b) hw
  · exact absurd rfl hy
  · exact gen_ZsE lam (.Q a b) hw
  · show (sigT K b a • gen K false (.T b a)) • w ∈ _
    rw [smul_assoc]
    refine Submodule.smul_mem _ _ ?_
    have h := gen_ZsE lam (.T b a) hw
    have e : gdegE (.T b a : Gen N M) = dE (some (true, a) : IdxO N M) - dE (some (true, b)) := by
      rw [gdegE_T, dE_t, dE_t]
      split_ifs <;> ring
    rwa [e] at h

theorem chainDownE_smul_mem_ZsE [CharZero K] (lam : Idx N M → K) :
    ∀ (l : List ℕ) (n : ℕ), n ∈ SeNE N M → (∀ x ∈ l, x ∈ SeNE N M) →
      ∀ {d : ℤ} {w : VermaE lam}, w ∈ ZsE lam d → (chainDownE K (n :: l) : UO K false N M) • w ∈ ZsE lam d
  | [], _, _, _, d, w, hw => by
    show (1 : UO K false N M) • w ∈ ZsE lam d
    rwa [one_smul]
  | x :: xs, n, hn, hl, d, w, hw => by
    have hx := hl x List.mem_cons_self
    show (FO K false (atE n) (atE x) * (chainDownE K (x :: xs) : UO K false N M)) • w ∈ _
    rw [mul_smul]
    have h1 := chainDownE_smul_mem_ZsE lam xs x hx (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      hw
    have h2 := FO_smul_mem_ZsE lam (SeE_ne_none (atE_mem_SeE hn)) (SeE_ne_none (atE_mem_SeE hx)) h1
    have e : dE (atE n : IdxO N M) - dE (atE x : IdxO N M) + d = d := by
      obtain ⟨b, a, h1', ha⟩ := mem_SeE.mp (atE_mem_SeE (N := N) (M := M) hn)
      obtain ⟨b', a', h2', ha'⟩ := mem_SeE.mp (atE_mem_SeE (N := N) (M := M) hx)
      rw [h1', h2']
      cases b <;> cases b' <;> simp [dE_f, dE_t, not_le.mpr ha, not_le.mpr ha']
    rwa [e] at h2

theorem chainUpO_smul_mem_ZsE [CharZero K] (lam : Idx N M → K) :
    ∀ (l : List (Idx N M)) (p : Idx N M), N ≤ (p : ℕ) → (∀ x ∈ l, N ≤ (x : ℕ)) →
      ∀ {d : ℤ} {w : VermaE lam}, w ∈ ZsE lam d → chainUpO K false (p :: l) • w ∈ ZsE lam d
  | [], _, _, _, d, w, hw => by
    show (1 : UO K false N M) • w ∈ ZsE lam d
    rwa [one_smul]
  | k :: ks, p, hp, hl, d, w, hw => by
    have hk := hl k List.mem_cons_self
    show (gen K false (.T k p) * chainUpO K false (k :: ks)) • w ∈ _
    rw [mul_smul]
    have h1 := chainUpO_smul_mem_ZsE lam ks k hk (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hw
    have h2 := gen_ZsE lam (.T k p) h1
    rwa [gdegE_T, ite_pos' hk, ite_pos' hp, sub_self, zero_add] at h2

/-- **The chain-sum vector has `ε`-degree `-1`.** -/
theorem chainE_mem_ZsE [CharZero K] (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {e : Idx N M} (he : N ≤ (e : ℕ)) :
    chainE lam i₀ e • hwvE lam ∈ ZsE lam (-1) := by
  classical
  unfold chainE
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun I hI => ?_
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun J hJ => ?_
  rw [smul_assoc]
  refine Submodule.smul_mem _ _ ?_
  rw [mul_smul, mul_smul]
  have hn₀ : posE i₀ ∈ SeNE N M := posE_mem_SeN hi
  have hIS : ∀ x ∈ I.sort (· ≥ ·), x ∈ SeNE N M := by
    intro x hx
    have h1 : x ∈ rowsE M (posE i₀) :=
      Finset.mem_powerset.mp hI ((Finset.mem_sort _).mp hx)
    rw [rowsE_eq hi] at h1
    exact (Finset.mem_filter.mp h1).1
  have hJS : ∀ x ∈ J.sort (· ≤ ·), N ≤ (x : ℕ) := by
    intro x hx
    have h1 : x ∈ colsE e := Finset.mem_powerset.mp hJ ((Finset.mem_sort _).mp hx)
    rw [colsE, Finset.mem_filter] at h1
    have := Fin.lt_def.mp h1.2
    omega
  have hlast : (atE ((I.sort (· ≥ ·)).getLastD (posE i₀)) : IdxO N M) ∈ (SeE : Finset (IdxO N M)) :=
    atE_mem_SeE (getLastD_indE (fun n => n ∈ SeNE N M) _ _ hn₀ hIS)
  have hlastJ : N ≤ (((J.sort (· ≤ ·)).getLastD e : Idx N M) : ℕ) :=
    getLastD_indE (fun k : Idx N M => N ≤ (k : ℕ)) _ _ he hJS
  have h0 := FO_smul_mem_ZsE lam (SeE_ne_none hlast)
    (Option.some_ne_none (false, (J.sort (· ≤ ·)).getLastD e)) (hwvE_mem_ZsE lam)
  have e1 : dE (atE ((I.sort (· ≥ ·)).getLastD (posE i₀)) : IdxO N M)
      - dE (some (false, (J.sort (· ≤ ·)).getLastD e)) + 0 = -1 := by
    obtain ⟨b, a, h1', ha⟩ := mem_SeE.mp hlast
    rw [h1', dE_f, ite_pos' hlastJ]
    cases b <;> simp [dE_f, dE_t, not_le.mpr ha]
  rw [e1] at h0
  exact chainDownE_smul_mem_ZsE lam _ _ hn₀ hIS
    (chainUpO_smul_mem_ZsE lam _ _ he hJS h0)

/-! ### The equations of `g_0` in the model -/

theorem mem_SeE_of_dE_zero {j : IdxO N M} (hj : j ∈ Sall false) (h : dE j = 0) :
    j ∈ (SeE : Finset (IdxO N M)) := by
  rcases j with _ | ⟨b, a⟩
  · exact absurd rfl ((mem_Sall_iff false _).mp hj rfl)
  · refine mem_SeE.mpr ⟨b, a, rfl, ?_⟩
    by_contra ha
    cases b <;> simp [dE_f, dE_t, not_lt.mp ha] at h

theorem mem_SdE_of_dE_one {j : IdxO N M} (h : dE j = 1) : j ∈ (SdE : Finset (IdxO N M)) := by
  rcases j with _ | ⟨_ | _, a⟩
  · simp [dE_n] at h
  · refine mem_SdE.mpr ⟨a, rfl, ?_⟩
    by_contra ha
    simp [dE_f, ha] at h
  · exfalso
    by_cases ha : N ≤ (a : ℕ) <;> simp [dE_t, ha] at h

theorem barO_mem_SdE_of_dE_neg {j : IdxO N M} (h : dE j = -1) :
    barO j ∈ (SdE : Finset (IdxO N M)) := by
  refine mem_SdE_of_dE_one ?_
  rw [dE_bar, h]
  rfl

/-- **The chain-sum vector is annihilated by the positive part of `g_0` in the model.** -/
theorem ThFE_chainE_g0 [CharZero K] (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {e : Idx N M} (he : N ≤ (e : ℕ)) {j i : IdxO N M}
    (hj : j ∈ Sall false) (hi' : i ∈ Sall false) (hlt : posE j < posE i) (hd : dE j = dE i) :
    ThFE lam j i (repE lam (chainE lam i₀ e) vac) = 0 := by
  have hjn : j ≠ none := (mem_Sall_iff false j).mp hj rfl
  have hin : i ≠ none := (mem_Sall_iff false i).mp hi' rfl
  have hup : ∀ a b, FM K (Matrix.single j i (1 : K)) a b ≠ 0 → posE a < posE b := by
    intro a b h
    rw [FM_single_apply] at h
    by_cases e1 : j = a ∧ i = b
    · obtain ⟨rfl, rfl⟩ := e1
      exact hlt
    · by_cases e2 : barO i = a ∧ barO j = b
      · obtain ⟨rfl, rfl⟩ := e2
        exact (posE_barO_lt hin hjn).mpr hlt
      · rw [ite_neg' e1, ite_neg' e2, mul_zero, add_zero] at h
        exact absurd rfl h
  have hent : ∀ a b, FM K (Matrix.single j i (1 : K)) a b ≠ 0 →
      (a = j ∧ b = i) ∨ (a = barO i ∧ b = barO j) := by
    intro a b h
    rw [FM_single_apply] at h
    by_cases e1 : j = a ∧ i = b
    · exact Or.inl ⟨e1.1.symm, e1.2.symm⟩
    · by_cases e2 : barO i = a ∧ barO j = b
      · exact Or.inr ⟨e2.1.symm, e2.2.symm⟩
      · rw [ite_neg' e1, ite_neg' e2, mul_zero, add_zero] at h
        exact absurd rfl h
  have hrange : dE j = 0 ∨ dE j = 1 ∨ dE j = -1 := by
    rcases j with _ | ⟨_ | _, a⟩
    · exact Or.inl rfl
    · by_cases ha : N ≤ (a : ℕ) <;> simp [dE_f, ha]
    · by_cases ha : N ≤ (a : ℕ) <;> simp [dE_t, ha]
  unfold ThFE
  rcases hrange with h0 | h1 | h1
  · -- the inner block
    have hjS := mem_SeE_of_dE_zero hj h0
    have hiS := mem_SeE_of_dE_zero hi' (hd ▸ h0)
    refine ThetaE_chainE_inner lam hi he (FM_single_parity j i) (starM_FM _) hup ?_
    intro a b h
    rcases hent a b h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hjS, hiS⟩
    · exact ⟨barO_mem_SeE hiS, barO_mem_SeE hjS⟩
  · -- the outer positions `(0, ε)`
    have hjS := mem_SdE_of_dE_one h1
    have hiS := mem_SdE_of_dE_one (hd ▸ h1)
    refine ThetaE_chainE_outer lam hi he (FM_single_parity j i) (starM_FM _) hup ?_ ?_
    · intro a b h
      rcases hent a b h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨not_mem_SeE_of_SdE hjS, not_mem_SeE_of_SdE hiS⟩
      · exact ⟨barO_not_mem_SeE_of_SdE hiS, barO_not_mem_SeE_of_SdE hjS⟩
    · intro a b h
      rcases hent a b h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact iff_of_true hjS hiS
      · exact iff_of_false (barO_not_mem_SdE hiS) (barO_not_mem_SdE hjS)
  · -- the outer positions `(1, ε)`
    have hjS := barO_mem_SdE_of_dE_neg h1
    have hiS := barO_mem_SdE_of_dE_neg (hd ▸ h1)
    have hj' : barO (barO j) = j := barO_barO j
    have hi'' : barO (barO i) = i := barO_barO i
    refine ThetaE_chainE_outer lam hi he (FM_single_parity j i) (starM_FM _) hup ?_ ?_
    · intro a b h
      rcases hent a b h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← hj', ← hi'']
        exact ⟨barO_not_mem_SeE_of_SdE hjS, barO_not_mem_SeE_of_SdE hiS⟩
      · exact ⟨not_mem_SeE_of_SdE hiS, not_mem_SeE_of_SdE hjS⟩
    · intro a b h
      rcases hent a b h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← hj', ← hi'']
        exact iff_of_false (barO_not_mem_SdE hjS) (barO_not_mem_SdE hiS)
      · exact iff_of_true hiS hjS

end OddSingularVector
