/-
The exact set where the chain-sum vector vanishes.

* `singFam_eq_zero_of_mem_Fle`: a family annihilated by the positive part of `g_0` whose vector
  has a smaller degree than the vector of another such family of the same relative weight is zero
  (the top degree of a non-zero family is fixed by the weight).
* `chainO_smul_eq_zero_iff`: the chain-sum vector of the Verma module vanishes exactly when the
  Casimir candidate `wCas` does.
* `chainO_ne_zero_no_gap`: no gap before `i₀` (all `osp(2M+1|2N)`; `δ_s - ε_t` for
  `osp(2M|2N)`): the vector never vanishes.
* `wCas_eq_zero_iff_D`, `chainO_plus_eq_zero_iff_D`: `osp(2M|2N)` and `δ_s + ε_t`: the vector
  vanishes exactly on `l_t = 0`.
* `chainO_plus_unique`: where it does not vanish it spans the vectors of weight `λ - β`
  annihilated by `n⁺`.
-/
import OddSingularVector.OSP.ChainTop
import OddSingularVector.OSP.UniqueD
import OddSingularVector.OSP.UniqueB

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Degrees of the vectors of the families -/

theorem Wof_mem_Fle (odd : Bool) (lam : Idx N M → K)
    (P : LO odd N M → MvPolynomial (LE odd N M) K) :
    Wof odd lam P ∈ Fle K (DV N M) 0 ((dgF odd P : ℤ) + 1) := by
  unfold Wof
  refine Submodule.sum_mem _ fun c _ => ?_
  exact opLe_Theta lam _ _ _
    (Fle_mono (by exact_mod_cast le_dgF odd P c) (Qu_mem_Fle odd lam (P c)))

theorem Wof_zero (odd : Bool) (lam : Idx N M → K) :
    Wof odd lam (0 : LO odd N M → MvPolynomial (LE odd N M) K) = 0 := by
  unfold Wof
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Pi.zero_apply, map_zero, map_zero, LinearMap.zero_apply, map_zero]

/-- A family whose vector has degree at most `k` is zero, if another family of the same relative
weight has a vector of degree more than `k`. -/
theorem singFam_eq_zero_of_mem_Fle [CharZero K] {odd : Bool} {lam lam' mu mu' : Idx N M → K}
    {c₀ : LO odd N M} {Simple : Gen N M → Prop}
    (D : TopData odd lam mu c₀ Simple) (D' : TopData odd lam' mu' c₀ Simple)
    (hd : ∀ a, mu a - lam a = mu' a - lam' a)
    {P P' : LO odd N M → MvPolynomial (LE odd N M) K}
    (hs : IsSingFam odd lam mu P) (hs' : IsSingFam odd lam' mu' P') {k : ℕ}
    (hW : Wof odd lam P ∈ Fle K (DV N M) 0 (k : ℤ))
    (hW' : Wof odd lam' P' ∉ Fle K (DV N M) 0 (k : ℤ)) : P = 0 := by
  by_contra hP
  have hP' : P' ≠ 0 := by
    intro h0
    apply hW'
    rw [h0, Wof_zero]
    exact Submodule.zero_mem _
  obtain ⟨e, s, hs0, hE, hdeg, htop⟩ := singFam_top_gen D hs hP
  obtain ⟨e', s', hs0', hE', hdeg', htop'⟩ := singFam_top_gen D' hs' hP'
  have hee : e' = e := D.uniq e' e hE'.1 hE.1 (fun a => by rw [hE'.2 a, hE.2 a, hd a])
  have hk : dgF odd P' = dgF odd P := by rw [← hdeg, ← hdeg', hee]
  have hle : (k : ℤ) ≤ (dgF odd P : ℤ) := by
    by_contra hlt
    apply hW'
    refine Fle_mono ?_ (Wof_mem_Fle odd lam' P')
    rw [hk]
    omega
  have h0 := QuO_lead odd lam (dgF odd P) P (le_dgF odd P) (Fle_mono hle hW) c₀
  rw [htop, MvPolynomial.monomial_eq_zero] at h0
  exact hs0 h0

/-- The candidate is the vector of a family annihilated by the positive part of `g_0`. -/
theorem wCas_singFam [CharZero K] (odd : Bool) (lam mu : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ Se odd) {p : Idx N M} (hp : (p : ℕ) < N)
    (hmu : ∀ a : Idx N M, vv lam i₀ (some (false, p)) (some (false, a)) = mu a) :
    ∃ P : LO odd N M → MvPolynomial (LE odd N M) K,
      wCas odd lam i₀ (some (false, p)) = Wof odd lam P ∧ IsSingFam odd lam mu P := by
  have hj : (some (false, p) : IdxO N M) ∈ (Sd : Finset (IdxO N M)) := fp_mem_Sd hp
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
  exact ⟨P, hP, fun a => by rw [← hP]; exact hwt a,
    fun h => by rw [← hP]; exact wCas_sing odd lam hi hj h⟩

/-! ### The chain-sum vector and the candidate -/

/-- The chain-sum vector of the Verma module vanishes exactly when the candidate does. -/
theorem chainO_smul_eq_zero_iff [CharZero K] (odd : Bool) (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ Se odd) {p : Idx N M} (hp : (p : ℕ) < N) :
    chainO odd lam i₀ p • hwvO odd lam = 0 ↔ wCas odd lam i₀ (some (false, p)) = 0 := by
  have hc : ((4 : K) ^ (rowsO odd N M (posO i₀)).card * (2 : K) ^ (colsO p).card) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  constructor
  · intro h0
    have h1 := congrArg (vermaOToModel odd lam) h0
    rw [map_smul, vermaOToModel_hwvO, smul_toModelO, map_zero] at h1
    have h2 : repO odd lam (chainO odd lam i₀ p) vac = 0 :=
      (toModelO odd lam).injective (h1.trans (map_zero _).symm)
    rw [wCas_eq_chainO odd lam hi hp, h2, smul_zero]
  · intro h0
    rw [wCas_eq_chainO odd lam hi hp] at h0
    have h2 : repO odd lam (chainO odd lam i₀ p) vac = 0 :=
      (smul_eq_zero.mp h0).resolve_left hc
    refine inj_Zs odd lam (le_refl _) (chainO_mem_Zs odd lam hi hp) ?_
    rw [map_smul, vermaOToModel_hwvO, smul_toModelO, h2, map_zero]

theorem glE_sub (hN : 0 < N) {p : Idx N M} (hp : (p : ℕ) < N) :
    glE hN (N - 1 - (p : ℕ)) = p := by
  refine Fin.ext ?_
  rw [glE_val]
  omega

/-- **Without a gap before `i₀` the chain-sum vector never vanishes.** -/
theorem chainO_ne_zero_no_gap [CharZero K] (odd : Bool) (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ Se odd) {p : Idx N M} (hp : (p : ℕ) < N)
    (hB : ∀ k, N ≤ k → k ≤ posO i₀ → k ∈ SeN odd N M) :
    chainO odd lam i₀ p • hwvO odd lam ≠ 0 := by
  have hN : 0 < N := by omega
  intro h0
  have h1 := (chainO_smul_eq_zero_iff odd lam hi hp).mp h0
  have h2 : wCas odd lam i₀ (some (false, glE hN (N - 1 - (p : ℕ)))) = 0 := by
    rw [glE_sub hN hp]
    exact h1
  exact wCas_ne_zero_B odd lam hi hN (by omega) hB h2

/-- For `osp(2M+1|2N)` the chain-sum vector never vanishes. -/
theorem chainO_ne_zero_odd [CharZero K] (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ Se true) {p : Idx N M} (hp : (p : ℕ) < N) :
    chainO true lam i₀ p • hwvO true lam ≠ 0 :=
  chainO_ne_zero_no_gap true lam hi hp fun _ h1 h2 =>
    mem_SeN_iff.mpr ⟨h1, le_trans h2 (Se_pos_bounds hi).2, fun _ => rfl⟩

/-- For `β = δ_s - ε_t` the chain-sum vector never vanishes. -/
theorem chainO_minus_ne_zero [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) :
    chainO odd lam (some (false, q)) p • hwvO odd lam ≠ 0 := by
  have hql := q.isLt
  refine chainO_ne_zero_no_gap odd lam (q_mem_Se odd false hq) hp fun k h1 h2 => ?_
  have h2' : k ≤ (q : ℕ) := h2
  exact mem_SeN_iff.mpr ⟨h1, by omega, fun h => by omega⟩

/-! ### `osp(2M|2N)` and the roots `δ_s + ε_t` -/

variable (K) in
/-- The top term of the candidate for `osp(2M|2N)` and `β = δ_s + ε_t` (the statement of
`wCas_top_D`). -/
def TopD (hN : 0 < N) (m₀ : ℕ) (q : Idx N M) : Prop :=
  ∃ (c : K) (Y : Matrix (IdxO N M) (IdxO N M) K) (x₀ y₀ : IdxO N M)
    (Pt : MvPolynomial (BVar (DV N M) 0) K) (k : ℕ),
    c ≠ 0 ∧ pv ((posV x₀, posV y₀) : Var (DV N M) 0) = true ∧ Y x₀ y₀ = 1 ∧
    Pt.IsHomogeneous k ∧ Pt ≠ 0 ∧
    ∀ lam : Idx N M → K,
      wCas false lam (some (true, q)) (some (false, glE hN m₀))
        - (c * ellO false lam (some (true, q))) • ellM Y (ftm Pt 1)
          ∈ Fle K (DV N M) 0 (k : ℤ)

theorem ellO_one_ne_zero [CharZero K] (q : Idx N M) :
    ellO false (fun _ : Idx N M => (1 : K)) (some (true, q)) ≠ 0 := by
  have hql := q.isLt
  have e : ellO false (fun _ : Idx N M => (1 : K)) (some (true, q))
      = -(((N + M - (q : ℕ) : ℕ) : K)) := by
    show -((1 : K) + ((N : K) + (M : K) - 1 - ((q : ℕ) : K)
      + (if false = true then 1 / 2 else 0))) = _
    rw [ite_neg' Bool.false_ne_true, Nat.cast_sub (le_of_lt hql), Nat.cast_add]
    ring
  rw [e, neg_ne_zero]
  exact Nat.cast_ne_zero.mpr (by omega)

/-- **The candidate for `osp(2M|2N)` and `β = δ_s + ε_t` vanishes exactly on `l_t = 0`.** -/
theorem wCas_eq_zero_iff_D [CharZero K] (hN : 0 < N) {m₀ : ℕ} {q : Idx N M}
    (hq : N ≤ (q : ℕ)) (hD : TopD K hN m₀ q) (lam : Idx N M → K) :
    wCas false lam (some (true, q)) (some (false, glE hN m₀)) = 0
      ↔ ellO false lam (some (true, q)) = 0 := by
  obtain ⟨c, Y, x₀, y₀, Pt, k, hc, hodd, hY, hPt, hPt0, hall⟩ := hD
  have hi : (some (true, q) : IdxO N M) ∈ Se false := q_mem_Se false true hq
  have hp : ((glE hN m₀ : Idx N M) : ℕ) < N := glE_lt_N hN m₀
  have hne : ∀ lam' : Idx N M → K, ellO false lam' (some (true, q)) ≠ 0 →
      wCas false lam' (some (true, q)) (some (false, glE hN m₀)) ∉ Fle K (DV N M) 0 (k : ℤ) :=
    fun lam' h => not_mem_Fle_of_top (mul_ne_zero hc h) hodd hY hPt hPt0 (hall lam')
  constructor
  · intro h0
    by_contra hne'
    refine hne lam hne' ?_
    rw [h0]
    exact Submodule.zero_mem _
  · intro hz
    have hW : wCas false lam (some (true, q)) (some (false, glE hN m₀))
        ∈ Fle K (DV N M) 0 (k : ℤ) := by
      have h := hall lam
      rwa [hz, mul_zero, zero_smul, sub_zero] at h
    have hW' := hne (fun _ => (1 : K)) (ellO_one_ne_zero q)
    obtain ⟨P, hP, hsP⟩ := wCas_singFam false lam (shiftPlus lam (glE hN m₀) q) hi hp
      (fun a => vv_shift lam _ q a)
    obtain ⟨P', hP', hsP'⟩ := wCas_singFam false (fun _ : Idx N M => (1 : K))
      (shiftPlus (fun _ : Idx N M => (1 : K)) (glE hN m₀) q) hi hp (fun a => vv_shift _ _ q a)
    rw [hP] at hW ⊢
    rw [hP'] at hW'
    have hd : ∀ a, shiftPlus lam (glE hN m₀) q a - lam a
        = shiftPlus (fun _ : Idx N M => (1 : K)) (glE hN m₀) q a - 1 := by
      intro a
      unfold shiftPlus
      ring
    have hP0 : P = 0 := by
      by_cases hM2 : 2 ≤ M
      · exact singFam_eq_zero_of_mem_Fle (topData_D2 hN hM2 lam _)
          (topData_D2 hN hM2 (fun _ => (1 : K)) _) hd hsP hsP' hW hW'
      · have hql := q.isLt
        have hM1 : M = 1 := by omega
        subst hM1
        have hmu : ∀ (l : Idx N 1 → K) (n : Idx N 1), (n : ℕ) = N →
            shiftPlus l (glE hN m₀) q n - l n = -1 := by
          intro l n hn
          have hnp : ¬ n = glE hN m₀ := fun e => by
            rw [e] at hn
            omega
          have hnq : n = q := Fin.ext (by omega)
          unfold shiftPlus
          rw [ite_neg' hnp, ite_pos' hnq]
          ring
        exact singFam_eq_zero_of_mem_Fle (topData_D1 hN lam _ (hmu lam))
          (topData_D1 hN (fun _ => (1 : K)) _ (hmu _)) hd hsP hsP' hW hW'
    rw [hP0, Wof_zero]

/-- The chain-sum vector for `osp(2M|2N)` and `β = δ_s + ε_t` vanishes exactly when
`λ_q + (N + M - 1 - q) = 0`, that is `l_t = 0`. -/
theorem chainO_plus_eq_zero_iff_D [CharZero K] (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ))
    (hD : ∀ (hN : 0 < N) (m₀ : ℕ), m₀ < N → TopD K hN m₀ q) :
    chainO false lam (some (true, q)) p • hwvO false lam = 0
      ↔ lam q + ((N : K) + (M : K) - 1 - ((q : ℕ) : K)) = 0 := by
  have hN : 0 < N := by omega
  have hm : N - 1 - (p : ℕ) < N := by omega
  have h1 := wCas_eq_zero_iff_D hN hq (hD hN _ hm) lam
  rw [glE_sub hN hp] at h1
  rw [chainO_smul_eq_zero_iff false lam (q_mem_Se false true hq) hp, h1]
  show -(lam q + ((N : K) + (M : K) - 1 - ((q : ℕ) : K)
    + (if false = true then 1 / 2 else 0))) = 0 ↔ _
  rw [ite_neg' Bool.false_ne_true, add_zero, neg_eq_zero]

/-! ### The chain-sum vector spans -/

/-- **Where the chain-sum vector for `β = δ_s + ε_t` is not zero, every vector of weight `λ - β`
annihilated by `n⁺` is a multiple of it.** -/
theorem chainO_plus_unique [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) (hat : AtypicalPlus odd lam p q)
    (hne : chainO odd lam (some (true, q)) p • hwvO odd lam ≠ 0) (w : VermaO odd lam)
    (hw : IsPrimitiveO K odd N M w) (hwt : HasWeightO K odd (shiftPlus lam p q) w) :
    ∃ c : K, w = c • (chainO odd lam (some (true, q)) p • hwvO odd lam) := by
  obtain ⟨hWt, hPr⟩ := chainO_plus odd lam hp hq
  have e0 := vermaLiftO_hwvO odd (shiftPlus lam p q) _ (hPr hat) hWt
  have e1 := vermaLiftO_hwvO odd (shiftPlus lam p q) w hw hwt
  have hf : vermaLiftO odd (shiftPlus lam p q) _ (hPr hat) hWt ≠ 0 := by
    intro h
    rw [h, LinearMap.zero_apply] at e0
    exact hne e0.symm
  have key : ∃ c : K, ∀ x, vermaLiftO odd (shiftPlus lam p q) w hw hwt x
      = c • vermaLiftO odd (shiftPlus lam p q) _ (hPr hat) hWt x := by
    cases odd with
    | true => exact hom_unique_plus_B lam hp hq _ _ hf
    | false => exact hom_unique_plus_D lam hp hq _ _ hf
  obtain ⟨c, hc⟩ := key
  refine ⟨c, ?_⟩
  have h := hc (hwvO odd (shiftPlus lam p q))
  rw [e1, e0] at h
  exact h

end OddSingularVector
