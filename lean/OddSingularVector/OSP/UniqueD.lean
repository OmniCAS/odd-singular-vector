/-
Uniqueness for `osp(2M|2N)` and the roots `δ_s + ε_t`: the space of homomorphisms
`M(λ - β) → M(λ)` has dimension at most one, for every weight `λ`.

The argument is the one of `OSP/UniqueB.lean`, with three changes.

* For `M ≥ 2` the rows are eliminated in `OSP/RowD.lean` (the generic element of `so(2M)` has no
  entry between the two middle positions) and the invariant polynomials are treated in
  `OSP/GradientD.lean`; the highest odd generator is again `T N (N-1)`.
* The simple generators are the `T (b+1) b` and `Q (L-1) L`, and their weights are linearly
  independent (`simple_exp_uniqueD`).
* For `M = 1` the algebra `so(2)` has no root vector. The symbol at `T N (N-1)` vanishes because
  of its weight, and the symbol sits at `Q (N-1) N` (`hc_zero_D1`).

The last steps are in `OSP/UniqueGen.lean`.
-/
import OddSingularVector.OSP.GradientD
import OddSingularVector.OSP.RowD
import OddSingularVector.OSP.UniqueGen

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The weights of the simple generators are independent -/

theorem wtG_TD (a' b' a : Idx N M) :
    wtG K (.T a' b' : Gen N M) a = (if a' = a then 1 else 0) - (if b' = a then 1 else 0) := rfl

theorem wtG_QD (a' b' a : Idx N M) :
    wtG K (.Q a' b' : Gen N M) a = (if a' = a then -1 else 0) - (if b' = a then 1 else 0) := rfl

theorem simpleD_cases {g : Gen N M} (h : IsSimpleD g) :
    (∃ a b : Idx N M, g = .T a b ∧ (a : ℕ) = (b : ℕ) + 1)
      ∨ (∃ a b : Idx N M, g = .Q a b ∧ (a : ℕ) + 2 = N + M ∧ (b : ℕ) + 1 = N + M) := by
  cases g with
  | T a b => exact Or.inl ⟨a, b, rfl, h⟩
  | Q a b => exact Or.inr ⟨a, b, rfl, h.1, h.2⟩
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

/-- Two exponent vectors supported on the simple generators and of the same weight are equal. -/
theorem simple_exp_uniqueD [CharZero K] (e e' : LE false N M →₀ ℕ)
    (hs : ∀ g : LE false N M, ¬ IsSimpleD g.1 → e g = 0)
    (hs' : ∀ g : LE false N M, ¬ IsSimpleD g.1 → e' g = 0)
    (hw : ∀ a : Idx N M, wtE K false e a = wtE K false e' a) : e = e' := by
  classical
  set δ : LE false N M → K := fun g => (e g : K) - (e' g : K) with hδ
  have hδ' : ∀ g : LE false N M, δ g = (e g : K) - (e' g : K) := fun _ => rfl
  have hδs : ∀ g : LE false N M, ¬ IsSimpleD g.1 → δ g = 0 := by
    intro g hg
    rw [hδ' g, hs g hg, hs' g hg, sub_self]
  have heq : ∀ a : Idx N M, ∑ g : LE false N M, δ g * wtG K g.1 a = 0 := by
    intro a
    have h := hw a
    unfold wtE at h
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
    rw [← h]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hδ' g]
    ring
  -- the simple generators `T (b + 1) b` away from the fork
  have hT : ∀ (n : ℕ) (g : LE false N M) (a' b' : Idx N M), g.1 = .T a' b' →
      (a' : ℕ) = (b' : ℕ) + 1 → (b' : ℕ) = n → ((a' : ℕ) < N ∨ (b' : ℕ) + 3 ≤ N + M) →
      δ g = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g a' b' hg hab hn hcond
      have h := heq b'
      rw [Finset.sum_eq_single g] at h
      · rw [hg, wtG_TD] at h
        have hne : ¬ a' = b' := fun e => by
          rw [e] at hab
          omega
        rw [ite_neg' hne, ite_pos' rfl] at h
        linear_combination -h
      · intro g' _ hg'
        by_cases hz : δ g' = 0
        · rw [hz, zero_mul]
        · have hsim : IsSimpleD g'.1 := by
            by_contra hns
            exact hz (hδs g' hns)
          rcases simpleD_cases hsim with ⟨a'', b'', hgen, hsim'⟩ | ⟨a'', b'', hgen, h1, h2⟩
          · rw [hgen, wtG_TD]
            by_cases h1 : b'' = b'
            · exfalso
              apply hg'
              apply Subtype.ext
              rw [hgen, hg]
              have ha : a'' = a' := Fin.ext (by rw [hsim', hab, h1])
              rw [ha, h1]
            · by_cases h2 : a'' = b'
              · exfalso
                apply hz
                refine ih (b'' : ℕ) ?_ g' a'' b'' hgen hsim' rfl ?_
                · rw [← hn, ← h2, hsim']
                  omega
                · have h3 : (a'' : ℕ) = b' := by rw [h2]
                  rcases hcond with hc | hc
                  · left
                    omega
                  · right
                    omega
              · rw [ite_neg' h2, ite_neg' h1, sub_zero, mul_zero]
          · rw [hgen, wtG_QD]
            have hQ := g'.2
            rw [hgen] at hQ
            have hQ1 : N ≤ (a'' : ℕ) := hQ.1
            have hb' := b'.isLt
            have c1 : ¬ a'' = b' := fun e => by
              have h3 : (a'' : ℕ) = b' := by rw [e]
              rcases hcond with hc | hc <;> omega
            have c2 : ¬ b'' = b' := fun e => by
              have h3 : (b'' : ℕ) = b' := by rw [e]
              rcases hcond with hc | hc <;> omega
            rw [ite_neg' c1, ite_neg' c2, sub_zero, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  -- the two generators at the fork
  have hfork : ∀ hM : 2 ≤ M, ∀ gT gQ : LE false N M, gT.1 = .T (lD hM) (l1D hM) →
      gQ.1 = .Q (l1D hM) (lD hM) → δ gT = 0 ∧ δ gQ = 0 := by
    intro hM gT gQ hgT hgQ
    have hTQ : gT ≠ gQ := fun e => by
      have := congrArg Subtype.val e
      rw [hgT, hgQ] at this
      cases this
    -- the equation at the last index
    have h1 := heq (lD hM)
    rw [Finset.sum_eq_add gT gQ hTQ] at h1
    rotate_left
    · intro g' _ hg'
      by_cases hz : δ g' = 0
      · rw [hz, zero_mul]
      · exfalso
        have hsim : IsSimpleD g'.1 := by
          by_contra hns
          exact hz (hδs g' hns)
        rcases simpleD_cases hsim with ⟨a'', b'', hgen, hsim'⟩ | ⟨a'', b'', hgen, h1', h2'⟩
        · by_cases hb : (b'' : ℕ) + 3 ≤ N + M
          · exact hz (hT _ g' a'' b'' hgen hsim' rfl (Or.inr hb))
          · by_cases ha : (a'' : ℕ) < N
            · exact hz (hT _ g' a'' b'' hgen hsim' rfl (Or.inl ha))
            · apply hg'.1
              apply Subtype.ext
              rw [hgen, hgT]
              have ha'' := a''.isLt
              have e1 : a'' = lD hM := Fin.ext (by rw [lD_val]; omega)
              have e2 : b'' = l1D hM := Fin.ext (by rw [l1D_val]; omega)
              rw [e1, e2]
        · apply hg'.2
          apply Subtype.ext
          rw [hgen, hgQ]
          have e1 : a'' = l1D hM := Fin.ext (by rw [l1D_val]; omega)
          have e2 : b'' = lD hM := Fin.ext (by rw [lD_val]; omega)
          rw [e1, e2]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro h
      exact absurd (Finset.mem_univ _) h
    have n1 : ¬ l1D hM = lD hM := fun e => by
      have := congrArg (fun t : Idx N M => (t : ℕ)) e
      simp only [l1D_val, lD_val] at this
      omega
    rw [hgT, hgQ, wtG_TD, wtG_QD, ite_pos' rfl, ite_neg' n1, ite_neg' n1] at h1
    -- the equation at the last index but one
    have h2 := heq (l1D hM)
    rw [Finset.sum_eq_add gT gQ hTQ] at h2
    rotate_left
    · intro g' _ hg'
      by_cases hz : δ g' = 0
      · rw [hz, zero_mul]
      · exfalso
        have hsim : IsSimpleD g'.1 := by
          by_contra hns
          exact hz (hδs g' hns)
        rcases simpleD_cases hsim with ⟨a'', b'', hgen, hsim'⟩ | ⟨a'', b'', hgen, h1', h2'⟩
        · by_cases hb : (b'' : ℕ) + 3 ≤ N + M
          · exact hz (hT _ g' a'' b'' hgen hsim' rfl (Or.inr hb))
          · by_cases ha : (a'' : ℕ) < N
            · exact hz (hT _ g' a'' b'' hgen hsim' rfl (Or.inl ha))
            · apply hg'.1
              apply Subtype.ext
              rw [hgen, hgT]
              have ha'' := a''.isLt
              have e1 : a'' = lD hM := Fin.ext (by rw [lD_val]; omega)
              have e2 : b'' = l1D hM := Fin.ext (by rw [l1D_val]; omega)
              rw [e1, e2]
        · apply hg'.2
          apply Subtype.ext
          rw [hgen, hgQ]
          have e1 : a'' = l1D hM := Fin.ext (by rw [l1D_val]; omega)
          have e2 : b'' = lD hM := Fin.ext (by rw [lD_val]; omega)
          rw [e1, e2]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro h
      exact absurd (Finset.mem_univ _) h
    have n2 : ¬ lD hM = l1D hM := fun e => n1 e.symm
    rw [hgT, hgQ, wtG_TD, wtG_QD, ite_neg' n2, ite_pos' rfl, ite_pos' rfl] at h2
    have hQ0 : (2 : K) * δ gQ = 0 := by linear_combination -h1 - h2
    have hQ0' : δ gQ = 0 := (mul_eq_zero.mp hQ0).resolve_left two_ne_zero
    refine ⟨?_, hQ0'⟩
    rw [hQ0'] at h1
    linear_combination h1
  have hall : ∀ g : LE false N M, δ g = 0 := by
    intro g
    by_cases hsim : IsSimpleD g.1
    · rcases simpleD_cases hsim with ⟨a', b', hgen, hsim'⟩ | ⟨a', b', hgen, h1, h2⟩
      · by_cases hb : (b' : ℕ) + 3 ≤ N + M
        · exact hT _ g a' b' hgen hsim' rfl (Or.inr hb)
        · by_cases ha : (a' : ℕ) < N
          · exact hT _ g a' b' hgen hsim' rfl (Or.inl ha)
          · -- the generator `T L (L - 1)`
            have hLE := g.2
            rw [hgen] at hLE
            have hb1 : N ≤ (b' : ℕ) := by
              by_contra hcon
              exact ha (hLE.2 (not_le.mp hcon))
            have ha' := a'.isLt
            have hM : 2 ≤ M := by omega
            have e1 : a' = lD hM := Fin.ext (by rw [lD_val]; omega)
            have e2 : b' = l1D hM := Fin.ext (by rw [l1D_val]; omega)
            have hQLE : IsLE false (.Q (l1D hM) (lD hM) : Gen N M) :=
              ⟨by rw [l1D_val]; omega, Fin.lt_def.mpr (by rw [l1D_val, lD_val]; omega)⟩
            exact (hfork hM g ⟨_, hQLE⟩ (by rw [hgen, e1, e2]) rfl).1
      · -- the generator `Q (L - 1) L`
        have hLE := g.2
        rw [hgen] at hLE
        have ha1 : N ≤ (a' : ℕ) := hLE.1
        have hM : 2 ≤ M := by omega
        have e1 : a' = l1D hM := Fin.ext (by rw [l1D_val]; omega)
        have e2 : b' = lD hM := Fin.ext (by rw [lD_val]; omega)
        have hTLE : IsLE false (.T (lD hM) (l1D hM) : Gen N M) :=
          ⟨Fin.lt_def.mpr (by rw [l1D_val, lD_val]; omega),
            fun h => by rw [l1D_val] at h; omega⟩
        exact (hfork hM ⟨_, hTLE⟩ g rfl (by rw [hgen, e1, e2])).2
    · exact hδs g hsim
  ext g
  have h := hall g
  rw [hδ' g] at h
  exact_mod_cast sub_eq_zero.mp h

/-! ### The top component of a family -/

/-- The monomials of the top component at `c₀` involve only simple generators and have a
prescribed weight, when the other top components vanish. -/
theorem top_support_D [CharZero K] {lam mu : Idx N M → K}
    {p : LO false N M → MvPolynomial (LE false N M) K} (hs : IsSingFam false lam mu p) (k : ℕ)
    (hp : ∀ c, (p c).totalDegree ≤ k) (c₀ : LO false N M)
    (hzero : ∀ c, c ≠ c₀ → MvPolynomial.homogeneousComponent k (p c) = 0)
    {e : LE false N M →₀ ℕ}
    (he : e ∈ (MvPolynomial.homogeneousComponent k (p c₀)).support) :
    (∀ g : LE false N M, ¬ IsSimpleD g.1 → e g = 0) ∧
      ∀ a, wtE K false e a = mu a - lam a - wtG K c₀.1 a := by
  classical
  have hinv : ∀ h : LE false N M, DE false (mat K false h.1)ᵀ
      (MvPolynomial.homogeneousComponent k (p c₀)) = 0 := by
    intro h
    have h1 := hs.hsym k hp h c₀
    rw [Finset.sum_eq_single c₀] at h1
    · rwa [aE_transpose_self, zero_smul, add_zero] at h1
    · intro c' _ hne
      rw [hzero c' hne, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨fun g hg => support_of_pderiv_zero _ g (pderiv_eq_zero_of_invD _ hinv g hg) he,
    fun a => ?_⟩
  exact wtE_of_eigen false a (hs.hwt k hp a c₀) he

/-! ### `M ≥ 2` -/

/-- The highest odd lowering generator `T N (N-1)`. -/
def ctopD (hN : 0 < N) (hM : 0 < M) : LO false N M :=
  ⟨.T ⟨N, by omega⟩ ⟨N - 1, by omega⟩, ⟨Nat.sub_lt hN Nat.one_pos, le_refl N⟩⟩

theorem hc_zero_D2 [CharZero K] (hN : 0 < N) (hM : 2 ≤ M) {lam mu : Idx N M → K}
    {p : LO false N M → MvPolynomial (LE false N M) K} (hs : IsSingFam false lam mu p) (k : ℕ)
    (hp : ∀ c, (p c).totalDegree ≤ k) (c : LO false N M) (hc : c ≠ ctopD hN (by omega)) :
    MvPolynomial.homogeneousComponent k (p c) = 0 := by
  have hsym := hs.hsym k hp
  rcases c with ⟨g, hg⟩
  cases g with
  | T x a =>
    by_cases h : (a : ℕ) + 1 < N ∨ N < (x : ℕ)
    · exact P_zero_TD hM (fun c => MvPolynomial.homogeneousComponent k (p c)) hsym x a hg h
    · exfalso
      apply hc
      have h1 : (a : ℕ) < N := hg.1
      have h2 : N ≤ (x : ℕ) := hg.2
      apply Subtype.ext
      show (Gen.T x a : Gen N M) = Gen.T ⟨N, _⟩ ⟨N - 1, _⟩
      rw [Gen.T.injEq]
      exact ⟨Fin.ext (by
        show (x : ℕ) = N
        omega), Fin.ext (by
        show (a : ℕ) = N - 1
        omega)⟩
  | Q a x => exact P_zero_QD hM (fun c => MvPolynomial.homogeneousComponent k (p c)) hsym a x hg
  | Rm a => exact Bool.noConfusion hg.1
  | P a b => exact hg.elim
  | Rp a => exact hg.elim

theorem topData_D2 [CharZero K] (hN : 0 < N) (hM : 2 ≤ M) (lam mu : Idx N M → K) :
    TopData false lam mu (ctopD hN (by omega)) IsSimpleD where
  zero := fun _ hs k hp c hc => hc_zero_D2 hN hM hs k hp c hc
  supp := fun _ hs k hp _ he =>
    top_support_D hs k hp _ (fun c hc => hc_zero_D2 hN hM hs k hp c hc) he
  uniq := simple_exp_uniqueD

/-! ### `M = 1` -/

/-- For `M = 1` the symbol sits at the generator `Q (N-1) N`. -/
def ctopD1 (hN : 0 < N) : LO false N 1 :=
  ⟨.Q ⟨N - 1, by omega⟩ ⟨N, by omega⟩, ⟨Nat.sub_lt hN Nat.one_pos, le_refl N⟩⟩

/-- For `M = 1` the even lowering generators of `g_0` have weight zero at the `ε`. -/
theorem wtG_LE_one (g : LE false N 1) (n : Idx N 1) (hn : (n : ℕ) = N) : wtG K g.1 n = 0 := by
  rcases g with ⟨g, hg⟩
  cases g with
  | T a' b' =>
    have h1 : b' < a' := hg.1
    have ha := a'.isLt
    have ha' : (a' : ℕ) < N := by
      by_contra hcon
      have hb : (b' : ℕ) < N := by
        have := Fin.lt_def.mp h1
        omega
      exact hcon (hg.2 hb)
    have hb' : (b' : ℕ) < N := lt_trans (Fin.lt_def.mp h1) ha'
    show wtG K (.T a' b' : Gen N 1) n = 0
    rw [wtG_TD, ite_neg' (fun e => by rw [e] at ha'; omega),
      ite_neg' (fun e => by rw [e] at hb'; omega), sub_zero]
  | Q a' b' =>
    exfalso
    have h1 : N ≤ (a' : ℕ) := hg.1
    have h2 := Fin.lt_def.mp hg.2
    have h3 := b'.isLt
    omega
  | Rm a' => exact Bool.noConfusion hg.1
  | P a' b' => exact hg.elim
  | Rp a' => exact hg.elim

theorem hc_zero_D1 [CharZero K] (hN : 0 < N) {lam mu : Idx N 1 → K}
    (hmu : ∀ n : Idx N 1, (n : ℕ) = N → mu n - lam n = -1)
    {p : LO false N 1 → MvPolynomial (LE false N 1) K} (hs : IsSingFam false lam mu p) (k : ℕ)
    (hp : ∀ c, (p c).totalDegree ≤ k) (c : LO false N 1) (hc : c ≠ ctopD1 hN) :
    MvPolynomial.homogeneousComponent k (p c) = 0 := by
  classical
  have hsym := hs.hsym k hp
  rcases c with ⟨g, hg⟩
  cases g with
  | T x a =>
    have h1 : (a : ℕ) < N := hg.1
    have h2 : N ≤ (x : ℕ) := hg.2
    have hx := x.isLt
    by_cases h : (a : ℕ) + 1 < N
    · have e := PhiM_lead false (fun c => MvPolynomial.homogeneousComponent k (p c))
        (⟨.T x a, hg⟩ : LO false N 1)
      have e' : PhiM false (fun c => MvPolynomial.homogeneousComponent k (p c))
          (some (false, x)) (some (false, a))
          = MvPolynomial.homogeneousComponent k (p ⟨.T x a, hg⟩) := e
      rw [← e']
      exact col_elim false _ hsym (some (false, x)) (decide_eq_false (not_lt.mpr h2)) _ a rfl h
    · -- by the weight at the index `N`
      rw [← MvPolynomial.support_eq_empty]
      by_contra hne
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hw := wtE_of_eigen false x (hs.hwt k hp x ⟨.T x a, hg⟩) he
      have h0 : wtE K false e x = 0 := by
        unfold wtE
        refine Finset.sum_eq_zero fun g _ => ?_
        rw [wtG_LE_one g x (by omega), mul_zero]
      have h3 : wtG K (Gen.T x a : Gen N 1) x = 1 := by
        rw [wtG_TD, ite_pos' rfl, ite_neg' (fun e => by rw [e] at h1; omega), sub_zero]
      have hw' : wtE K false e x = mu x - lam x - wtG K (Gen.T x a : Gen N 1) x := hw
      rw [h0, h3, hmu x (by omega)] at hw'
      norm_num at hw'
  | Q a x =>
    have h1 : (a : ℕ) < N := hg.1
    have h2 : N ≤ (x : ℕ) := hg.2
    have hx := x.isLt
    have ha : (a : ℕ) + 1 < N := by
      by_contra hcon
      apply hc
      apply Subtype.ext
      show (Gen.Q a x : Gen N 1) = Gen.Q ⟨N - 1, _⟩ ⟨N, _⟩
      rw [Gen.Q.injEq]
      exact ⟨Fin.ext (by
        show (a : ℕ) = N - 1
        omega), Fin.ext (by
        show (x : ℕ) = N
        omega)⟩
    have e := PhiM_lead false (fun c => MvPolynomial.homogeneousComponent k (p c))
      (⟨.Q a x, hg⟩ : LO false N 1)
    have e' : PhiM false (fun c => MvPolynomial.homogeneousComponent k (p c))
        (some (true, a)) (some (false, x))
        = MvPolynomial.homogeneousComponent k (p ⟨.Q a x, hg⟩) := e
    rw [← e']
    have hm := PhiM_mirror false (fun c => MvPolynomial.homogeneousComponent k (p c))
      (some (true, a) : IdxO N 1) (some (false, x))
    have hz : PhiM false (fun c => MvPolynomial.homogeneousComponent k (p c))
        (some (true, x)) (some (false, a)) = 0 :=
      col_elim false _ hsym (some (true, x)) (decide_eq_false (not_lt.mpr h2)) _ a rfl ha
    have hm' : PhiM false (fun c => MvPolynomial.homogeneousComponent k (p c))
        (some (true, x)) (some (false, a))
        = (-thO K (some (true, a) : IdxO N 1) (some (false, x)))
          • PhiM false (fun c => MvPolynomial.homogeneousComponent k (p c))
            (some (true, a)) (some (false, x)) := hm
    rw [hz] at hm'
    exact (smul_eq_zero.mp hm'.symm).resolve_left (neg_ne_zero.mpr (thO_ne_zero _ _))
  | Rm a => exact Bool.noConfusion hg.1
  | P a b => exact hg.elim
  | Rp a => exact hg.elim

theorem topData_D1 [CharZero K] (hN : 0 < N) (lam mu : Idx N 1 → K)
    (hmu : ∀ n : Idx N 1, (n : ℕ) = N → mu n - lam n = -1) :
    TopData false lam mu (ctopD1 hN) IsSimpleD where
  zero := fun _ hs k hp c hc => hc_zero_D1 hN hmu hs k hp c hc
  supp := fun _ hs k hp _ he =>
    top_support_D hs k hp _ (fun c hc => hc_zero_D1 hN hmu hs k hp c hc) he
  uniq := simple_exp_uniqueD

/-! ### Homomorphisms -/

/-- **Uniqueness for `osp(2M|2N)` and `β = δ_s + ε_t`** (characteristic zero, every weight
`λ`): two homomorphisms `M(λ - β) → M(λ)` are proportional. -/
theorem hom_unique_plus_D [CharZero K] (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ))
    (f g : VermaO false (shiftPlus lam p q) →ₗ[UO K false N M] VermaO false lam) (hf : f ≠ 0) :
    ∃ c : K, ∀ x, g x = c • f x := by
  have hN : 0 < N := by omega
  have hql := q.isLt
  by_cases hM2 : 2 ≤ M
  · exact hom_unique_of_singFam false lam hp hq
      (fun _ _ hs hs' hP => singFam_unique_gen (topData_D2 hN hM2 lam _) hs hs' hP) f g hf
  · have hM1 : M = 1 := by omega
    subst hM1
    refine hom_unique_of_singFam false lam hp hq
      (fun _ _ hs hs' hP => singFam_unique_gen (topData_D1 hN lam _ ?_) hs hs' hP) f g hf
    intro n hn
    have hnp : ¬ n = p := fun e => by rw [e] at hn; omega
    have hnq : n = q := Fin.ext (by omega)
    unfold shiftPlus
    rw [ite_neg' hnp, ite_pos' hnq]
    ring

end OddSingularVector
