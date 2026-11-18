/-
Uniqueness for `osp(2M+1|2N)` and the roots `δ_s + ε_t`: the space of homomorphisms
`M(λ - β) → M(λ)` has dimension at most one, for every weight `λ`.

Let `p` be a family of polynomials whose vector `Wof p` of the model has weight `λ - β` and is
annihilated by the positive part of `g_0` (`IsSingFam`), and let `k` be its top degree.

* Its components of degree `k` vanish except at the highest odd generator `ctop = T N (N-1)`
  (`hc_zero_of_ne_ctop`, from the eliminations of `Invariant.lean`).
* The component `P` at `ctop` is invariant, so it involves only the variables of the simple
  generators (`Gradient.lean`); it is a weight vector, so its monomials have a prescribed weight
  (`top_support`).
* The weights of the simple generators are linearly independent (`simple_exp_unique`), so `P` is a
  monomial `s · X^e` with `e` determined by the weight (`singFam_top`). In particular all the
  non-zero families have the same top degree.
* Two families are therefore proportional (`singFam_unique`), and so are two homomorphisms
  (`hom_unique_plus_B`).
-/
import OddSingularVector.OSP.SingFam
import OddSingularVector.OSP.Gradient

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The weights of the simple generators are independent -/

theorem wtG_T (a' b' a : Idx N M) :
    wtG K (.T a' b' : Gen N M) a = (if a' = a then 1 else 0) - (if b' = a then 1 else 0) := rfl

theorem wtG_Rm (a' a : Idx N M) :
    wtG K (.Rm a' : Gen N M) a = (if a' = a then -1 else 0) - 0 := rfl

theorem simpleB_cases {g : Gen N M} (h : IsSimpleB g) :
    (∃ a b : Idx N M, g = .T a b ∧ (a : ℕ) = (b : ℕ) + 1)
      ∨ (∃ a : Idx N M, g = .Rm a ∧ (a : ℕ) + 1 = N + M) := by
  cases g with
  | T a b => exact Or.inl ⟨a, b, rfl, h⟩
  | Rm a => exact Or.inr ⟨a, rfl, h⟩
  | P a b => exact h.elim
  | Q a b => exact h.elim
  | Rp a => exact h.elim

/-- Two exponent vectors supported on the simple generators and of the same weight are equal. -/
theorem simple_exp_unique [CharZero K] (e e' : LE true N M →₀ ℕ)
    (hs : ∀ g : LE true N M, ¬ IsSimpleB g.1 → e g = 0)
    (hs' : ∀ g : LE true N M, ¬ IsSimpleB g.1 → e' g = 0)
    (hw : ∀ a : Idx N M, wtE K true e a = wtE K true e' a) : e = e' := by
  classical
  set δ : LE true N M → K := fun g => (e g : K) - (e' g : K) with hδ
  have hδ' : ∀ g : LE true N M, δ g = (e g : K) - (e' g : K) := fun _ => rfl
  have hδs : ∀ g : LE true N M, ¬ IsSimpleB g.1 → δ g = 0 := by
    intro g hg
    rw [hδ' g, hs g hg, hs' g hg, sub_self]
  have heq : ∀ a : Idx N M, ∑ g : LE true N M, δ g * wtG K g.1 a = 0 := by
    intro a
    have h := hw a
    unfold wtE at h
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
    rw [← h]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hδ' g]
    ring
  -- the simple generators `T (b + 1) b`
  have hT : ∀ (n : ℕ) (g : LE true N M) (a' b' : Idx N M), g.1 = .T a' b' →
      (a' : ℕ) = (b' : ℕ) + 1 → (b' : ℕ) = n → δ g = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g a' b' hg hab hn
      have h := heq b'
      rw [Finset.sum_eq_single g] at h
      · rw [hg, wtG_T] at h
        have hne : ¬ a' = b' := fun e => by
          rw [e] at hab
          omega
        rw [ite_neg' hne, ite_pos' rfl] at h
        linear_combination -h
      · intro g' _ hg'
        by_cases hz : δ g' = 0
        · rw [hz, zero_mul]
        · have hsim : IsSimpleB g'.1 := by
            by_contra hns
            exact hz (hδs g' hns)
          rcases simpleB_cases hsim with ⟨a'', b'', hgen, hsim'⟩ | ⟨a'', hgen, hsim'⟩
          · rw [hgen, wtG_T]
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
                refine ih (b'' : ℕ) ?_ g' a'' b'' hgen hsim' rfl
                rw [← hn, ← h2, hsim']
                omega
              · rw [ite_neg' h2, ite_neg' h1, sub_zero, mul_zero]
          · rw [hgen, wtG_Rm]
            have h1 : ¬ a'' = b' := fun e => by
              have := a'.isLt
              rw [e] at hsim'
              omega
            rw [ite_neg' h1, sub_zero, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  -- the simple generator `Rm (N + M - 1)`
  have hR : ∀ (g : LE true N M) (a' : Idx N M), g.1 = .Rm a' → (a' : ℕ) + 1 = N + M →
      δ g = 0 := by
    intro g a' hg ha
    have h := heq a'
    rw [Finset.sum_eq_single g] at h
    · rw [hg, wtG_Rm, ite_pos' rfl] at h
      linear_combination -h
    · intro g' _ hg'
      by_cases hz : δ g' = 0
      · rw [hz, zero_mul]
      · exfalso
        have hsim : IsSimpleB g'.1 := by
          by_contra hns
          exact hz (hδs g' hns)
        rcases simpleB_cases hsim with ⟨a'', b'', hgen, hsim'⟩ | ⟨a'', hgen, hsim'⟩
        · exact hz (hT _ g' a'' b'' hgen hsim' rfl)
        · apply hg'
          apply Subtype.ext
          rw [hgen, hg]
          have ha' : a'' = a' := Fin.ext (by omega)
          rw [ha']
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hall : ∀ g : LE true N M, δ g = 0 := by
    intro g
    by_cases hsim : IsSimpleB g.1
    · rcases simpleB_cases hsim with ⟨a', b', hgen, hsim'⟩ | ⟨a', hgen, hsim'⟩
      · exact hT _ g a' b' hgen hsim' rfl
      · exact hR g a' hgen hsim'
    · exact hδs g hsim
  ext g
  have h := hall g
  rw [hδ' g] at h
  exact_mod_cast sub_eq_zero.mp h

/-! ### The highest odd generator -/

/-- The highest odd lowering generator `T N (N-1)`: the root vector of the simple odd root. -/
def ctop (hN : 0 < N) (hM : 0 < M) : LO true N M :=
  ⟨.T ⟨N, by omega⟩ ⟨N - 1, by omega⟩, ⟨Nat.sub_lt hN Nat.one_pos, le_refl N⟩⟩

theorem hc_zero_of_ne_ctop [CharZero K] (hN : 0 < N) (hM : 0 < M) {lam mu : Idx N M → K}
    {p : LO true N M → MvPolynomial (LE true N M) K} (hs : IsSingFam true lam mu p) (k : ℕ)
    (hp : ∀ c, (p c).totalDegree ≤ k) (c : LO true N M) (hc : c ≠ ctop hN hM) :
    MvPolynomial.homogeneousComponent k (p c) = 0 := by
  have hsym := hs.hsym k hp
  rcases c with ⟨g, hg⟩
  cases g with
  | T x a =>
    by_cases h : (a : ℕ) + 1 < N ∨ N < (x : ℕ)
    · exact P_zero_T (fun c => MvPolynomial.homogeneousComponent k (p c)) hsym x a hg h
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
  | Q a x => exact P_zero_Q (fun c => MvPolynomial.homogeneousComponent k (p c)) hsym a x hg
  | Rm a => exact P_zero_Rm (fun c => MvPolynomial.homogeneousComponent k (p c)) hsym hM a hg
  | P a b => exact hg.elim
  | Rp a => exact hg.elim

/-- The monomials of the top component at `ctop` involve only simple generators and have a
prescribed weight. -/
theorem top_support [CharZero K] (hN : 0 < N) (hM : 0 < M) {lam mu : Idx N M → K}
    {p : LO true N M → MvPolynomial (LE true N M) K} (hs : IsSingFam true lam mu p) (k : ℕ)
    (hp : ∀ c, (p c).totalDegree ≤ k) {e : LE true N M →₀ ℕ}
    (he : e ∈ (MvPolynomial.homogeneousComponent k (p (ctop hN hM))).support) :
    (∀ g : LE true N M, ¬ IsSimpleB g.1 → e g = 0) ∧
      ∀ a, wtE K true e a = mu a - lam a - wtG K (ctop hN hM).1 a := by
  classical
  have hinv : ∀ h : LE true N M, DE true (mat K true h.1)ᵀ
      (MvPolynomial.homogeneousComponent k (p (ctop hN hM))) = 0 := by
    intro h
    have h1 := hs.hsym k hp h (ctop hN hM)
    rw [Finset.sum_eq_single (ctop hN hM)] at h1
    · rwa [aE_transpose_self, zero_smul, add_zero] at h1
    · intro c' _ hne
      rw [hc_zero_of_ne_ctop hN hM hs k hp c' hne, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨fun g hg => support_of_pderiv_zero _ g (pderiv_eq_zero_of_invB _ hinv g hg) he,
    fun a => ?_⟩
  exact wtE_of_eigen true a (hs.hwt k hp a (ctop hN hM)) he

/-- **The top component of a non-zero family** is a monomial at `ctop`, whose exponent is
determined by the weight; its degree is the top degree of the family. -/
theorem singFam_top [CharZero K] (hN : 0 < N) (hM : 0 < M) {lam mu : Idx N M → K}
    {p : LO true N M → MvPolynomial (LE true N M) K} (hs : IsSingFam true lam mu p)
    (hp0 : p ≠ 0) :
    ∃ (e : LE true N M →₀ ℕ) (s : K), s ≠ 0 ∧
      ((∀ g : LE true N M, ¬ IsSimpleB g.1 → e g = 0) ∧
        ∀ a, wtE K true e a = mu a - lam a - wtG K (ctop hN hM).1 a) ∧
      (e.sum fun _ n => n) = dgF true p ∧
      MvPolynomial.homogeneousComponent (dgF true p) (p (ctop hN hM))
        = MvPolynomial.monomial e s := by
  classical
  obtain ⟨c, hc⟩ := exists_hc_ne_zero true p hp0
  have hcc : c = ctop hN hM := by
    by_contra hne
    exact hc (hc_zero_of_ne_ctop hN hM hs _ (le_dgF true p) c hne)
  rw [hcc] at hc
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hc
  have hE := top_support hN hM hs _ (le_dgF true p) he
  have hsupp : ∀ e' ∈ (MvPolynomial.homogeneousComponent (dgF true p)
      (p (ctop hN hM))).support, e' = e := by
    intro e' he'
    have h1 := top_support hN hM hs _ (le_dgF true p) he'
    exact simple_exp_unique e' e h1.1 hE.1 (fun a => (h1.2 a).trans (hE.2 a).symm)
  refine ⟨e, (MvPolynomial.homogeneousComponent (dgF true p) (p (ctop hN hM))).coeff e,
    MvPolynomial.mem_support_iff.mp he, hE, ?_, ?_⟩
  · have hh := MvPolynomial.homogeneousComponent_isHomogeneous (dgF true p) (p (ctop hN hM))
    by_contra hne
    have hne' : e.degree ≠ dgF true p := hne
    exact (MvPolynomial.mem_support_iff.mp he) (hh.coeff_eq_zero hne')
  · conv_lhs => rw [(MvPolynomial.homogeneousComponent (dgF true p) (p (ctop hN hM))).as_sum]
    rw [Finset.sum_eq_single e]
    · intro e' he' hne
      exact absurd (hsupp e' he') hne
    · intro h
      exact absurd he h

/-- **Two families are proportional.** -/
theorem singFam_unique [CharZero K] (hN : 0 < N) (hM : 0 < M) {lam mu : Idx N M → K}
    {p p' : LO true N M → MvPolynomial (LE true N M) K} (hs : IsSingFam true lam mu p)
    (hs' : IsSingFam true lam mu p') (hp0 : p ≠ 0) : ∃ s : K, p' = fun c => s • p c := by
  classical
  by_cases hp0' : p' = 0
  · refine ⟨0, ?_⟩
    rw [hp0']
    funext c
    rw [zero_smul]
    rfl
  obtain ⟨e, s₁, hs₁, hE, hdeg, htop⟩ := singFam_top hN hM hs hp0
  obtain ⟨e', s₂, hs₂, hE', hdeg', htop'⟩ := singFam_top hN hM hs' hp0'
  have hee : e' = e :=
    simple_exp_unique e' e hE'.1 hE.1 (fun a => (hE'.2 a).trans (hE.2 a).symm)
  rw [hee] at hdeg' htop'
  have hk : dgF true p' = dgF true p := by rw [← hdeg, ← hdeg']
  rw [hk] at htop'
  have hq0 : (fun c => s₁ • p' c + (-s₂) • p c) = (0 : LO true N M → _) := by
    by_contra hqne
    have hsq : IsSingFam true lam mu (fun c => s₁ • p' c + (-s₂) • p c) :=
      (hs'.smul s₁).add (hs.smul (-s₂))
    obtain ⟨e'', s₃, hs₃, hE'', hdeg'', htop''⟩ := singFam_top hN hM hsq hqne
    have he'' : e'' = e :=
      simple_exp_unique e'' e hE''.1 hE.1 (fun a => (hE''.2 a).trans (hE.2 a).symm)
    have hkq : dgF true (fun c => s₁ • p' c + (-s₂) • p c) = dgF true p := by
      rw [← hdeg'', he'', hdeg]
    obtain ⟨c, hc⟩ := exists_hc_ne_zero true _ hqne
    apply hc
    rw [hkq]
    show MvPolynomial.homogeneousComponent (dgF true p) (s₁ • p' c + (-s₂) • p c) = 0
    rw [map_add, map_smul, map_smul]
    by_cases hcc : c = ctop hN hM
    · rw [hcc, htop, htop', MvPolynomial.smul_monomial, MvPolynomial.smul_monomial,
        ← map_add]
      have : s₁ • s₂ + -s₂ • s₁ = 0 := by
        rw [smul_eq_mul, smul_eq_mul]
        ring
      rw [this, map_zero]
    · rw [hc_zero_of_ne_ctop hN hM hs _ (le_dgF true p) c hcc,
        hc_zero_of_ne_ctop hN hM hs' _ (fun c => by rw [← hk]; exact le_dgF true p' c) c hcc,
        smul_zero, smul_zero, add_zero]
  refine ⟨s₂ / s₁, ?_⟩
  funext c
  have h := congrFun hq0 c
  have h' : s₁ • p' c + (-s₂) • p c = 0 := h
  rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h'
  rw [div_eq_inv_mul, mul_smul, ← h', smul_smul, inv_mul_cancel₀ hs₁, one_smul]

/-! ### Homomorphisms -/

/-- **Uniqueness for `osp(2M+1|2N)` and `β = δ_s + ε_t`** (characteristic zero, every weight
`λ`): two homomorphisms `M(λ - β) → M(λ)` are proportional. -/
theorem hom_unique_plus_B [CharZero K] (lam : Idx N M → K) {p q : Idx N M} (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ))
    (f g : VermaO true (shiftPlus lam p q) →ₗ[UO K true N M] VermaO true lam) (hf : f ≠ 0) :
    ∃ c : K, ∀ x, g x = c • f x := by
  have hN : 0 < N := by omega
  have hM : 0 < M := by
    have := q.isLt
    omega
  have prim : ∀ φ : VermaO true (shiftPlus lam p q) →ₗ[UO K true N M] VermaO true lam,
      IsPrimitiveO K true N M (φ (hwvO true (shiftPlus lam p q))) ∧
        HasWeightO K true (shiftPlus lam p q) (φ (hwvO true (shiftPlus lam p q))) := by
    intro φ
    refine ⟨fun x hx => ?_, fun a => ?_⟩
    · rw [← map_smul, isPrimitiveO_hwvO true _ x hx, map_zero]
    · rw [← map_smul, hasWeightO_hwvO true _ a, map_smul]
  have hgen : ∀ x : VermaO true (shiftPlus lam p q),
      ∃ a : UO K true N M, x = a • hwvO true (shiftPlus lam p q) := by
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨a, ?_⟩
    unfold hwvO
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  obtain ⟨Pf, hPf, hsf⟩ := singFam_of_primitive true lam hp hq (prim f).1 (prim f).2
  obtain ⟨Pg, hPg, hsg⟩ := singFam_of_primitive true lam hp hq (prim g).1 (prim g).2
  have hPf0 : Pf ≠ 0 := by
    intro h0
    apply hf
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, rfl⟩ := hgen x
    rw [map_smul, hPf, h0]
    simp
  obtain ⟨s, hs⟩ := singFam_unique hN hM hsf hsg hPf0
  have hgf : g (hwvO true (shiftPlus lam p q))
      = ∑ c, s • ((gen K true c.1 * Qu K true (Pf c)) • hwvO true lam) := by
    rw [hPg, hs]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, mul_smul_comm, smul_assoc]
  refine ⟨s, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := hgen x
  rw [map_smul, map_smul, hgf, hPf, ← Finset.smul_sum]
  exact smul_alg_comm s a _

end OddSingularVector
