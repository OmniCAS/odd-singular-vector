/-
The last steps of the uniqueness argument, for the two series at once.

`TopData` collects what the eliminations give for a pair of weights `λ`, `μ`: the components of
top degree of a family vanish outside one odd generator `c₀`, the monomials of the component at
`c₀` involve only the "simple" variables and have a prescribed weight, and the exponents of such
monomials are determined by their weight. Then the top component of a non-zero family is a
monomial at `c₀` (`singFam_top_gen`), two families are proportional (`singFam_unique_gen`), and
so are two homomorphisms `M(λ - β) → M(λ)` (`hom_unique_of_singFam`).

These are the proofs of `OSP/UniqueB.lean`, with the data as hypotheses.
-/
import OddSingularVector.OSP.SingFam
import OddSingularVector.OSP.Weights

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-- What the eliminations give, for the weights `λ`, `μ`, an odd generator `c₀` and a set of
"simple" generators. -/
structure TopData (odd : Bool) (lam mu : Idx N M → K) (c₀ : LO odd N M)
    (Simple : Gen N M → Prop) : Prop where
  zero : ∀ p : LO odd N M → MvPolynomial (LE odd N M) K, IsSingFam odd lam mu p →
    ∀ k : ℕ, (∀ c, (p c).totalDegree ≤ k) → ∀ c : LO odd N M, c ≠ c₀ →
      MvPolynomial.homogeneousComponent k (p c) = 0
  supp : ∀ p : LO odd N M → MvPolynomial (LE odd N M) K, IsSingFam odd lam mu p →
    ∀ k : ℕ, (∀ c, (p c).totalDegree ≤ k) →
      ∀ e ∈ (MvPolynomial.homogeneousComponent k (p c₀)).support,
        (∀ g : LE odd N M, ¬ Simple g.1 → e g = 0) ∧
          ∀ a, wtE K odd e a = mu a - lam a - wtG K c₀.1 a
  uniq : ∀ e e' : LE odd N M →₀ ℕ, (∀ g : LE odd N M, ¬ Simple g.1 → e g = 0) →
    (∀ g : LE odd N M, ¬ Simple g.1 → e' g = 0) →
    (∀ a : Idx N M, wtE K odd e a = wtE K odd e' a) → e = e'

/-- **The top component of a non-zero family** is a monomial at `c₀`, whose exponent is
determined by the weight; its degree is the top degree of the family. -/
theorem singFam_top_gen [CharZero K] {odd : Bool} {lam mu : Idx N M → K} {c₀ : LO odd N M}
    {Simple : Gen N M → Prop} (D : TopData odd lam mu c₀ Simple)
    {p : LO odd N M → MvPolynomial (LE odd N M) K} (hs : IsSingFam odd lam mu p)
    (hp0 : p ≠ 0) :
    ∃ (e : LE odd N M →₀ ℕ) (s : K), s ≠ 0 ∧
      ((∀ g : LE odd N M, ¬ Simple g.1 → e g = 0) ∧
        ∀ a, wtE K odd e a = mu a - lam a - wtG K c₀.1 a) ∧
      (e.sum fun _ n => n) = dgF odd p ∧
      MvPolynomial.homogeneousComponent (dgF odd p) (p c₀)
        = MvPolynomial.monomial e s := by
  classical
  obtain ⟨c, hc⟩ := exists_hc_ne_zero odd p hp0
  have hcc : c = c₀ := by
    by_contra hne
    exact hc (D.zero p hs _ (le_dgF odd p) c hne)
  rw [hcc] at hc
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hc
  have hE := D.supp p hs _ (le_dgF odd p) e he
  have hsupp : ∀ e' ∈ (MvPolynomial.homogeneousComponent (dgF odd p)
      (p c₀)).support, e' = e := by
    intro e' he'
    have h1 := D.supp p hs _ (le_dgF odd p) e' he'
    exact D.uniq e' e h1.1 hE.1 (fun a => (h1.2 a).trans (hE.2 a).symm)
  refine ⟨e, (MvPolynomial.homogeneousComponent (dgF odd p) (p c₀)).coeff e,
    MvPolynomial.mem_support_iff.mp he, hE, ?_, ?_⟩
  · have hh := MvPolynomial.homogeneousComponent_isHomogeneous (dgF odd p) (p c₀)
    by_contra hne
    have hne' : e.degree ≠ dgF odd p := hne
    exact (MvPolynomial.mem_support_iff.mp he) (hh.coeff_eq_zero hne')
  · conv_lhs => rw [(MvPolynomial.homogeneousComponent (dgF odd p) (p c₀)).as_sum]
    rw [Finset.sum_eq_single e]
    · intro e' he' hne
      exact absurd (hsupp e' he') hne
    · intro h
      exact absurd he h

/-- **Two families are proportional.** -/
theorem singFam_unique_gen [CharZero K] {odd : Bool} {lam mu : Idx N M → K} {c₀ : LO odd N M}
    {Simple : Gen N M → Prop} (D : TopData odd lam mu c₀ Simple)
    {p p' : LO odd N M → MvPolynomial (LE odd N M) K} (hs : IsSingFam odd lam mu p)
    (hs' : IsSingFam odd lam mu p') (hp0 : p ≠ 0) : ∃ s : K, p' = fun c => s • p c := by
  classical
  by_cases hp0' : p' = 0
  · refine ⟨0, ?_⟩
    rw [hp0']
    funext c
    rw [zero_smul]
    rfl
  obtain ⟨e, s₁, hs₁, hE, hdeg, htop⟩ := singFam_top_gen D hs hp0
  obtain ⟨e', s₂, hs₂, hE', hdeg', htop'⟩ := singFam_top_gen D hs' hp0'
  have hee : e' = e :=
    D.uniq e' e hE'.1 hE.1 (fun a => (hE'.2 a).trans (hE.2 a).symm)
  rw [hee] at hdeg' htop'
  have hk : dgF odd p' = dgF odd p := by rw [← hdeg, ← hdeg']
  rw [hk] at htop'
  have hq0 : (fun c => s₁ • p' c + (-s₂) • p c) = (0 : LO odd N M → _) := by
    by_contra hqne
    have hsq : IsSingFam odd lam mu (fun c => s₁ • p' c + (-s₂) • p c) :=
      (hs'.smul s₁).add (hs.smul (-s₂))
    obtain ⟨e'', s₃, hs₃, hE'', hdeg'', htop''⟩ := singFam_top_gen D hsq hqne
    have he'' : e'' = e :=
      D.uniq e'' e hE''.1 hE.1 (fun a => (hE''.2 a).trans (hE.2 a).symm)
    have hkq : dgF odd (fun c => s₁ • p' c + (-s₂) • p c) = dgF odd p := by
      rw [← hdeg'', he'', hdeg]
    obtain ⟨c, hc⟩ := exists_hc_ne_zero odd _ hqne
    apply hc
    rw [hkq]
    show MvPolynomial.homogeneousComponent (dgF odd p) (s₁ • p' c + (-s₂) • p c) = 0
    rw [map_add, map_smul, map_smul]
    by_cases hcc : c = c₀
    · rw [hcc, htop, htop', MvPolynomial.smul_monomial, MvPolynomial.smul_monomial,
        ← map_add]
      have : s₁ • s₂ + -s₂ • s₁ = 0 := by
        rw [smul_eq_mul, smul_eq_mul]
        ring
      rw [this, map_zero]
    · rw [D.zero p hs _ (le_dgF odd p) c hcc,
        D.zero p' hs' _ (fun c => by rw [← hk]; exact le_dgF odd p' c) c hcc,
        smul_zero, smul_zero, add_zero]
  refine ⟨s₂ / s₁, ?_⟩
  funext c
  have h := congrFun hq0 c
  have h' : s₁ • p' c + (-s₂) • p c = 0 := h
  rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h'
  rw [div_eq_inv_mul, mul_smul, ← h', smul_smul, inv_mul_cancel₀ hs₁, one_smul]

/-! ### Homomorphisms -/

/-- If two families of weight `λ - β` annihilated by the positive part of `g_0` are always
proportional, so are two homomorphisms `M(λ - β) → M(λ)`. -/
theorem hom_unique_of_singFam [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ))
    (huq : ∀ P P' : LO odd N M → MvPolynomial (LE odd N M) K,
      IsSingFam odd lam (shiftPlus lam p q) P → IsSingFam odd lam (shiftPlus lam p q) P' →
      P ≠ 0 → ∃ s : K, P' = fun c => s • P c)
    (f g : VermaO odd (shiftPlus lam p q) →ₗ[UO K odd N M] VermaO odd lam) (hf : f ≠ 0) :
    ∃ c : K, ∀ x, g x = c • f x := by
  have prim : ∀ φ : VermaO odd (shiftPlus lam p q) →ₗ[UO K odd N M] VermaO odd lam,
      IsPrimitiveO K odd N M (φ (hwvO odd (shiftPlus lam p q))) ∧
        HasWeightO K odd (shiftPlus lam p q) (φ (hwvO odd (shiftPlus lam p q))) := by
    intro φ
    refine ⟨fun x hx => ?_, fun a => ?_⟩
    · rw [← map_smul, isPrimitiveO_hwvO odd _ x hx, map_zero]
    · rw [← map_smul, hasWeightO_hwvO odd _ a, map_smul]
  have hgen : ∀ x : VermaO odd (shiftPlus lam p q),
      ∃ a : UO K odd N M, x = a • hwvO odd (shiftPlus lam p q) := by
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨a, ?_⟩
    unfold hwvO
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  obtain ⟨Pf, hPf, hsf⟩ := singFam_of_primitive odd lam hp hq (prim f).1 (prim f).2
  obtain ⟨Pg, hPg, hsg⟩ := singFam_of_primitive odd lam hp hq (prim g).1 (prim g).2
  have hPf0 : Pf ≠ 0 := by
    intro h0
    apply hf
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, rfl⟩ := hgen x
    rw [map_smul, hPf, h0]
    simp
  obtain ⟨s, hs⟩ := huq Pf Pg hsf hsg hPf0
  have hgf : g (hwvO odd (shiftPlus lam p q))
      = ∑ c, s • ((gen K odd c.1 * Qu K odd (Pf c)) • hwvO odd lam) := by
    rw [hPg, hs]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, mul_smul_comm, smul_assoc]
  refine ⟨s, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := hgen x
  rw [map_smul, map_smul, hgf, hPf, ← Finset.smul_sum]
  exact smul_alg_comm s a _

end OddSingularVector
