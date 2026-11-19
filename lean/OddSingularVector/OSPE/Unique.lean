/-
Uniqueness for the Borel subalgebra (II) of `osp(2M|2N)`: two primitive vectors of `ε`-degree `-1`
and of the same weight are proportional, for every weight `λ`.

This is `OSP/UniqueGen.lean` and `OSP/UniqueB.lean` for (II). Let `p` be a family of polynomials
whose vector `WofE p` of the model has weight `μ` and is annihilated by the positive part of `g_0`
(`IsSingFamE`), and let `k` be its top degree.

* Its components of degree `k` vanish except at the corner odd generator
  `cornerE = T 0 (N + M - 1)`, the root vector of the simple odd root `ε_M - δ_1` (its leading
  position is the first inner row `(0, 0) = δ_1` and the last outer column `(0, N + M - 1) = ε_M`;
  `hc_zero_of_ne_cornerE`, from the eliminations of `OSPE/Invariant.lean`).
* The component at the corner is invariant, so it involves only the variables of the simple
  generators `T (b + 1) b` and `Q (N - 1) (N - 1)` (`OSPE/Gradient.lean`); it is a weight vector,
  so its monomials have a prescribed weight (`top_supportE`).
* The weights of the simple generators are linearly independent (`simple_exp_uniqueE`), so the
  component is a monomial `s · X^e` with `e` determined by the weight (`singFamE_top_gen`).
* Two families are therefore proportional (`singFamE_unique`), and so are two primitive vectors of
  the same weight of `ε`-degree `-1` (`primitiveE_unique`). When `N = 0` or `M = 0` there is no odd
  lowering generator, and such a vector is `0`.
-/
import OddSingularVector.OSPE.Gradient

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The weights of the simple generators are independent -/

theorem wtG_TE (a' b' a : Idx N M) :
    wtG K (.T a' b' : Gen N M) a = (if a' = a then 1 else 0) - (if b' = a then 1 else 0) := rfl

theorem wtG_QE (a' b' a : Idx N M) :
    wtG K (.Q a' b' : Gen N M) a = (if a' = a then -1 else 0) - (if b' = a then 1 else 0) := rfl

theorem simpleE_cases {g : Gen N M} (h : IsSimpleE g) :
    (∃ a b : Idx N M, g = .T a b ∧ (a : ℕ) = (b : ℕ) + 1)
      ∨ (∃ a b : Idx N M, g = .Q a b ∧ (a : ℕ) + 1 = N ∧ (b : ℕ) + 1 = N) := by
  cases g with
  | T a b => exact Or.inl ⟨a, b, rfl, h⟩
  | Q a b => exact Or.inr ⟨a, b, rfl, h.1, h.2⟩
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

/-- Two exponent vectors supported on the simple generators of `g_0` and of the same weight are
equal. -/
theorem simple_exp_uniqueE [CharZero K] (e e' : LEE N M →₀ ℕ)
    (hs : ∀ g : LEE N M, ¬ IsSimpleE g.1 → e g = 0)
    (hs' : ∀ g : LEE N M, ¬ IsSimpleE g.1 → e' g = 0)
    (hw : ∀ a : Idx N M, wtEE K e a = wtEE K e' a) : e = e' := by
  classical
  set δ : LEE N M → K := fun g => (e g : K) - (e' g : K) with hδ
  have hδ' : ∀ g : LEE N M, δ g = (e g : K) - (e' g : K) := fun _ => rfl
  have hδs : ∀ g : LEE N M, ¬ IsSimpleE g.1 → δ g = 0 := by
    intro g hg
    rw [hδ' g, hs g hg, hs' g hg, sub_self]
  have heq : ∀ a : Idx N M, ∑ g : LEE N M, δ g * wtG K g.1 a = 0 := by
    intro a
    have h := hw a
    unfold wtEE at h
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
    rw [← h]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hδ' g]
    ring
  -- the simple generators `T (b + 1) b` (`b ≠ N - 1`)
  have hT : ∀ (n : ℕ) (g : LEE N M) (a' b' : Idx N M), g.1 = .T a' b' →
      (a' : ℕ) = (b' : ℕ) + 1 → (b' : ℕ) = n → δ g = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g a' b' hg hab hn
      have hb' : (b' : ℕ) + 1 ≠ N := by
        intro hbN
        have hLE : IsLEE (Gen.T a' b' : Gen N M) := hg ▸ g.2
        have h1 : (b' : ℕ) < N := by omega
        have h2 := hLE.2.mpr h1
        omega
      have h := heq b'
      rw [Finset.sum_eq_single g] at h
      · rw [hg, wtG_TE] at h
        have hne : ¬ a' = b' := fun e => by
          rw [e] at hab
          omega
        rw [ite_neg' hne, ite_pos' rfl] at h
        linear_combination -h
      · intro g' _ hg'
        by_cases hz : δ g' = 0
        · rw [hz, zero_mul]
        · have hsim : IsSimpleE g'.1 := by
            by_contra hns
            exact hz (hδs g' hns)
          rcases simpleE_cases hsim with ⟨a'', b'', hgen, hsim'⟩ | ⟨a'', b'', hgen, ha'', hb''⟩
          · rw [hgen, wtG_TE]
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
          · rw [hgen, wtG_QE]
            have h1 : ¬ a'' = b' := fun e => hb' (by rw [← e]; exact ha'')
            have h2 : ¬ b'' = b' := fun e => hb' (by rw [← e]; exact hb'')
            rw [ite_neg' h1, ite_neg' h2, sub_zero, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  -- the simple generator `Q (N - 1) (N - 1)`
  have hQ : ∀ (g : LEE N M) (a' b' : Idx N M), g.1 = .Q a' b' → (a' : ℕ) + 1 = N →
      (b' : ℕ) + 1 = N → δ g = 0 := by
    intro g a' b' hg ha hb
    have hab : b' = a' := Fin.ext (by omega)
    have h := heq a'
    rw [Finset.sum_eq_single g] at h
    · rw [hg, wtG_QE, ite_pos' rfl, ite_pos' hab] at h
      have h2 : (2 : K) * δ g = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    · intro g' _ hg'
      by_cases hz : δ g' = 0
      · rw [hz, zero_mul]
      · exfalso
        have hsim : IsSimpleE g'.1 := by
          by_contra hns
          exact hz (hδs g' hns)
        rcases simpleE_cases hsim with ⟨a'', b'', hgen, hsim'⟩ | ⟨a'', b'', hgen, ha'', hb''⟩
        · exact hz (hT _ g' a'' b'' hgen hsim' rfl)
        · apply hg'
          apply Subtype.ext
          rw [hgen, hg]
          have e1 : a'' = a' := Fin.ext (by omega)
          have e2 : b'' = b' := Fin.ext (by omega)
          rw [e1, e2]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hall : ∀ g : LEE N M, δ g = 0 := by
    intro g
    by_cases hsim : IsSimpleE g.1
    · rcases simpleE_cases hsim with ⟨a', b', hgen, hsim'⟩ | ⟨a', b', hgen, ha', hb'⟩
      · exact hT _ g a' b' hgen hsim' rfl
      · exact hQ g a' b' hgen ha' hb'
    · exact hδs g hsim
  ext g
  have h := hall g
  rw [hδ' g] at h
  exact_mod_cast sub_eq_zero.mp h

/-! ### The corner odd generator -/

/-- The corner odd lowering generator `T 0 (N + M - 1)`, the root vector of the simple odd root
`ε_M - δ_1`: its leading position is the first row `(0, 0) = δ_1` of the inner block and the last
column `(0, N + M - 1) = ε_M` of the outer block. -/
def cornerE (hN : 0 < N) (hM : 0 < M) : LOE N M :=
  ⟨.T ⟨0, by omega⟩ ⟨N + M - 1, by omega⟩, ⟨hN, by show N ≤ N + M - 1; omega⟩⟩

/-- The components of top degree of a family vanish away from the corner generator. -/
theorem hc_zero_of_ne_cornerE [CharZero K] (hN : 0 < N) (hM : 0 < M) {lam mu : Idx N M → K}
    {p : LOE N M → MvPolynomial (LEE N M) K} (hs : IsSingFamE lam mu p) (k : ℕ)
    (hp : ∀ c, (p c).totalDegree ≤ k) (c : LOE N M) (hc : c ≠ cornerE hN hM) :
    MvPolynomial.homogeneousComponent k (p c) = 0 := by
  have hsym := hs.hsym k hp
  rcases c with ⟨g, hg⟩
  cases g with
  | T a b =>
    have ha : (a : ℕ) < N := hg.1
    have hb : N ≤ (b : ℕ) := hg.2
    rw [← PhiME_lead (fun c => MvPolynomial.homogeneousComponent k (p c)) ⟨.T a b, hg⟩]
    show PhiME (fun c => MvPolynomial.homogeneousComponent k (p c))
      (some (false, a)) (some (false, b)) = 0
    by_cases hb' : (b : ℕ) + 1 < N + M
    · exact col_elimE (fun c => MvPolynomial.homogeneousComponent k (p c)) hsym
        (some (false, a)) (decide_eq_true ha) _ b rfl hb hb'
    · by_cases ha' : 0 < (a : ℕ)
      · exact row_elimE (fun c => MvPolynomial.homogeneousComponent k (p c)) hsym
          (some (false, b)) (decide_eq_false (not_lt.mpr hb)) _ (some (false, a))
          (decide_eq_true ha) (by rw [posE_false, ordE_lt_N a ha]; omega) rfl
      · exfalso
        apply hc
        apply Subtype.ext
        show (Gen.T a b : Gen N M) = Gen.T ⟨0, _⟩ ⟨N + M - 1, _⟩
        have hbl := b.isLt
        rw [Gen.T.injEq]
        exact ⟨Fin.ext (by show (a : ℕ) = 0; omega),
          Fin.ext (by show (b : ℕ) = N + M - 1; omega)⟩
  | Q a b =>
    have ha : (a : ℕ) < N := hg.1
    have hb : N ≤ (b : ℕ) := hg.2
    rw [← PhiME_lead (fun c => MvPolynomial.homogeneousComponent k (p c)) ⟨.Q a b, hg⟩]
    show PhiME (fun c => MvPolynomial.homogeneousComponent k (p c))
      (some (true, a)) (some (false, b)) = 0
    exact row_elimE (fun c => MvPolynomial.homogeneousComponent k (p c)) hsym
      (some (false, b)) (decide_eq_false (not_lt.mpr hb)) _ (some (true, a))
      (decide_eq_true ha) (by rw [posE_true, ordE_lt_N a ha]; omega) rfl
  | P a b => exact hg.elim
  | Rp a => exact hg.elim
  | Rm a => exact hg.elim

/-- The monomials of the top component at the corner involve only simple generators and have a
prescribed weight. -/
theorem top_supportE [CharZero K] (hN : 0 < N) (hM : 0 < M) {lam mu : Idx N M → K}
    {p : LOE N M → MvPolynomial (LEE N M) K} (hs : IsSingFamE lam mu p) (k : ℕ)
    (hp : ∀ c, (p c).totalDegree ≤ k) {e : LEE N M →₀ ℕ}
    (he : e ∈ (MvPolynomial.homogeneousComponent k (p (cornerE hN hM))).support) :
    (∀ g : LEE N M, ¬ IsSimpleE g.1 → e g = 0) ∧
      ∀ a, wtEE K e a = mu a - lam a - wtG K (cornerE hN hM).1 a := by
  classical
  have hinv : ∀ h : LEE N M, DEE (mat K false h.1)ᵀ
      (MvPolynomial.homogeneousComponent k (p (cornerE hN hM))) = 0 := by
    intro h
    have h1 := hs.hsym k hp h (cornerE hN hM)
    rw [Finset.sum_eq_single (cornerE hN hM)] at h1
    · rwa [aEE_transpose_self, zero_smul, add_zero] at h1
    · intro c' _ hne
      rw [hc_zero_of_ne_cornerE hN hM hs k hp c' hne, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨fun g hg => support_of_pderiv_zero _ g (pderiv_eq_zero_of_invE _ hinv g hg) he,
    fun a => ?_⟩
  exact wtEE_of_eigen a (hs.hwt k hp a (cornerE hN hM)) he

/-! ### The last steps -/

/-- What the eliminations give, for the weights `λ`, `μ`, an odd generator `c₀` and a set of
"simple" generators. -/
structure TopDataE (lam mu : Idx N M → K) (c₀ : LOE N M) (Simple : Gen N M → Prop) : Prop where
  zero : ∀ p : LOE N M → MvPolynomial (LEE N M) K, IsSingFamE lam mu p →
    ∀ k : ℕ, (∀ c, (p c).totalDegree ≤ k) → ∀ c : LOE N M, c ≠ c₀ →
      MvPolynomial.homogeneousComponent k (p c) = 0
  supp : ∀ p : LOE N M → MvPolynomial (LEE N M) K, IsSingFamE lam mu p →
    ∀ k : ℕ, (∀ c, (p c).totalDegree ≤ k) →
      ∀ e ∈ (MvPolynomial.homogeneousComponent k (p c₀)).support,
        (∀ g : LEE N M, ¬ Simple g.1 → e g = 0) ∧
          ∀ a, wtEE K e a = mu a - lam a - wtG K c₀.1 a
  uniq : ∀ e e' : LEE N M →₀ ℕ, (∀ g : LEE N M, ¬ Simple g.1 → e g = 0) →
    (∀ g : LEE N M, ¬ Simple g.1 → e' g = 0) →
    (∀ a : Idx N M, wtEE K e a = wtEE K e' a) → e = e'

/-- The data of the eliminations for (II), at the corner generator. -/
theorem topDataE [CharZero K] (hN : 0 < N) (hM : 0 < M) (lam mu : Idx N M → K) :
    TopDataE lam mu (cornerE hN hM) IsSimpleE where
  zero := fun _ hs k hp c hc => hc_zero_of_ne_cornerE hN hM hs k hp c hc
  supp := fun _ hs k hp _ he => top_supportE hN hM hs k hp he
  uniq := simple_exp_uniqueE

/-- **The top component of a non-zero family** is a monomial at `c₀`, whose exponent is
determined by the weight; its degree is the top degree of the family. -/
theorem singFamE_top_gen [CharZero K] {lam mu : Idx N M → K} {c₀ : LOE N M}
    {Simple : Gen N M → Prop} (D : TopDataE lam mu c₀ Simple)
    {p : LOE N M → MvPolynomial (LEE N M) K} (hs : IsSingFamE lam mu p)
    (hp0 : p ≠ 0) :
    ∃ (e : LEE N M →₀ ℕ) (s : K), s ≠ 0 ∧
      ((∀ g : LEE N M, ¬ Simple g.1 → e g = 0) ∧
        ∀ a, wtEE K e a = mu a - lam a - wtG K c₀.1 a) ∧
      (e.sum fun _ n => n) = dgFE p ∧
      MvPolynomial.homogeneousComponent (dgFE p) (p c₀)
        = MvPolynomial.monomial e s := by
  classical
  obtain ⟨c, hc⟩ := exists_hc_ne_zeroE p hp0
  have hcc : c = c₀ := by
    by_contra hne
    exact hc (D.zero p hs _ (le_dgFE p) c hne)
  rw [hcc] at hc
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hc
  have hE := D.supp p hs _ (le_dgFE p) e he
  have hsupp : ∀ e' ∈ (MvPolynomial.homogeneousComponent (dgFE p)
      (p c₀)).support, e' = e := by
    intro e' he'
    have h1 := D.supp p hs _ (le_dgFE p) e' he'
    exact D.uniq e' e h1.1 hE.1 (fun a => (h1.2 a).trans (hE.2 a).symm)
  refine ⟨e, (MvPolynomial.homogeneousComponent (dgFE p) (p c₀)).coeff e,
    MvPolynomial.mem_support_iff.mp he, hE, ?_, ?_⟩
  · have hh := MvPolynomial.homogeneousComponent_isHomogeneous (dgFE p) (p c₀)
    by_contra hne
    have hne' : e.degree ≠ dgFE p := hne
    exact (MvPolynomial.mem_support_iff.mp he) (hh.coeff_eq_zero hne')
  · conv_lhs => rw [(MvPolynomial.homogeneousComponent (dgFE p) (p c₀)).as_sum]
    rw [Finset.sum_eq_single e]
    · intro e' he' hne
      exact absurd (hsupp e' he') hne
    · intro h
      exact absurd he h

/-- **Two families are proportional**, given the data of the eliminations. -/
theorem singFamE_unique_gen [CharZero K] {lam mu : Idx N M → K} {c₀ : LOE N M}
    {Simple : Gen N M → Prop} (D : TopDataE lam mu c₀ Simple)
    {p p' : LOE N M → MvPolynomial (LEE N M) K} (hs : IsSingFamE lam mu p)
    (hs' : IsSingFamE lam mu p') (hp0 : p ≠ 0) : ∃ s : K, p' = fun c => s • p c := by
  classical
  by_cases hp0' : p' = 0
  · refine ⟨0, ?_⟩
    rw [hp0']
    funext c
    rw [zero_smul]
    rfl
  obtain ⟨e, s₁, hs₁, hE, hdeg, htop⟩ := singFamE_top_gen D hs hp0
  obtain ⟨e', s₂, hs₂, hE', hdeg', htop'⟩ := singFamE_top_gen D hs' hp0'
  have hee : e' = e :=
    D.uniq e' e hE'.1 hE.1 (fun a => (hE'.2 a).trans (hE.2 a).symm)
  rw [hee] at hdeg' htop'
  have hk : dgFE p' = dgFE p := by rw [← hdeg, ← hdeg']
  rw [hk] at htop'
  have hq0 : (fun c => s₁ • p' c + (-s₂) • p c) = (0 : LOE N M → _) := by
    by_contra hqne
    have hsq : IsSingFamE lam mu (fun c => s₁ • p' c + (-s₂) • p c) :=
      (hs'.smul s₁).add (hs.smul (-s₂))
    obtain ⟨e'', s₃, hs₃, hE'', hdeg'', htop''⟩ := singFamE_top_gen D hsq hqne
    have he'' : e'' = e :=
      D.uniq e'' e hE''.1 hE.1 (fun a => (hE''.2 a).trans (hE.2 a).symm)
    have hkq : dgFE (fun c => s₁ • p' c + (-s₂) • p c) = dgFE p := by
      rw [← hdeg'', he'', hdeg]
    obtain ⟨c, hc⟩ := exists_hc_ne_zeroE _ hqne
    apply hc
    rw [hkq]
    show MvPolynomial.homogeneousComponent (dgFE p) (s₁ • p' c + (-s₂) • p c) = 0
    rw [map_add, map_smul, map_smul]
    by_cases hcc : c = c₀
    · rw [hcc, htop, htop', MvPolynomial.smul_monomial, MvPolynomial.smul_monomial,
        ← map_add]
      have : s₁ • s₂ + -s₂ • s₁ = 0 := by
        rw [smul_eq_mul, smul_eq_mul]
        ring
      rw [this, map_zero]
    · rw [D.zero p hs _ (le_dgFE p) c hcc,
        D.zero p' hs' _ (fun c => by rw [← hk]; exact le_dgFE p' c) c hcc,
        smul_zero, smul_zero, add_zero]
  refine ⟨s₂ / s₁, ?_⟩
  funext c
  have h := congrFun hq0 c
  have h' : s₁ • p' c + (-s₂) • p c = 0 := h
  rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h'
  rw [div_eq_inv_mul, mul_smul, ← h', smul_smul, inv_mul_cancel₀ hs₁, one_smul]

/-- **Two families of the same weight are proportional**, for every `λ` and `μ`. -/
theorem singFamE_unique [CharZero K] (hN : 0 < N) (hM : 0 < M) {lam mu : Idx N M → K}
    {p p' : LOE N M → MvPolynomial (LEE N M) K} (hs : IsSingFamE lam mu p)
    (hs' : IsSingFamE lam mu p') (hp0 : p ≠ 0) : ∃ s : K, p' = fun c => s • p c :=
  singFamE_unique_gen (topDataE hN hM lam mu) hs hs' hp0

/-! ### Primitive vectors -/

/-- An odd lowering generator exists only if `N > 0` and `M > 0`. -/
theorem IsLOE.pos_NM {g : Gen N M} (h : IsLOE g) : 0 < N ∧ 0 < M := by
  cases g with
  | T a b =>
    have := b.isLt
    exact ⟨by have := h.1; omega, by have := h.2; omega⟩
  | Q a b =>
    have := b.isLt
    exact ⟨by have := h.1; omega, by have := h.2; omega⟩
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

/-- Two primitive vectors of `ε`-degree `-1` and of the same weight are proportional. -/
theorem primitiveE_unique [CharZero K] (lam mu : Idx N M → K)
    (hmu : lamDE mu = lamDE lam - 1) {x y : VermaE lam}
    (hx : IsPrimitiveE K N M x) (hxw : HasWeightO K false mu x)
    (hy : IsPrimitiveE K N M y) (hyw : HasWeightO K false mu y) (hy0 : y ≠ 0) :
    ∃ s : K, x = s • y := by
  obtain ⟨Px, hPx, hsx⟩ := singFamE_of_primitive lam mu hmu hx hxw
  obtain ⟨Py, hPy, hsy⟩ := singFamE_of_primitive lam mu hmu hy hyw
  have hPy0 : Py ≠ 0 := by
    intro h0
    apply hy0
    rw [hPy, h0]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Pi.zero_apply, map_zero, mul_zero, zero_smul]
  by_cases hNM : 0 < N ∧ 0 < M
  · obtain ⟨s, hs⟩ := singFamE_unique hNM.1 hNM.2 hsy hsx hPy0
    refine ⟨s, ?_⟩
    rw [hPx, hs, hPy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, mul_smul_comm, smul_assoc]
  · -- there is no odd lowering generator
    exfalso
    apply hPy0
    funext c
    exact absurd c.2.pos_NM hNM

end OddSingularVector
