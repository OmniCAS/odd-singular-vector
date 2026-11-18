/-
Existence of a vector annihilated by the positive part of `g_0`, for every weight.

* The candidate `wCas` of `OSP/Exist.lean` is the vector of a family (`wCas_eq_Wof`): the Casimir
  operators are the actions of elements of the enveloping algebra (`CasU`) that preserve the
  `δ`-degree.
* It has weight `λ - β` (`wCas_wt`), it is annihilated by the positive part of `g_0`
  (`wCas_sing`) and its degree is bounded independently of `λ` (`wCas_mem_Fle`).
* Along the line `λ + τ β` it is not zero outside finitely many points; the equations of a
  singular vector of weight `λ - β` are affine in `τ`, and the vectors of families of bounded
  degree form a finite-dimensional space that does not depend on `τ`. Hence there is a non-zero
  solution at `τ = 0` (`exists_singFam`).
* With `OSP/Reduce.lean`: for an atypical weight there is a non-zero homomorphism
  `M(λ - β) → M(λ)` (`hom_exists_plus`).
-/
import OddSingularVector.OSP.Line
import OddSingularVector.Model.Affine
import Mathlib.Algebra.CharZero.Infinite

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The Casimir operators as actions of elements of the enveloping algebra -/

variable (K) in
/-- An element of the enveloping algebra that acts as `Cas S`. -/
noncomputable def CasU (odd : Bool) (S : Finset (IdxO N M)) : UO K odd N M :=
  ∑ i ∈ S, ∑ j ∈ S, sgp K j • (UF K odd i j * UF K odd j i)

theorem repO_CasU [CharZero K] (odd : Bool) (lam : Idx N M → K) (S : Finset (IdxO N M))
    (hS : ∀ i ∈ S, odd = false → i ≠ none) : repO odd lam (CasU K odd S) = Cas lam S := by
  unfold CasU Cas
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul, map_mul, repO_UF odd lam i j (fun ho => ⟨hS i hi ho, hS j hj ho⟩),
    repO_UF odd lam j i (fun ho => ⟨hS j hj ho, hS i hi ho⟩)]

theorem CasU_smul_mem_Zs [CharZero K] (odd : Bool) (lam : Idx N M → K) (S : Finset (IdxO N M))
    {d : ℤ} {x : VermaO odd lam} (hx : x ∈ Zs odd lam d) : CasU K odd S • x ∈ Zs odd lam d := by
  unfold CasU
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [smul_assoc, mul_smul]
  refine Submodule.smul_mem _ _ ?_
  have h1 := UF_smul_mem_Zs odd lam i j (UF_smul_mem_Zs odd lam j i hx)
  have e : dO i - dO j + (dO j - dO i + d) = d := by ring
  rwa [e] at h1

theorem aeval_smul_mem {A V : Type*} [Ring A] [Algebra K A] [AddCommGroup V] [Module K V]
    [Module A V] [IsScalarTower K A V] (G : Submodule K V) {x : A} (h : ∀ u ∈ G, x • u ∈ G)
    (Q : Polynomial K) : ∀ u ∈ G, Polynomial.aeval x Q • u ∈ G := by
  have hpow : ∀ k : ℕ, ∀ u ∈ G, x ^ k • u ∈ G := by
    intro k
    induction k with
    | zero =>
      intro u hu
      rwa [pow_zero, one_smul]
    | succ k ih =>
      intro u hu
      rw [pow_succ, mul_smul]
      exact ih _ (h u hu)
  intro u hu
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_smul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_assoc]
  exact Submodule.smul_mem _ _ (hpow i u hu)

/-- **The candidate is the vector of a family.** -/
theorem wCas_eq_Wof [CharZero K] (odd : Bool) (lam : Idx N M → K) {i₀ j₀ : IdxO N M}
    (hi : i₀ ∈ Se odd) (hj : j₀ ∈ (Sd : Finset (IdxO N M))) :
    ∃ P : LO odd N M → MvPolynomial (LE odd N M) K, wCas odd lam i₀ j₀ = Wof odd lam P := by
  obtain ⟨z, hz⟩ : ∃ z : UO K odd N M, z
      = Polynomial.aeval (CasU K odd Sd) (Pgl lam ((posV j₀ : Idx (DV N M) 0) : ℕ))
        * (Polynomial.aeval (CasU K odd (Se odd))
            (Pso odd lam ((posV i₀ : Idx (DV N M) 0) : ℕ)) * UF K odd i₀ j₀) := ⟨_, rfl⟩
  have hrep : repO odd lam z vac = wCas odd lam i₀ j₀ := by
    rw [hz, map_mul, map_mul, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
      repO_CasU odd lam Sd (fun i hi' _ => Sd_ne_none hi'),
      repO_CasU odd lam (Se odd) (fun i hi' ho => Se_ne_none hi' ho),
      repO_UF odd lam i₀ j₀ (fun ho => ⟨Se_ne_none hi ho, Sd_ne_none hj⟩)]
    rfl
  have hmem : z • hwvO odd lam ∈ Zs odd lam (-1) := by
    rw [hz, mul_smul, mul_smul]
    refine aeval_smul_mem (Zs odd lam (-1))
      (fun u hu => CasU_smul_mem_Zs odd lam Sd hu) _ _ ?_
    refine aeval_smul_mem (Zs odd lam (-1))
      (fun u hu => CasU_smul_mem_Zs odd lam (Se odd) hu) _ _ ?_
    have h1 := UF_smul_mem_Zs odd lam i₀ j₀ (hwvO_mem_Zs odd lam)
    rwa [(mem_Se.mp hi).2, mem_Sd.mp hj, show ((0 : ℤ) - 1 + 0) = -1 by norm_num] at h1
  obtain ⟨P, hP⟩ := Zs_neg_one_form odd lam hmem
  refine ⟨P, ?_⟩
  have h1 := congrArg (vermaOToModel odd lam) hP
  rw [map_smul, vermaOToModel_hwvO, smul_toModelO, vermaOToModel_family, hrep] at h1
  exact (toModelO odd lam).injective h1

/-! ### The vector of a family does not depend on the highest weight -/

theorem repO_word_indep (odd : Bool) (lam lam' : Idx N M → K) (L : List (Gen N M))
    (hL : ∀ g ∈ L, LowM (mat K odd g)) :
    repO odd lam (gprod K odd L) = repO odd lam' (gprod K odd L) := by
  induction L with
  | nil => rw [gprod_nil, map_one, map_one]
  | cons g L ih =>
    rw [gprod_cons, map_mul, map_mul, repO_gen, repO_gen,
      Theta_low_indep lam lam' (hL g List.mem_cons_self),
      ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))]

theorem repO_Qu_indep (odd : Bool) (lam lam' : Idx N M → K)
    (p : MvPolynomial (LE odd N M) K) :
    repO odd lam (Qu K odd p) = repO odd lam' (Qu K odd p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [mono_smul, map_smul, map_smul, map_smul, Qu_monomial,
      repO_word_indep odd lam lam' _ (fun g hg => (cword_mem odd e g hg).low)]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

theorem Wof_indep (odd : Bool) (lam lam' : Idx N M → K)
    (P : LO odd N M → MvPolynomial (LE odd N M) K) : Wof odd lam P = Wof odd lam' P := by
  unfold Wof
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Theta_low_indep lam lam' c.2.low, repO_Qu_indep odd lam lam']

/-- The vector of a family, as a linear map. -/
noncomputable def WofL (odd : Bool) (lam : Idx N M → K) :
    (LO odd N M → MvPolynomial (LE odd N M) K) →ₗ[K] Fock K (DV N M) 0 where
  toFun := Wof odd lam
  map_add' := fun p p' => Wof_add odd lam p p'
  map_smul' := fun s p => Wof_smul odd lam s p

/-! ### The degree of the candidate -/

theorem OpLe.pow {e : ℤ} {T : Op K (DV N M) 0} (hT : OpLe K (DV N M) 0 e T) :
    ∀ k : ℕ, OpLe K (DV N M) 0 ((k : ℤ) * e) (T ^ k)
  | 0 => by
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact opLe_one
  | k + 1 => by
    rw [pow_succ]
    have h := (OpLe.pow hT k).mul hT
    have e' : ((k : ℤ) * e + e) = ((k + 1 : ℕ) : ℤ) * e := by
      push_cast
      ring
    rwa [e'] at h

theorem aeval_mem_Fle {Ω : Op K (DV N M) 0} {e : ℤ} (he : 0 ≤ e)
    (hΩ : OpLe K (DV N M) 0 e Ω) (Q : Polynomial K) {k : ℤ} {u : Fock K (DV N M) 0}
    (hu : u ∈ Fle K (DV N M) 0 k) :
    Polynomial.aeval Ω Q u ∈ Fle K (DV N M) 0 (k + (Q.natDegree : ℤ) * e) := by
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  have hi' : i ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine Fle_mono ?_ (hΩ.pow i k u hu)
  have h1 : (i : ℤ) * e ≤ (Q.natDegree : ℤ) * e :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi') he
  linarith

theorem opLe_Cas (lam : Idx N M → K) (S : Finset (IdxO N M)) :
    OpLe K (DV N M) 0 2 (Cas lam S) := by
  unfold Cas
  refine OpLe.sum _ fun i _ => OpLe.sum _ fun j _ => OpLe.smul _ ?_
  exact ((opLe_Theta lam (FM K (Matrix.single i j (1 : K)))).mul
    (opLe_Theta lam (FM K (Matrix.single j i (1 : K))))).mono (by norm_num)

theorem natDegree_Pgl_le (lam : Idx N M → K) (n : ℕ) :
    (Pgl lam n).natDegree ≤ Fintype.card (IdxO N M) := by
  unfold Pgl
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1
    fun j _ => Polynomial.natDegree_X_sub_C_le _).trans ?_
  rw [smul_eq_mul, mul_one]
  exact Finset.card_le_univ _

theorem natDegree_Pso_le (odd : Bool) (lam : Idx N M → K) (n : ℕ) :
    (Pso odd lam n).natDegree ≤ Fintype.card (IdxO N M) := by
  unfold Pso
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1
    fun j _ => Polynomial.natDegree_X_sub_C_le _).trans ?_
  rw [smul_eq_mul, mul_one]
  exact Finset.card_le_univ _

/-- A bound for the degree of the candidate. -/
def dgB (N M : ℕ) : ℤ := 1 + 4 * (Fintype.card (IdxO N M) : ℤ)

theorem wCas_mem_Fle (odd : Bool) (lam : Idx N M → K) (i₀ j₀ : IdxO N M) :
    wCas odd lam i₀ j₀ ∈ Fle K (DV N M) 0 (dgB N M) := by
  have h0 : ThF lam i₀ j₀ vac ∈ Fle K (DV N M) 0 (0 + 1) :=
    opLe_Theta lam _ 0 vac vac_mem_Fle
  have h1 := aeval_mem_Fle (by norm_num : (0 : ℤ) ≤ 2) (opLe_Cas lam (Se odd))
    (Pso odd lam ((posV i₀ : Idx (DV N M) 0) : ℕ)) h0
  have h2 := aeval_mem_Fle (by norm_num : (0 : ℤ) ≤ 2) (opLe_Cas lam Sd)
    (Pgl lam ((posV j₀ : Idx (DV N M) 0) : ℕ)) h1
  refine Fle_mono ?_ h2
  have d1 : ((Pso odd lam ((posV i₀ : Idx (DV N M) 0) : ℕ)).natDegree : ℤ)
      ≤ (Fintype.card (IdxO N M) : ℤ) := by exact_mod_cast natDegree_Pso_le odd lam _
  have d2 : ((Pgl lam ((posV j₀ : Idx (DV N M) 0) : ℕ)).natDegree : ℤ)
      ≤ (Fintype.card (IdxO N M) : ℤ) := by exact_mod_cast natDegree_Pgl_le lam _
  unfold dgB
  linarith

/-! ### The weight of the candidate and the positive part of `g_0` -/

theorem ite_some_eq {α : Sort*} (b : Bool) (a c : Idx N M) (x y : α) :
    (if (some (b, a) : IdxO N M) = some (b, c) then x else y) = if a = c then x else y := by
  by_cases h : a = c
  · rw [ite_pos' h, ite_pos' (by rw [h])]
  · rw [ite_neg' h, ite_neg' (fun e => h (Prod.mk.inj (Option.some.inj e)).2)]

theorem vv_shift (lam : Idx N M → K) (p q a : Idx N M) :
    vv lam (some (true, q)) (some (false, p)) (some (false, a)) = shiftPlus lam p q a := by
  unfold vv shiftPlus
  have b1 : barO (some (false, a) : IdxO N M) = some (true, a) := rfl
  have c1 : ¬ ((some (false, a) : IdxO N M) = some (true, q)) := by simp
  have c4 : ¬ ((some (true, a) : IdxO N M) = some (false, p)) := by simp
  have h3 : hatv lam (some (false, a) : IdxO N M) = lam a := rfl
  rw [b1, ite_neg' c1, ite_neg' c4, ite_some_eq, ite_some_eq, h3]
  ring

/-- The candidate has the weight `λ - β`. -/
theorem wCas_wt (odd : Bool) (lam : Idx N M → K) (p q a : Idx N M) :
    Theta lam (mat K odd (.T a a)) (wCas odd lam (some (true, q)) (some (false, p)))
      = shiftPlus lam p q a • wCas odd lam (some (true, q)) (some (false, p)) := by
  have h := wCas_diag odd lam (some (true, q)) (some (false, p)) (some (false, a))
    ((mem_Sall_iff odd _).mpr (fun _ => Option.some_ne_none _))
    (by rw [dO_f]; split_ifs <;> simp)
  rw [vv_shift] at h
  rw [← FM_ff odd a a]
  exact h

theorem f_mem_Sall (odd : Bool) (b : Bool) (a : Idx N M) :
    (some (b, a) : IdxO N M) ∈ Sall odd :=
  (mem_Sall_iff odd _).mpr (fun _ => Option.some_ne_none _)

/-- **The candidate is annihilated by the positive part of `g_0`.** -/
theorem wCas_sing [CharZero K] (odd : Bool) (lam : Idx N M → K) {i₀ j₀ : IdxO N M}
    (hi : i₀ ∈ Se odd) (hj : j₀ ∈ (Sd : Finset (IdxO N M))) (h : LE odd N M) :
    Theta lam (mat K odd h.1)ᵀ (wCas odd lam i₀ j₀) = 0 := by
  obtain ⟨ε, he, -⟩ := transpose_mat (K := K) odd h.2
  rw [he, map_smul, LinearMap.smul_apply]
  have key : Theta lam (mat K odd (dagG h.1)) (wCas odd lam i₀ j₀) = 0 := by
    obtain ⟨g, hg⟩ := h
    cases g with
    | T a b =>
      have hlt : b < a := hg.1
      show Theta lam (mat K odd (.T b a)) _ = 0
      rw [← FM_ff odd b a]
      refine wCas_raise odd lam ?_ ((posV_lt_ff a b).mpr hlt) hi hj
      by_cases ha : (a : ℕ) < N
      · have hb : (b : ℕ) < N := lt_trans (Fin.lt_def.mp hlt) ha
        exact Or.inl ⟨mem_Sd.mpr (by rw [dO_f, ite_pos' hb]),
          mem_Sd.mpr (by rw [dO_f, ite_pos' ha])⟩
      · have hb : ¬ (b : ℕ) < N := fun hb => ha (hg.2 hb)
        exact Or.inr ⟨mem_Se.mpr ⟨f_mem_Sall odd false b, by rw [dO_f, ite_neg' hb]⟩,
          mem_Se.mpr ⟨f_mem_Sall odd false a, by rw [dO_f, ite_neg' ha]⟩⟩
    | Q a b =>
      have ha : ¬ (a : ℕ) < N := not_lt.mpr hg.1
      have hb : ¬ (b : ℕ) < N := fun hb => ha (lt_trans (Fin.lt_def.mp hg.2) hb)
      show Theta lam (mat K odd (.P b a)) _ = 0
      rw [← FM_ft odd b a]
      refine wCas_raise odd lam ?_ (posV_lt_tf a b) hi hj
      exact Or.inr ⟨mem_Se.mpr ⟨f_mem_Sall odd false b, by rw [dO_f, ite_neg' hb]⟩,
        mem_Se.mpr ⟨f_mem_Sall odd true a, by rw [dO_t, ite_neg' ha]⟩⟩
    | Rm a =>
      obtain ⟨rfl, ha'⟩ := hg
      have ha : ¬ (a : ℕ) < N := not_lt.mpr ha'
      show Theta lam (mat K true (.Rp a)) _ = 0
      rw [← FM_fn a]
      refine wCas_raise true lam ?_ (posV_lt_nf a) hi hj
      exact Or.inr ⟨mem_Se.mpr ⟨f_mem_Sall true false a, by rw [dO_f, ite_neg' ha]⟩,
        mem_Se.mpr ⟨(mem_Sall_iff true _).mpr (fun h => absurd h (by simp)), dO_n⟩⟩
    | P a b => exact hg.elim
    | Rp a => exact hg.elim
  rw [key, smul_zero]

/-! ### The passage to the limit -/

/-- **For every weight there is a non-zero family of weight `λ - β` annihilated by the positive
part of `g_0`.** -/
theorem exists_singFam [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) :
    ∃ P : LO odd N M → MvPolynomial (LE odd N M) K,
      P ≠ 0 ∧ IsSingFam odd lam (shiftPlus lam p q) P := by
  have hi : (some (true, q) : IdxO N M) ∈ Se odd := q_mem_Se odd true hq
  have hj : (some (false, p) : IdxO N M) ∈ (Sd : Finset (IdxO N M)) := fp_mem_Sd hp
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : Submodule K (Fock K (DV N M) 0),
      W₀ = Fle K (DV N M) 0 (dgB N M) ⊓ LinearMap.range (WofL odd lam) := ⟨_, rfl⟩
  have : Module.Finite K (Fle K (DV N M) 0 (dgB N M)) := lim_finite_Fle (dgB N M)
  have : FiniteDimensional K W₀ := by
    rw [hW₀]
    exact Submodule.finiteDimensional_of_le inf_le_left
  choose B hB using fun a : Idx N M =>
    Theta_affine lam (betPQ K p q) (mat K odd (.T a a))
  choose B' hB' using fun h : LE odd N M =>
    Theta_affine lam (betPQ K p q) (mat K odd h.1)ᵀ
  let Φ₀ : W₀ →ₗ[K] (Idx N M → Fock K (DV N M) 0) × (LE odd N M → Fock K (DV N M) 0) :=
    LinearMap.prod
      (LinearMap.pi fun a =>
        (Theta lam (mat K odd (.T a a)) - shiftPlus lam p q a • LinearMap.id) ∘ₗ W₀.subtype)
      (LinearMap.pi fun h => Theta lam (mat K odd h.1)ᵀ ∘ₗ W₀.subtype)
  let Φ₁ : W₀ →ₗ[K] (Idx N M → Fock K (DV N M) 0) × (LE odd N M → Fock K (DV N M) 0) :=
    LinearMap.prod
      (LinearMap.pi fun a => (B a - betPQ K p q a • LinearMap.id) ∘ₗ W₀.subtype)
      (LinearMap.pi fun h => B' h ∘ₗ W₀.subtype)
  have hinf : {τ : K | ∃ w : W₀, w ≠ 0 ∧ Φ₀ w + τ • Φ₁ w = 0}.Infinite := by
    refine Set.Infinite.mono (fun τ hτ => ?_) (kap_line_finite odd lam hp hq).infinite_compl
    have hk : kap odd (fun a => lam a + τ * betPQ K p q a) (some (true, q)) (some (false, p))
        ≠ 0 := hτ
    have hne := wCas_ne_zero odd _ hi hj hk
    obtain ⟨P, hP⟩ := wCas_eq_Wof odd (fun a => lam a + τ * betPQ K p q a) hi hj
    have hF := wCas_mem_Fle odd (fun a => lam a + τ * betPQ K p q a)
      (some (true, q)) (some (false, p))
    have hwt := wCas_wt odd (fun a => lam a + τ * betPQ K p q a) p q
    have hsg := wCas_sing odd (fun a => lam a + τ * betPQ K p q a) hi hj
    rw [Wof_indep odd _ lam P] at hP
    generalize wCas odd (fun a => lam a + τ * betPQ K p q a) (some (true, q))
      (some (false, p)) = w' at hne hP hF hwt hsg
    have hmem : w' ∈ W₀ := by
      rw [hW₀]
      exact Submodule.mem_inf.mpr ⟨hF, LinearMap.mem_range.mpr ⟨P, hP.symm⟩⟩
    refine ⟨⟨w', hmem⟩, fun h0 => hne (congrArg Subtype.val h0), ?_⟩
    refine Prod.ext (funext fun a => ?_) (funext fun h => ?_)
    · have h1 := hwt a
      rw [hB a τ, LinearMap.add_apply, LinearMap.smul_apply] at h1
      have h2 : shiftPlus (fun a => lam a + τ * betPQ K p q a) p q a
          = shiftPlus lam p q a + τ * betPQ K p q a := by
        unfold shiftPlus
        ring
      rw [h2] at h1
      show (Theta lam (mat K odd (.T a a)) w' - shiftPlus lam p q a • w')
        + τ • (B a w' - betPQ K p q a • w') = 0
      rw [eq_sub_of_add_eq h1]
      module
    · have h1 := hsg h
      rw [hB' h τ, LinearMap.add_apply, LinearMap.smul_apply] at h1
      exact h1
  obtain ⟨w, hw0, hw⟩ := lim_ker_of_infinite Φ₀ Φ₁ hinf
  have hwm : (w : Fock K (DV N M) 0) ∈ LinearMap.range (WofL odd lam) := by
    have h' : (w : Fock K (DV N M) 0)
        ∈ Fle K (DV N M) 0 (dgB N M) ⊓ LinearMap.range (WofL odd lam) := by
      rw [← hW₀]
      exact w.2
    exact (Submodule.mem_inf.mp h').2
  obtain ⟨P, hP⟩ := LinearMap.mem_range.mp hwm
  have hP' : Wof odd lam P = (w : Fock K (DV N M) 0) := hP
  refine ⟨P, fun h0 => hw0 ?_, ⟨fun a => ?_, fun h => ?_⟩⟩
  · apply Subtype.ext
    rw [← hP', h0]
    exact (WofL odd lam).map_zero
  · rw [hP']
    have h1 : Theta lam (mat K odd (.T a a)) (w : Fock K (DV N M) 0)
        - shiftPlus lam p q a • (w : Fock K (DV N M) 0) = 0 :=
      congrFun (congrArg Prod.fst hw) a
    exact sub_eq_zero.mp h1
  · rw [hP']
    exact congrFun (congrArg Prod.snd hw) h

/-- **Existence**: for a `β`-atypical weight, `β = δ_p + ε_q`, there is a non-zero homomorphism
`M(λ - β) → M(λ)`. -/
theorem hom_exists_plus [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) (hat : AtypicalPlus odd lam p q) :
    ∃ f : VermaO odd (shiftPlus lam p q) →ₗ[UO K odd N M] VermaO odd lam, f ≠ 0 := by
  obtain ⟨P, hP, hs⟩ := exists_singFam odd lam hp hq
  exact hom_of_singFam odd lam hp hq P hs hat hP

end OddSingularVector
