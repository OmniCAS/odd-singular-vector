/-
The Poincaré–Birkhoff–Witt theorem for the part of the Verma module of `osp(2M|2N)` for the Borel
subalgebra (II) that is needed for the odd roots: the vectors `u v` with `u` a product of even
lowering generators of `g_0 = gl(M) ⊕ sp(2N)` (`ε`-degree `0`), and the vectors `f u v` with `f` an
odd lowering generator (`ε`-degree `-1`).

This is `OSP/PBW.lean` with the order `posV` replaced by `posE`, the `δ`-degree by the `ε`-degree,
and the model `Theta`/`repO` by `ThetaE`/`repE` (`OSPE/Model.lean`). The words `gprod`, their
spans `Wd` and `gprod_perm` do not depend on the Borel subalgebra and are used from `OSP/PBW.lean`.

* `IsLEE`, `IsLOE`: the even lowering generators of `g_0` and the odd lowering generators of (II).
* `comm_LEE`, `comm_LE_LOE`: their brackets, from `gen_bracket_lowE` and the `ε`-degree.
* `QuE`: the linear map from the polynomial ring on the even lowering generators to the enveloping
  algebra that sends a monomial to a word with these letters.
* `QuE_vac_injective`, `QuOE_vac_injective`: the vectors `QuE p · vac` and
  `∑_c f_c · QuE (p c) · vac` of the model determine the polynomials.

One difference with (I): the long root vector `Q a a` (`a` a `δ`, weight `-2δ`) lies in `g_0`, and
its matrix is `2 E_{(1,a),(0,a)}`; the leading coefficient of a normalised lowering generator is
`lcE` (`2` for `Q a a`, `1` otherwise), so the symbol map is inverted in characteristic zero.
-/
import OddSingularVector.OSPE.Lower
import OddSingularVector.OSP.PBW

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The lowering generators of `ε`-degree `0` and `-1` -/

/-- The even lowering generators of `g_0 = gl(M) ⊕ sp(2N)` for (II): `T a b` with
`ordE b < ordE a` and `a`, `b` in the same block, and `Q a b` with `a ≤ b`, both `δ`. -/
def IsLEE : Gen N M → Prop
  | .T a b => ordE b < ordE a ∧ ((a : ℕ) < N ↔ (b : ℕ) < N)
  | .Q a b => (b : ℕ) < N ∧ a ≤ b
  | _ => False

/-- The odd lowering generators of (II): `T a b` and `Q a b` with `a` a `δ` and `b` an `ε`. -/
def IsLOE : Gen N M → Prop
  | .T a b => (a : ℕ) < N ∧ N ≤ (b : ℕ)
  | .Q a b => (a : ℕ) < N ∧ N ≤ (b : ℕ)
  | _ => False

theorem ordE_lt_of_block {a b : Idx N M} (ha : (a : ℕ) < N) (hb : N ≤ (b : ℕ)) :
    ordE b < ordE a := by
  have hb' := b.isLt
  rw [ordE_lt_N a ha, ordE_ge_N b hb]
  omega

theorem block_iff_of_dE {a b : Idx N M}
    (d : (if N ≤ (a : ℕ) then (1 : ℤ) else 0) - (if N ≤ (b : ℕ) then 1 else 0) = 0) :
    ((a : ℕ) < N ↔ (b : ℕ) < N) := by
  constructor
  · intro h
    by_contra h'
    split_ifs at d <;> omega
  · intro h
    by_contra h'
    split_ifs at d <;> omega

theorem IsLEE.low {g : Gen N M} (h : IsLEE g) : LowME (mat K false g) := by
  cases g with
  | T a b => exact lowME_T h.1
  | Q a b => exact lowME_Q a b
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

theorem IsLOE.low {g : Gen N M} (h : IsLOE g) : LowME (mat K false g) := by
  cases g with
  | T a b => exact lowME_T (ordE_lt_of_block h.1 h.2)
  | Q a b => exact lowME_Q a b
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

theorem IsLEE.deg {g : Gen N M} (h : IsLEE g) : DegME 0 (mat K false g) := by
  cases g with
  | T a b =>
    obtain ⟨_, hab⟩ := h
    have e1 : dE (some (false, a) : IdxO N M) - dE (some (false, b)) = 0 := by
      rw [dE_f, dE_f]
      by_cases ha : (a : ℕ) < N
      · have hb := hab.mp ha
        split_ifs <;> omega
      · have hb : ¬ (b : ℕ) < N := fun hb => ha (hab.mpr hb)
        split_ifs <;> omega
    have e2 : dE (some (true, b) : IdxO N M) - dE (some (true, a)) = 0 := by
      rw [dE_t, dE_t]
      by_cases ha : (a : ℕ) < N
      · have hb := hab.mp ha
        split_ifs <;> omega
      · have hb : ¬ (b : ℕ) < N := fun hb => ha (hab.mpr hb)
        split_ifs <;> omega
    exact (degME_single e1 1).add ((degME_single e2 1).smul _)
  | Q a b =>
    have hb : (b : ℕ) < N := h.1
    have ha : (a : ℕ) < N := lt_of_le_of_lt (Fin.le_def.mp h.2) hb
    have e1 : dE (some (true, a) : IdxO N M) - dE (some (false, b)) = 0 := by
      rw [dE_t, dE_f]
      split_ifs <;> omega
    have e2 : dE (some (true, b) : IdxO N M) - dE (some (false, a)) = 0 := by
      rw [dE_t, dE_f]
      split_ifs <;> omega
    exact (degME_single e1 1).add ((degME_single e2 1).smul _)
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

theorem IsLOE.deg {g : Gen N M} (h : IsLOE g) : DegME (-1) (mat K false g) := by
  cases g with
  | T a b =>
    obtain ⟨ha, hb⟩ := h
    have e1 : dE (some (false, a) : IdxO N M) - dE (some (false, b)) = -1 := by
      rw [dE_f, dE_f]
      split_ifs <;> omega
    have e2 : dE (some (true, b) : IdxO N M) - dE (some (true, a)) = -1 := by
      rw [dE_t, dE_t]
      split_ifs <;> omega
    exact (degME_single e1 1).add ((degME_single e2 1).smul _)
  | Q a b =>
    obtain ⟨ha, hb⟩ := h
    have e1 : dE (some (true, a) : IdxO N M) - dE (some (false, b)) = -1 := by
      rw [dE_t, dE_f]
      split_ifs <;> omega
    have e2 : dE (some (true, b) : IdxO N M) - dE (some (false, a)) = -1 := by
      rw [dE_t, dE_f]
      split_ifs <;> omega
    exact (degME_single e1 1).add ((degME_single e2 1).smul _)
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

theorem IsLEE.par {g : Gen N M} (h : IsLEE g) : gpar g = false := by
  cases g with
  | T a b =>
    show (decide ((a : ℕ) < N) != decide ((b : ℕ) < N)) = false
    by_cases ha : (a : ℕ) < N
    · simp [ha, h.2.mp ha]
    · have hb : ¬ (b : ℕ) < N := fun hb => ha (h.2.mpr hb)
      simp [ha, hb]
  | Q a b =>
    have hb : (b : ℕ) < N := h.1
    have ha : (a : ℕ) < N := lt_of_le_of_lt (Fin.le_def.mp h.2) hb
    show (decide ((a : ℕ) < N) != decide ((b : ℕ) < N)) = false
    simp [ha, hb]
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

theorem IsLOE.par {g : Gen N M} (h : IsLOE g) : gpar g = true := by
  cases g with
  | T a b =>
    show (decide ((a : ℕ) < N) != decide ((b : ℕ) < N)) = true
    simp [not_lt.mpr h.2, h.1]
  | Q a b =>
    show (decide ((a : ℕ) < N) != decide ((b : ℕ) < N)) = true
    simp [not_lt.mpr h.2, h.1]
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

/-! ### Brackets -/

/-- The commutator of two even lowering generators of `g_0` is a combination of such
generators. -/
theorem comm_LEE [CharZero K] {g g' : Gen N M} (hg : IsLEE g) (hg' : IsLEE g') :
    gen K false g * gen K false g' - gen K false g' * gen K false g
      ∈ Submodule.span K (gen K false '' {h | IsLEE h}) := by
  have e := gen_bracket_lowE (K := K) g g' hg.low hg'.low
  rw [sgO_of_even_left hg.par, one_smul] at e
  rw [e]
  have hd : DegME 0 (mat K false g * mat K false g' - (1 : K) • (mat K false g' * mat K false g)) := by
    have := (hg.deg (K := K)).mul (hg'.deg (K := K))
    have h2 := (hg'.deg (K := K)).mul (hg.deg (K := K))
    rw [add_zero] at this h2
    exact this.sub (h2.smul _)
  refine lincomb_cLE_mem _ _ _ ?_ ?_ ?_
  · intro a b hba hne
    have d := hd _ _ hne
    rw [dE_f, dE_f] at d
    exact ⟨hba, block_iff_of_dE d⟩
  · intro a b hab hne
    have d := hd _ _ hne
    rw [dE_t, dE_f] at d
    refine ⟨?_, le_of_lt hab⟩
    split_ifs at d <;> omega
  · intro a ha _
    exact ⟨ha, le_refl a⟩

/-- The commutator of an even lowering generator of `g_0` with an odd lowering generator is a
combination of odd lowering generators. -/
theorem comm_LE_LOE [CharZero K] {g c : Gen N M} (hg : IsLEE g) (hc : IsLOE c) :
    gen K false g * gen K false c - gen K false c * gen K false g
      ∈ Submodule.span K (gen K false '' {h | IsLOE h}) := by
  have e := gen_bracket_lowE (K := K) g c hg.low hc.low
  rw [sgO_of_even_left hg.par, one_smul] at e
  rw [e]
  have hd : DegME (-1)
      (mat K false g * mat K false c - (1 : K) • (mat K false c * mat K false g)) := by
    have := (hg.deg (K := K)).mul (hc.deg (K := K))
    have h2 := (hc.deg (K := K)).mul (hg.deg (K := K))
    rw [zero_add] at this
    rw [add_zero] at h2
    exact this.sub (h2.smul _)
  refine lincomb_cLE_mem _ _ _ ?_ ?_ ?_
  · intro a b _ hne
    have d := hd _ _ hne
    rw [dE_f, dE_f] at d
    refine ⟨?_, ?_⟩ <;> split_ifs at d <;> omega
  · intro a b hab hne
    have d := hd _ _ hne
    have hab' : (a : ℕ) < b := Fin.lt_def.mp hab
    rw [dE_t, dE_f] at d
    refine ⟨?_, ?_⟩ <;> split_ifs at d <;> omega
  · intro a ha hne
    have d := hd _ _ hne
    rw [dE_t, dE_f] at d
    exfalso
    split_ifs at d <;> omega

/-! ### Quantisation -/

/-- The type of the even lowering generators of `g_0`. -/
abbrev LEE (N M : ℕ) : Type := {g : Gen N M // IsLEE g}

/-- The type of the odd lowering generators. -/
abbrev LOE (N M : ℕ) : Type := {g : Gen N M // IsLOE g}

noncomputable instance : DecidablePred (IsLEE (N := N) (M := M)) :=
  fun _ => Classical.propDecidable _

noncomputable instance : DecidablePred (IsLOE (N := N) (M := M)) :=
  fun _ => Classical.propDecidable _

/-- A word whose letters are given, with multiplicities, by an exponent vector. -/
noncomputable def cwordE (e : LEE N M →₀ ℕ) : List (Gen N M) :=
  (Finsupp.toMultiset e).toList.map Subtype.val

variable (K) in
/-- The quantisation map: a monomial in the even lowering generators goes to a word with these
letters. -/
noncomputable def QuE : MvPolynomial (LEE N M) K →ₗ[K] UO K false N M :=
  (MvPolynomial.basisMonomials (LEE N M) K).constr K (fun e => gprod K false (cwordE e))

theorem QuE_monomial (e : LEE N M →₀ ℕ) :
    QuE K (MvPolynomial.monomial e 1) = gprod K false (cwordE e) := by
  have h := (MvPolynomial.basisMonomials (LEE N M) K).constr_basis K
    (fun e => gprod K false (cwordE e)) e
  rwa [MvPolynomial.coe_basisMonomials] at h

theorem cwordE_mem (e : LEE N M →₀ ℕ) : ∀ g ∈ cwordE e, IsLEE g := by
  intro g hg
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hg
  exact x.2

theorem cwordE_length (e : LEE N M →₀ ℕ) :
    (cwordE e).length = e.sum fun _ n => n := by
  unfold cwordE
  rw [List.length_map, Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

/-- Every word in the even lowering generators of `g_0` is the quantisation of a polynomial of
degree at most its length. -/
theorem word_mem_QuE [CharZero K] : ∀ (n : ℕ) (L : List (Gen N M)), L.length = n →
    (∀ g ∈ L, IsLEE g) →
    gprod K false L ∈ Submodule.map (QuE K)
      (MvPolynomial.restrictTotalDegree (LEE N M) K n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hn hL
    classical
    set L' : List (LEE N M) := L.attach.map (fun x => ⟨x.1, hL x.1 x.2⟩) with hL'
    set e : LEE N M →₀ ℕ := Multiset.toFinsupp (L' : Multiset (LEE N M)) with he
    have hval : L'.map Subtype.val = L := by
      rw [hL', List.map_map]
      exact List.attach_map_subtype_val L
    have hperm : (cwordE e).Perm L := by
      unfold cwordE
      rw [he, Multiset.toFinsupp_toMultiset]
      have h1 : ((L' : Multiset (LEE N M)).toList).Perm L' :=
        Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
      have h2 := h1.map Subtype.val
      rwa [hval] at h2
    have hdeg : (e.sum fun _ k => k) = n := by
      rw [← cwordE_length e, hperm.length_eq, hn]
    have h1 : gprod K false (cwordE e) ∈ Submodule.map (QuE K)
        (MvPolynomial.restrictTotalDegree (LEE N M) K n) := by
      refine ⟨MvPolynomial.monomial e 1, ?_, QuE_monomial e⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree,
        MvPolynomial.totalDegree_monomial e one_ne_zero, hdeg]
    have h2 : gprod K false L - gprod K false (cwordE e) ∈ Submodule.map (QuE K)
        (MvPolynomial.restrictTotalDegree (LEE N M) K n) := by
      have hd := gprod_perm (K := K) false {h | IsLEE h}
        (fun g g' hg hg' => comm_LEE hg hg') hperm.symm hL
      rw [hn] at hd
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        have hLn : L = [] := List.length_eq_zero_iff.mp hn
        have hc : cwordE e = [] := List.perm_nil.mp (hLn ▸ hperm)
        rw [hLn, hc, sub_self]
        exact Submodule.zero_mem _
      · refine (Submodule.span_le.mpr ?_ : Wd K false {h | IsLEE h} (n - 1) ≤ _) hd
        rintro x ⟨L₂, hL₂, hk, rfl⟩
        have hlt : L₂.length < n := by omega
        have := ih L₂.length hlt L₂ rfl hL₂
        refine Submodule.map_mono ?_ this
        intro q hq
        rw [MvPolynomial.mem_restrictTotalDegree] at hq ⊢
        omega
    have e2 : gprod K false L = gprod K false (cwordE e)
        + (gprod K false L - gprod K false (cwordE e)) := by abel
    rw [e2]
    exact Submodule.add_mem _ h1 h2

/-! ### Leading terms in the model -/

theorem ThetaE_eq_sum (lam : Idx N M → K) (X : Matrix (IdxO N M) (IdxO N M) K) :
    ThetaE lam X = ∑ i, ∑ j, X i j • rhoE lam i j := rfl

/-- The creation part of the operator of a matrix. -/
noncomputable def ellME (X : Matrix (IdxO N M) (IdxO N M) K) : Op K (DVE N M) 0 :=
  ∑ i, ∑ j, X i j • y ((posVE i, posVE j) : Var (DVE N M) 0)

theorem opLe_ThetaE (lam : Idx N M → K) (X : Matrix (IdxO N M) (IdxO N M) K) :
    OpLe K (DVE N M) 0 1 (ThetaE lam X) := by
  rw [ThetaE_eq_sum]
  exact OpLe.sum _ fun _ _ => OpLe.sum _ fun _ _ => (opLe_rho _ _ _).smul _

theorem opLe_ellME (X : Matrix (IdxO N M) (IdxO N M) K) : OpLe K (DVE N M) 0 1 (ellME X) :=
  OpLe.sum _ fun _ _ => OpLe.sum _ fun _ _ => (opLe_y _).smul _

/-- For a lower matrix, the operator and its creation part differ by an operator of degree at
most `0`. -/
theorem opLe_ThetaE_sub_ellME (lam : Idx N M → K) {X : Matrix (IdxO N M) (IdxO N M) K}
    (hX : LowME X) : OpLe K (DVE N M) 0 0 (ThetaE lam X - ellME X) := by
  have e : ThetaE lam X - ellME X
      = ∑ i, ∑ j, X i j • (rhoE lam i j - y ((posVE i, posVE j) : Var (DVE N M) 0)) := by
    rw [ThetaE_eq_sum, ellME, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub]
  rw [e]
  refine OpLe.sum _ fun i _ => OpLe.sum _ fun j _ => ?_
  by_cases h : X i j = 0
  · rw [h, zero_smul]
    exact opLe_zero 0
  · exact (opLe_rho_sub_y (LamE lam) (Fin.lt_def.mpr (hX i j h))).smul _

theorem ftmE_add_left (p q : MvPolynomial (BVar (DVE N M) 0) K)
    (w : ExteriorAlgebra K (FVar (DVE N M) 0 → K)) : ftm (p + q) w = ftm p w + ftm q w :=
  Fock.add_tmul p q w

theorem ftmE_smul_left (c : K) (p : MvPolynomial (BVar (DVE N M) 0) K)
    (w : ExteriorAlgebra K (FVar (DVE N M) 0 → K)) : ftm (c • p) w = c • ftm p w :=
  Fock.smul_tmul c p w

theorem ftmE_zero_left (w : ExteriorAlgebra K (FVar (DVE N M) 0 → K)) :
    ftm (0 : MvPolynomial (BVar (DVE N M) 0) K) w = 0 :=
  Fock.zero_tmul w

theorem ftmE_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (BVar (DVE N M) 0) K)
    (w : ExteriorAlgebra K (FVar (DVE N M) 0 → K)) :
    ftm (∑ i ∈ s, f i) w = ∑ i ∈ s, ftm (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ftmE_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ftmE_add_left, ih]

/-- The linear polynomial of a matrix in the even variables of the Fock space. -/
noncomputable def lpolME (X : Matrix (IdxO N M) (IdxO N M) K) :
    MvPolynomial (BVar (DVE N M) 0) K :=
  ∑ i, ∑ j, if h : pv ((posVE i, posVE j) : Var (DVE N M) 0) = false then
    X i j • MvPolynomial.X (⟨(posVE i, posVE j), h⟩ : BVar (DVE N M) 0) else 0

/-- For an even matrix, the creation part is the multiplication by the linear polynomial. -/
theorem ellME_ftm {X : Matrix (IdxO N M) (IdxO N M) K}
    (hX : ∀ i j, X i j ≠ 0 → pvE i j = false)
    (p : MvPolynomial (BVar (DVE N M) 0) K) (w : ExteriorAlgebra K (FVar (DVE N M) 0 → K)) :
    ellME X (ftm p w) = ftm (lpolME X * p) w := by
  unfold ellME lpolME
  rw [LinearMap.sum_apply, Finset.sum_mul, ftmE_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.sum_apply, Finset.sum_mul, ftmE_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply]
  by_cases h : pv ((posVE i, posVE j) : Var (DVE N M) 0) = false
  · rw [dite_pos' h, y_of_even h, smul_mul_assoc, ftmE_smul_left]
    rfl
  · have hx : X i j = 0 := by
      by_contra hne
      exact h (hX i j hne)
    rw [dite_neg' h, hx, zero_smul, zero_mul, ftmE_zero_left]

theorem word_mem_FleE (lam : Idx N M → K) : ∀ L : List (Gen N M),
    repE lam (gprod K false L) vac ∈ Fle K (DVE N M) 0 (L.length : ℤ)
  | [] => by
    rw [gprod_nil, map_one, Module.End.one_apply]
    exact vac_mem_Fle
  | g :: L => by
    rw [gprod_cons, map_mul, repE_gen, Module.End.mul_apply]
    have := opLe_ThetaE lam (mat K false g) _ _ (word_mem_FleE lam L)
    rwa [List.length_cons, Nat.cast_add, Nat.cast_one]

/-- The leading term of a word in the even lowering generators of `g_0`: the product of the
linear polynomials of its letters. -/
theorem word_topE (lam : Idx N M → K) : ∀ L : List (Gen N M),
    (∀ g ∈ L, IsLEE g) →
    repE lam (gprod K false L) vac
        - ftm ((L.map (fun g => lpolME (mat K false g))).prod) 1
      ∈ Fle K (DVE N M) 0 ((L.length : ℤ) - 1)
  | [], _ => by
    rw [gprod_nil, map_one, Module.End.one_apply, List.map_nil, List.prod_nil]
    have : (vac : Fock K (DVE N M) 0) - ftm 1 1 = 0 := sub_self _
    rw [this]
    exact Submodule.zero_mem _
  | g :: L, hL => by
    have hg : IsLEE g := hL g List.mem_cons_self
    have ih := word_topE lam L (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))
    have hu := word_mem_FleE (K := K) lam L
    rw [gprod_cons, map_mul, repE_gen, Module.End.mul_apply, List.map_cons, List.prod_cons,
      ← ellME_ftm (fun i j h => (mat_parityE false g i j h).trans hg.par)]
    set u := repE lam (gprod K false L) vac with hu'
    set P := (L.map (fun g => lpolME (mat K false g))).prod with hP
    have e : ThetaE lam (mat K false g) u - ellME (mat K false g) (ftm P 1)
        = (ThetaE lam (mat K false g) - ellME (mat K false g)) u
          + ellME (mat K false g) (u - ftm P 1) := by
      rw [LinearMap.sub_apply, map_sub]
      abel
    rw [e]
    have e2 : (((g :: L).length : ℕ) : ℤ) - 1 = (L.length : ℤ) := by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    rw [e2]
    refine Submodule.add_mem _ ?_ ?_
    · have := opLe_ThetaE_sub_ellME lam (hg.low (K := K)) _ _ hu
      rwa [add_zero] at this
    · have := opLe_ellME (mat K false g) _ _ ih
      rwa [sub_add_cancel] at this

/-! ### The symbol of the quantisation -/

variable (K) in
/-- The symbol map: a polynomial in the even lowering generators goes to the polynomial in the
variables of the Fock space obtained by substituting the linear polynomials of the generators. -/
noncomputable def LpolyE :
    MvPolynomial (LEE N M) K →ₐ[K] MvPolynomial (BVar (DVE N M) 0) K :=
  MvPolynomial.aeval (fun g => lpolME (mat K false g.1))

theorem cwordE_prod (e : LEE N M →₀ ℕ) :
    ((cwordE e).map (fun g => lpolME (mat K false g))).prod
      = LpolyE K (MvPolynomial.monomial e 1) := by
  unfold cwordE LpolyE
  rw [List.map_map, MvPolynomial.aeval_monomial, map_one, one_mul, ← Multiset.prod_coe,
    ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

theorem lpolME_isHomogeneous (X : Matrix (IdxO N M) (IdxO N M) K) :
    (lpolME X).IsHomogeneous 1 := by
  unfold lpolME
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  split_ifs with h
  · rw [MvPolynomial.smul_eq_C_mul]
    exact MvPolynomial.isHomogeneous_C_mul_X _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem LpolyE_isHomogeneous {p : MvPolynomial (LEE N M) K} {k : ℕ}
    (hp : p.IsHomogeneous k) : (LpolyE K p).IsHomogeneous k := by
  have := hp.aeval (fun g : LEE N M => lpolME (mat K false g.1))
    (fun g => lpolME_isHomogeneous _)
  rwa [one_mul] at this

theorem QuE_monomial_mem (lam : Idx N M → K) (e : LEE N M →₀ ℕ) :
    repE lam (QuE K (MvPolynomial.monomial e 1)) vac
      ∈ Fle K (DVE N M) 0 ((e.sum fun _ n => n : ℕ) : ℤ) := by
  rw [QuE_monomial, ← cwordE_length e]
  exact word_mem_FleE lam _

theorem QuE_monomial_top (lam : Idx N M → K) (e : LEE N M →₀ ℕ) :
    repE lam (QuE K (MvPolynomial.monomial e 1)) vac
        - ftm (LpolyE K (MvPolynomial.monomial e 1)) 1
      ∈ Fle K (DVE N M) 0 (((e.sum fun _ n => n : ℕ) : ℤ) - 1) := by
  rw [QuE_monomial, ← cwordE_length e, ← cwordE_prod]
  exact word_topE lam _ (cwordE_mem e)

/-- The quantisation of a polynomial of degree at most `k` has degree at most `k`. -/
theorem QuE_mem_Fle (lam : Idx N M → K) (p : MvPolynomial (LEE N M) K) :
    repE lam (QuE K p) vac ∈ Fle K (DVE N M) 0 (p.totalDegree : ℤ) := by
  have e : repE lam (QuE K p) vac
      = ∑ e ∈ p.support, p.coeff e • repE lam (QuE K (MvPolynomial.monomial e 1)) vac := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mono_smul, map_smul, map_smul, LinearMap.smul_apply]
  rw [e]
  refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
  refine Fle_mono ?_ (QuE_monomial_mem lam e)
  exact_mod_cast MvPolynomial.le_totalDegree he

/-- **The leading term of the quantisation.** For a polynomial of degree at most `k`, the vector
`QuE p · vac` and the symbol of the homogeneous component of degree `k` differ by a vector of
degree at most `k - 1`. -/
theorem QuE_top (lam : Idx N M → K) (k : ℕ) (p : MvPolynomial (LEE N M) K)
    (hp : p.totalDegree ≤ k) :
    repE lam (QuE K p) vac
        - ftm (LpolyE K (MvPolynomial.homogeneousComponent k p)) 1
      ∈ Fle K (DVE N M) 0 ((k : ℤ) - 1) := by
  classical
  have e1 : repE lam (QuE K p) vac
      = ∑ e ∈ p.support, p.coeff e • repE lam (QuE K (MvPolynomial.monomial e 1)) vac := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mono_smul, map_smul, map_smul, LinearMap.smul_apply]
  have e2 : ftm (LpolyE K (MvPolynomial.homogeneousComponent k p)) 1
      = ∑ e ∈ p.support, if e.degree = k then
          p.coeff e • ftm (LpolyE K (MvPolynomial.monomial e 1)) 1 else 0 := by
    rw [MvPolynomial.homogeneousComponent_apply, map_sum, ftmE_sum_left, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [mono_smul, map_smul, ftmE_smul_left]
    · rfl
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun e he => ?_
  have hle : (e.sum fun _ n => n) ≤ k := (MvPolynomial.le_totalDegree he).trans hp
  split_ifs with hd
  · rw [← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    have := QuE_monomial_top (K := K) lam e
    have hd' : (e.sum fun _ n => n) = k := hd
    rwa [hd'] at this
  · rw [sub_zero]
    refine Submodule.smul_mem _ _ (Fle_mono ?_ (QuE_monomial_mem lam e))
    have hd' : (e.sum fun _ n => n) ≠ k := hd
    have : (e.sum fun _ n => n) < k := lt_of_le_of_ne hle hd'
    omega

/-! ### The symbol map is injective -/

/-- The normalised lowering generators of (II): `T a b` with `ordE b < ordE a`, `Q a b` with
`a < b`, and `Q a a` with `a` a `δ`. -/
def IsNLE : Gen N M → Prop
  | .T a b => ordE b < ordE a
  | .Q a b => a < b ∨ (a = b ∧ (a : ℕ) < N)
  | _ => False

theorem IsLEE.nl {g : Gen N M} (h : IsLEE g) : IsNLE g := by
  cases g with
  | T a b => exact h.1
  | Q a b =>
    rcases lt_or_eq_of_le h.2 with h' | h'
    · exact Or.inl h'
    · refine Or.inr ⟨h', ?_⟩
      rw [h']
      exact h.1
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

theorem IsLOE.nl {g : Gen N M} (h : IsLOE g) : IsNLE g := by
  cases g with
  | T a b => exact ordE_lt_of_block h.1 h.2
  | Q a b => exact Or.inl (Fin.lt_def.mpr (lt_of_lt_of_le h.1 h.2))
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

variable (K) in
/-- The leading coefficient of a normalised lowering generator: `2` for `Q a a`, `1` otherwise. -/
def lcE : Gen N M → K
  | .Q a b => if a = b then 2 else 1
  | _ => 1

theorem lcE_ne_zero [CharZero K] (g : Gen N M) : lcE K g ≠ 0 := by
  cases g with
  | Q a b =>
    show (if a = b then (2 : K) else 1) ≠ 0
    split_ifs
    · exact two_ne_zero
    · exact one_ne_zero
  | T a b => exact one_ne_zero
  | P a b => exact one_ne_zero
  | Rp a => exact one_ne_zero
  | Rm a => exact one_ne_zero

theorem lcE_LO {c : Gen N M} (hc : IsLOE c) : lcE K c = 1 := by
  cases c with
  | T a b => rfl
  | Q a b =>
    show (if a = b then (2 : K) else 1) = 1
    have hab : a ≠ b := fun h => by
      have h1 := hc.1
      have h2 := hc.2
      rw [h] at h1
      omega
    rw [ite_neg' hab]
  | P a b => exact hc.elim
  | Rp a => exact hc.elim
  | Rm a => exact hc.elim

theorem mat_Q_lead {a b c d : Idx N M} (hg : a < b ∨ (a = b ∧ (a : ℕ) < N))
    (hg' : c < d ∨ (c = d ∧ (c : ℕ) < N)) :
    mat K false (.Q c d) (some (true, a)) (some (false, b))
      = if Gen.Q c d = Gen.Q a b then lcE K (.Q a b) else 0 := by
  by_cases he : c = a ∧ d = b
  · rw [he.1, he.2, ite_pos' rfl, mat_Q_tf, ite_pos' ⟨rfl, rfl⟩]
    by_cases hab : a = b
    · have ha : (a : ℕ) < N := by
        rcases hg with h | h
        · exact absurd hab (ne_of_lt h)
        · exact h.2
      have hb : (b : ℕ) < N := by
        rw [← hab]
        exact ha
      have t : tauQ K a b = 1 := by
        unfold tauQ
        rw [ite_pos' ⟨ha, hb⟩]
      rw [ite_pos' ⟨hab.symm, hab⟩, t]
      show (1 : K) + 1 * 1 = if a = b then 2 else 1
      rw [ite_pos' hab]
      norm_num
    · rw [ite_neg' (fun h => hab h.2), mul_zero, add_zero]
      show (1 : K) = if a = b then 2 else 1
      rw [ite_neg' hab]
  · have h2 : ¬ (d = a ∧ c = b) := by
      rintro ⟨rfl, rfl⟩
      rcases hg with h | h <;> rcases hg' with h' | h'
      · exact lt_asymm h h'
      · exact absurd h'.1 h.ne'
      · exact absurd h.1 h'.ne'
      · exact he ⟨h'.1, h.1⟩
    rw [mat_Q_tf, ite_neg' he, ite_neg' h2, mul_zero, add_zero,
      ite_neg' (fun h => he (Gen.Q.inj h))]

/-- The matrix of a normalised lowering generator `g'` has the entry `lcE g` at the leading entry
of `g` if `g' = g`, and `0` at the leading entries of the other normalised lowering generators. -/
theorem mat_leadE {g g' : Gen N M} (hg : IsNLE g) (hg' : IsNLE g') :
    mat K false g' (leadI g).1 (leadI g).2 = if g' = g then lcE K g else 0 := by
  cases g with
  | T a b =>
    cases g' with
    | T c d =>
      show mat K false (.T c d) (some (false, a)) (some (false, b))
        = if Gen.T c d = Gen.T a b then (1 : K) else 0
      rw [mat_T_ff]
      simp only [Gen.T.injEq]
    | Q c d =>
      show mat K false (.Q c d) (some (false, a)) (some (false, b)) = _
      rw [mat_Q_ff]
      simp
    | P c d => exact hg'.elim
    | Rp c => exact hg'.elim
    | Rm c => exact hg'.elim
  | Q a b =>
    cases g' with
    | T c d =>
      show mat K false (.T c d) (some (true, a)) (some (false, b)) = _
      rw [mat_T_tf]
      simp
    | Q c d => exact mat_Q_lead hg hg'
    | P c d => exact hg'.elim
    | Rp c => exact hg'.elim
    | Rm c => exact hg'.elim
  | P a b => exact hg.elim
  | Rp a => exact hg.elim
  | Rm a => exact hg.elim

variable (K) in
/-- A left inverse of the symbol map: the leading variable of `g` goes to `g / lcE g`, the other
variables to `0`. -/
noncomputable def tauLE :
    MvPolynomial (BVar (DVE N M) 0) K →ₐ[K] MvPolynomial (LEE N M) K :=
  MvPolynomial.aeval (fun v => ∑ g : LEE N M,
    if ((posVE (leadI g.1).1, posVE (leadI g.1).2) : Var (DVE N M) 0) = v.1
      then (lcE K g.1)⁻¹ • MvPolynomial.X g else 0)

theorem tauLE_lpolME [CharZero K] (X : Matrix (IdxO N M) (IdxO N M) K) :
    tauLE K (lpolME X)
      = ∑ g : LEE N M, X (leadI g.1).1 (leadI g.1).2 • ((lcE K g.1)⁻¹ • MvPolynomial.X g) := by
  classical
  unfold lpolME tauLE
  have key : ∀ i j : IdxO N M,
      MvPolynomial.aeval (fun v : BVar (DVE N M) 0 => ∑ g : LEE N M,
          if ((posVE (leadI g.1).1, posVE (leadI g.1).2) : Var (DVE N M) 0) = v.1
            then (lcE K g.1)⁻¹ • (MvPolynomial.X g : MvPolynomial (LEE N M) K) else 0)
        (if h : pv ((posVE i, posVE j) : Var (DVE N M) 0) = false then
          X i j • (MvPolynomial.X (⟨(posVE i, posVE j), h⟩ : BVar (DVE N M) 0) :
            MvPolynomial (BVar (DVE N M) 0) K) else 0)
      = ∑ g : LEE N M, if (leadI g.1).1 = i ∧ (leadI g.1).2 = j
          then X i j • ((lcE K g.1)⁻¹ • (MvPolynomial.X g : MvPolynomial (LEE N M) K))
          else 0 := by
    intro i j
    have conv : ∀ g : LEE N M,
        (((posVE (leadI g.1).1, posVE (leadI g.1).2) : Var (DVE N M) 0) = (posVE i, posVE j))
          ↔ ((leadI g.1).1 = i ∧ (leadI g.1).2 = j) := by
      intro g
      rw [Prod.mk.injEq, posVE_injective.eq_iff, posVE_injective.eq_iff]
    by_cases h : pv ((posVE i, posVE j) : Var (DVE N M) 0) = false
    · rw [dite_pos' h, map_smul, MvPolynomial.aeval_X, Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [conv g]
      split_ifs
      · rfl
      · rw [smul_zero]
    · rw [dite_neg' h, map_zero]
      symm
      refine Finset.sum_eq_zero fun g _ => ?_
      split_ifs with hc
      · exfalso
        obtain ⟨rfl, rfl⟩ := hc
        apply h
        have hne : mat K false g.1 (leadI g.1).1 (leadI g.1).2 ≠ 0 := by
          rw [mat_leadE g.2.nl g.2.nl, ite_pos' rfl]
          exact lcE_ne_zero g.1
        exact (mat_parityE false g.1 _ _ hne).trans g.2.par
      · rfl
  rw [map_sum]
  simp only [map_sum, key]
  have e2 : ∀ i : IdxO N M, (∑ j : IdxO N M, ∑ g : LEE N M,
      if (leadI g.1).1 = i ∧ (leadI g.1).2 = j
        then X i j • ((lcE K g.1)⁻¹ • (MvPolynomial.X g : MvPolynomial (LEE N M) K)) else 0)
      = ∑ g : LEE N M, ∑ j : IdxO N M,
        if (leadI g.1).1 = i ∧ (leadI g.1).2 = j
          then X i j • ((lcE K g.1)⁻¹ • (MvPolynomial.X g : MvPolynomial (LEE N M) K))
          else 0 :=
    fun i => Finset.sum_comm
  rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have e3 : ∀ i j : IdxO N M,
      (if (leadI g.1).1 = i ∧ (leadI g.1).2 = j
        then X i j • ((lcE K g.1)⁻¹ • (MvPolynomial.X g : MvPolynomial (LEE N M) K)) else 0)
      = if i = (leadI g.1).1 ∧ j = (leadI g.1).2
        then X i j • ((lcE K g.1)⁻¹ • (MvPolynomial.X g : MvPolynomial (LEE N M) K))
        else 0 := by
    intro i j
    by_cases h : (leadI g.1).1 = i ∧ (leadI g.1).2 = j
    · rw [ite_pos' h, ite_pos' ⟨h.1.symm, h.2.symm⟩]
    · rw [ite_neg' h, ite_neg' (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e3 i j]
  exact sum_sum_ite_and
    (fun i j => X i j • ((lcE K g.1)⁻¹ • (MvPolynomial.X g : MvPolynomial (LEE N M) K))) _ _

theorem tauLE_LpolyE [CharZero K] (p : MvPolynomial (LEE N M) K) :
    tauLE K (LpolyE K p) = p := by
  classical
  have h : (tauLE K).comp (LpolyE K) = AlgHom.id K (MvPolynomial (LEE N M) K) := by
    refine MvPolynomial.algHom_ext fun g0 => ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    unfold LpolyE
    rw [MvPolynomial.aeval_X, tauLE_lpolME]
    have e : ∀ g : LEE N M,
        mat K false g0.1 (leadI g.1).1 (leadI g.1).2
            • ((lcE K g.1)⁻¹ • (MvPolynomial.X g : MvPolynomial (LEE N M) K))
          = if g = g0 then MvPolynomial.X g else 0 := by
      intro g
      rw [mat_leadE g.2.nl g0.2.nl]
      by_cases hg : g = g0
      · rw [ite_pos' (congrArg Subtype.val hg).symm, ite_pos' hg, smul_smul,
          mul_inv_cancel₀ (lcE_ne_zero g.1), one_smul]
      · rw [ite_neg' (fun h' => hg (Subtype.ext h'.symm)), ite_neg' hg, zero_smul]
    simp only [e]
    rw [Finset.sum_ite_eq' Finset.univ g0, ite_pos' (Finset.mem_univ _)]
  exact congrArg (fun f : MvPolynomial (LEE N M) K →ₐ[K] MvPolynomial (LEE N M) K => f p) h

theorem LpolyE_injective [CharZero K] : Function.Injective (LpolyE K (N := N) (M := M)) :=
  Function.LeftInverse.injective tauLE_LpolyE

/-! ### Independence of the leading terms -/

/-- If the quantisation of a polynomial of degree at most `k` has degree at most `k - 1` on the
vacuum, then the polynomial has no component of degree `k`. -/
theorem QuE_lead [CharZero K] (lam : Idx N M → K) (k : ℕ)
    (p : MvPolynomial (LEE N M) K) (hp : p.totalDegree ≤ k)
    (h : repE lam (QuE K p) vac ∈ Fle K (DVE N M) 0 ((k : ℤ) - 1)) :
    MvPolynomial.homogeneousComponent k p = 0 := by
  have h1 := QuE_top lam k p hp
  have h2 : ftm (LpolyE K (MvPolynomial.homogeneousComponent k p)) 1
      ∈ Fle K (DVE N M) 0 ((k : ℤ) - 1) := by
    have := Submodule.sub_mem _ h h1
    rwa [sub_sub_cancel] at this
  have h3 := eq_zero_of_isHomogeneous_of_mem_Fle k _
    (LpolyE_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k p)) h2
  exact LpolyE_injective (h3.trans (map_zero _).symm)

/-- The quantisation map is injective on the vacuum: the vectors `g₁ ⋯ g_k · vac`, for the ordered
words in the even lowering generators of `g₀`, are linearly independent. -/
theorem QuE_vac_injective [CharZero K] (lam : Idx N M → K)
    (p : MvPolynomial (LEE N M) K) (h : repE lam (QuE K p) vac = 0) : p = 0 := by
  by_contra hp
  refine hc_totalDegree_ne_zero p hp (QuE_lead lam _ p le_rfl ?_)
  rw [h]
  exact Submodule.zero_mem _

theorem d_odd_ftm_oneE {v : Var (DVE N M) 0} (hv : pv v = true)
    (P : MvPolynomial (BVar (DVE N M) 0) K) :
    d v (ftm P (1 : ExteriorAlgebra K (FVar (DVE N M) 0 → K))) = 0 := by
  rw [d_of_odd hv]
  show dF _ (Fock.tmul P 1) = 0
  rw [dF_tmul, CliffordAlgebra.contractLeft_one, Fock.tmul_zero]

theorem pv_leadE {c : Gen N M} (hc : IsLOE c) :
    pv ((posVE (leadI c).1, posVE (leadI c).2) : Var (DVE N M) 0) = true := by
  have hne : mat ℚ false c (leadI c).1 (leadI c).2 ≠ 0 := by
    rw [mat_leadE hc.nl hc.nl, ite_pos' rfl]
    exact lcE_ne_zero c
  exact (mat_parityE false c _ _ hne).trans hc.par

/-- The annihilation operator of the leading variable of `c₀` picks the term of `c₀`. -/
theorem d_lead_ellME {c c₀ : Gen N M} (hc : IsLOE c) (hc₀ : IsLOE c₀)
    (P : MvPolynomial (BVar (DVE N M) 0) K) :
    d ((posVE (leadI c₀).1, posVE (leadI c₀).2) : Var (DVE N M) 0)
        (ellME (mat K false c) (ftm P 1))
      = if c = c₀ then ftm P 1 else 0 := by
  classical
  have key : ∀ i j : IdxO N M,
      d ((posVE (leadI c₀).1, posVE (leadI c₀).2) : Var (DVE N M) 0)
        ((mat K false c i j • y ((posVE i, posVE j) : Var (DVE N M) 0)) (ftm P 1))
      = if i = (leadI c₀).1 ∧ j = (leadI c₀).2 then mat K false c i j • ftm P 1 else 0 := by
    intro i j
    by_cases hz : mat K false c i j = 0
    · rw [hz, zero_smul, LinearMap.zero_apply, map_zero, zero_smul]
      split_ifs <;> rfl
    · rw [LinearMap.smul_apply, map_smul, d_y_apply', d_odd_ftm_oneE (pv_leadE hc₀),
        map_zero, smul_zero, zero_add]
      by_cases he : i = (leadI c₀).1 ∧ j = (leadI c₀).2
      · rw [ite_pos' he, ite_pos' (by rw [he.1, he.2])]
      · rw [ite_neg' he, ite_neg' (fun h => he ⟨(posVE_injective (congrArg Prod.fst h)).symm,
          (posVE_injective (congrArg Prod.snd h)).symm⟩), smul_zero]
  unfold ellME
  rw [LinearMap.sum_apply, map_sum]
  have e1 : ∀ i : IdxO N M,
      d ((posVE (leadI c₀).1, posVE (leadI c₀).2) : Var (DVE N M) 0)
        ((∑ j, mat K false c i j • y ((posVE i, posVE j) : Var (DVE N M) 0)) (ftm P 1))
      = ∑ j, if i = (leadI c₀).1 ∧ j = (leadI c₀).2 then mat K false c i j • ftm P 1
          else 0 := by
    intro i
    rw [LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => key i j
  rw [Finset.sum_congr rfl fun i _ => e1 i,
    sum_sum_ite_and (fun i j => mat K false c i j • ftm P 1) _ _, mat_leadE hc₀.nl hc.nl,
    lcE_LO hc₀]
  by_cases h : c = c₀
  · rw [ite_pos' h, ite_pos' h, one_smul]
  · rw [ite_neg' h, ite_neg' h, zero_smul]

/-- **Independence in the degree `-1`.** If a combination `∑_c f_c · QuE(p_c) · vac`, over the odd
lowering generators `f_c` and with polynomials of degree at most `k`, has degree at most `k`, then
no `p_c` has a component of degree `k`. -/
theorem QuOE_lead [CharZero K] (lam : Idx N M → K) (k : ℕ)
    (p : LOE N M → MvPolynomial (LEE N M) K) (hp : ∀ c, (p c).totalDegree ≤ k)
    (h : ∑ c, ThetaE lam (mat K false c.1) (repE lam (QuE K (p c)) vac)
      ∈ Fle K (DVE N M) 0 (k : ℤ)) (c₀ : LOE N M) :
    MvPolynomial.homogeneousComponent k (p c₀) = 0 := by
  classical
  have dec : ∀ c : LOE N M,
      d ((posVE (leadI c₀.1).1, posVE (leadI c₀.1).2) : Var (DVE N M) 0)
          (ThetaE lam (mat K false c.1) (repE lam (QuE K (p c)) vac))
        - (if c = c₀ then
            ftm (LpolyE K (MvPolynomial.homogeneousComponent k (p c))) 1 else 0)
      ∈ Fle K (DVE N M) 0 ((k : ℤ) - 1) := by
    intro c
    set u := repE lam (QuE K (p c)) vac with hu
    set P := LpolyE K (MvPolynomial.homogeneousComponent k (p c)) with hP
    have hu_mem : u ∈ Fle K (DVE N M) 0 (k : ℤ) :=
      Fle_mono (by exact_mod_cast hp c) (QuE_mem_Fle lam (p c))
    have htop : u - ftm P 1 ∈ Fle K (DVE N M) 0 ((k : ℤ) - 1) := QuE_top lam k (p c) (hp c)
    have e : ThetaE lam (mat K false c.1) u
        = (ThetaE lam (mat K false c.1) - ellME (mat K false c.1)) u
          + ellME (mat K false c.1) (u - ftm P 1) + ellME (mat K false c.1) (ftm P 1) := by
      rw [LinearMap.sub_apply, map_sub]
      abel
    have t1 : d ((posVE (leadI c₀.1).1, posVE (leadI c₀.1).2) : Var (DVE N M) 0)
        ((ThetaE lam (mat K false c.1) - ellME (mat K false c.1)) u)
        ∈ Fle K (DVE N M) 0 ((k : ℤ) - 1) := by
      have a := opLe_ThetaE_sub_ellME lam (c.2.low (K := K)) _ _ hu_mem
      have b := opLe_d (K := K)
        ((posVE (leadI c₀.1).1, posVE (leadI c₀.1).2) : Var (DVE N M) 0) _ _ a
      have e' : (k : ℤ) + 0 + -1 = (k : ℤ) - 1 := by ring
      rwa [e'] at b
    have t2 : d ((posVE (leadI c₀.1).1, posVE (leadI c₀.1).2) : Var (DVE N M) 0)
        (ellME (mat K false c.1) (u - ftm P 1)) ∈ Fle K (DVE N M) 0 ((k : ℤ) - 1) := by
      have a := opLe_ellME (mat K false c.1) _ _ htop
      have b := opLe_d (K := K)
        ((posVE (leadI c₀.1).1, posVE (leadI c₀.1).2) : Var (DVE N M) 0) _ _ a
      have e' : (k : ℤ) - 1 + 1 + -1 = (k : ℤ) - 1 := by ring
      rwa [e'] at b
    rw [e, map_add, map_add, d_lead_ellME c.2 c₀.2]
    have hite : (if c.1 = c₀.1 then
          ftm P (1 : ExteriorAlgebra K (FVar (DVE N M) 0 → K)) else 0)
        = if c = c₀ then ftm P 1 else 0 := by
      by_cases hcc : c = c₀
      · rw [ite_pos' hcc, ite_pos' (congrArg Subtype.val hcc)]
      · rw [ite_neg' hcc, ite_neg' (fun h' => hcc (Subtype.ext h'))]
    rw [hite, add_sub_cancel_right]
    exact Submodule.add_mem _ t1 t2
  have hd := opLe_d (K := K)
    ((posVE (leadI c₀.1).1, posVE (leadI c₀.1).2) : Var (DVE N M) 0) _ _ h
  rw [map_sum] at hd
  have hsum : ∑ c : LOE N M,
      (d ((posVE (leadI c₀.1).1, posVE (leadI c₀.1).2) : Var (DVE N M) 0)
          (ThetaE lam (mat K false c.1) (repE lam (QuE K (p c)) vac))
        - (if c = c₀ then
            ftm (LpolyE K (MvPolynomial.homogeneousComponent k (p c))) 1 else 0))
      ∈ Fle K (DVE N M) 0 ((k : ℤ) - 1) := Submodule.sum_mem _ fun c _ => dec c
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ c₀, ite_pos' (Finset.mem_univ _)]
    at hsum
  have e' : (k : ℤ) + -1 = (k : ℤ) - 1 := by ring
  rw [e'] at hd
  have h2 : ftm (LpolyE K (MvPolynomial.homogeneousComponent k (p c₀))) 1
      ∈ Fle K (DVE N M) 0 ((k : ℤ) - 1) := by
    have := Submodule.sub_mem _ hd hsum
    rwa [sub_sub_cancel] at this
  have h3 := eq_zero_of_isHomogeneous_of_mem_Fle k _
    (LpolyE_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k (p c₀))) h2
  exact LpolyE_injective (h3.trans (map_zero _).symm)

/-- **Independence in the degree `-1`**, with a bound on the degrees. -/
theorem QuOE_vac_injective_deg [CharZero K] (lam : Idx N M → K) :
    ∀ (k : ℕ) (p : LOE N M → MvPolynomial (LEE N M) K), (∀ c, (p c).totalDegree ≤ k) →
      ∑ c, ThetaE lam (mat K false c.1) (repE lam (QuE K (p c)) vac) = 0 → ∀ c, p c = 0 := by
  intro k
  induction k with
  | zero =>
    intro p hp h c
    refine eq_zero_of_hc_zero (p c) (hp c) (QuOE_lead lam 0 p hp ?_ c)
    rw [h]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro p hp h
    refine ih p (fun c => totalDegree_le_of_hc (p c) k (hp c) (QuOE_lead lam (k + 1) p hp ?_ c)) h
    rw [h]
    exact Submodule.zero_mem _

/-- **Independence in the degree `-1`.** The vectors `f_c · g₁ ⋯ g_k · vac` of the model, for the
odd lowering generators `f_c` of (II) and the ordered words in the even lowering generators of
`g₀`, are linearly independent: a family with `∑_c f_c · QuE (p c) · vac = 0` is zero. -/
theorem QuOE_vac_injective [CharZero K] (lam : Idx N M → K)
    (p : LOE N M → MvPolynomial (LEE N M) K)
    (h : ∑ c, repE lam (gen K false c.1 * QuE K (p c)) vac = 0) : p = 0 := by
  have h' : ∑ c, ThetaE lam (mat K false c.1) (repE lam (QuE K (p c)) vac) = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, repE_gen, Module.End.mul_apply]
  funext c
  exact QuOE_vac_injective_deg lam (Finset.univ.sup fun c => (p c).totalDegree) p
    (fun c => Finset.le_sup (f := fun c => (p c).totalDegree) (Finset.mem_univ c)) h' c

end OddSingularVector
