/-
The symbol calculus for the Borel subalgebra (II) of `osp(2M|2N)`, in the `ε`-degree `-1`.

This is `OSP/Symbol.lean` with the order `posV` replaced by `posE`, the `δ`-degree by the
`ε`-degree `dE`, the model `Theta`/`repO` by `ThetaE`/`repE` and the quantisation `Qu`/`Lpoly` by
`QuE`/`LpolyE`. Only `odd = false` occurs, and the vector `none` (the last position of the order
(II)) never occurs in a matrix of `osp(2M|2N)`, so the matrices considered have no entry in the row
or the column of `none`.

One difference with (I): the long root vector `Q a a` (`a` a `δ`) is an even lowering generator of
`g_0 = gl(M) ⊕ sp(2N)`, with leading coefficient `lcE = 2`; the coefficient of a generator `g` in a
matrix of `g_0` is the leading entry divided by `lcE g` (`coefE`), and so is the coefficient of the
variable of `g` in the derivations `DEE E`.

* `expand_LEE`: a lower triangular matrix of `osp` of `ε`-degree `0` is the combination of the
  matrices of the even lowering generators of `g_0`, with the coefficients `coefE`.
* `IsUp0E`: an even upper triangular matrix of `g_0`; `DEE E`: the derivation of the polynomial ring
  on the even lowering generators induced by `ad E`; `aEE E`: the coefficients of `ad E` on the odd
  lowering generators.
* `symE_eq`: **the symbol equations**: if `E` acts on `∑_c f_c · QuE (p c) · vac` by a scalar `η`,
  the components of top degree `P_c` satisfy `D_E P_c + χ_E P_c + ∑_{c'} a_{c,c'} P_{c'} = η P_c`.
-/
import OddSingularVector.OSPE.LemmaA
import OddSingularVector.OSP.Gradient

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Expansion of lower triangular matrices of `ε`-degree `0` -/

/-- The coefficient of a normalised lowering generator in a matrix of `osp`: the leading entry
divided by the leading coefficient. -/
noncomputable def coefE (X : Matrix (IdxO N M) (IdxO N M) K) (g : Gen N M) : K :=
  (lcE K g)⁻¹ * X (leadI g).1 (leadI g).2

/-- The leading position of a normalised lowering generator is below the diagonal. -/
theorem IsNLE.lead_lt {g : Gen N M} (h : IsNLE g) : posE (leadI g).2 < posE (leadI g).1 := by
  cases g with
  | T a b => exact h
  | Q a b => exact posE_lt_ft b a
  | P a b => exact h.elim
  | Rp a => exact h.elim
  | Rm a => exact h.elim

/-- The even lowering generators of `g_0` are the normalised lowering generators of `ε`-degree
`0`. -/
theorem isLEE_iff (g : Gen N M) : IsLEE g ↔ IsNLE g ∧ gdegE g = 0 := by
  cases g with
  | T a b =>
    rw [gdegE_T]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_cases ha : (a : ℕ) < N
      · rw [ite_neg' (not_le.mpr ha), ite_neg' (not_le.mpr (h2.mp ha)), sub_self]
      · have hb : ¬ (b : ℕ) < N := fun hb => ha (h2.mpr hb)
        rw [ite_pos' (not_lt.mp ha), ite_pos' (not_lt.mp hb), sub_self]
    · rintro ⟨h1, h2⟩
      exact ⟨h1, block_iff_of_dE h2⟩
  | Q a b =>
    rw [gdegE_Q]
    constructor
    · rintro ⟨h1, h2⟩
      have ha : (a : ℕ) < N := lt_of_le_of_lt (Fin.le_def.mp h2) h1
      refine ⟨?_, ?_⟩
      · rcases lt_or_eq_of_le h2 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, ha⟩
      · rw [ite_neg' (not_le.mpr ha), ite_neg' (not_le.mpr h1), sub_self]
    · rintro ⟨h1, h2⟩
      have hb : (b : ℕ) < N := by
        by_contra hb
        split_ifs at h2 <;> omega
      refine ⟨hb, ?_⟩
      rcases h1 with h | h
      · exact le_of_lt h
      · exact le_of_eq h.1
  | P a b => exact ⟨fun h => h.elim, fun h => h.1.elim⟩
  | Rp a => exact ⟨fun h => h.elim, fun h => h.1.elim⟩
  | Rm a => exact ⟨fun h => h.elim, fun h => h.1.elim⟩

/-- **A lower triangular matrix of `osp(2M|2N)` of `ε`-degree `0` is the combination of the
matrices of the even lowering generators of `g_0`**, with the leading entries divided by the
leading coefficients as coefficients. -/
theorem expand_LEE [CharZero K] (X : Matrix (IdxO N M) (IdxO N M) K)
    (hs : starM K X = -X) (hl : LowME X) (hd : DegME 0 X)
    (hz : ∀ i : IdxO N M, X none i = 0 ∧ X i none = 0) :
    X = ∑ g : LEE N M, coefE X g.1 • mat K false g.1 := by
  classical
  set Y : Matrix (IdxO N M) (IdxO N M) K :=
    ∑ g : LEE N M, coefE X g.1 • mat K false g.1 with hY
  have hsY : starM K Y = -Y := by
    rw [hY, starM_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [starM_smul, starM_mat, smul_neg]
  have hlY : LowME Y := LowME.sum _ fun g _ => (g.2.low (K := K)).smul _
  have hzY : ∀ i : IdxO N M, Y none i = 0 ∧ Y i none = 0 := by
    intro i
    rw [hY, Matrix.sum_apply, Matrix.sum_apply]
    constructor
    · refine Finset.sum_eq_zero fun c _ => ?_
      rw [Matrix.smul_apply, (mat_none (K := K) c.1 i).1, smul_zero]
    · refine Finset.sum_eq_zero fun c _ => ?_
      rw [Matrix.smul_apply, (mat_none (K := K) c.1 i).2, smul_zero]
  -- the value of `Y` at the leading entry of a normalised lowering generator
  have lead : ∀ g₀ : Gen N M, IsNLE g₀ →
      Y (leadI g₀).1 (leadI g₀).2 = X (leadI g₀).1 (leadI g₀).2 := by
    intro g₀ hg₀
    have e : Y (leadI g₀).1 (leadI g₀).2
        = ∑ g : LEE N M, if g.1 = g₀ then X (leadI g₀).1 (leadI g₀).2 else 0 := by
      rw [hY, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Matrix.smul_apply, mat_leadE hg₀ g.2.nl, smul_eq_mul]
      split_ifs with h
      · rw [h]
        unfold coefE
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (lcE_ne_zero g₀), one_mul]
      · rw [mul_zero]
    rw [e]
    by_cases hp : IsLEE g₀
    · rw [Finset.sum_eq_single (⟨g₀, hp⟩ : LEE N M)]
      · rw [ite_pos' rfl]
      · intro c _ hne
        rw [ite_neg' (fun h => hne (Subtype.ext h))]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hX : X (leadI g₀).1 (leadI g₀).2 = 0 := by
        by_contra hne
        exact hp ((isLEE_iff g₀).mpr ⟨hg₀, hd _ _ hne⟩)
      rw [hX]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [ite_neg' (fun h : c.1 = g₀ => hp (h ▸ c.2))]
  have hZ : X - Y = 0 := by
    refine eq_zero_of_leadE (X - Y) ?_ (hl.sub hlY) ?_ ?_ ?_ ?_
    · rw [starM_sub, hs, hsY]
      abel
    · intro i
      rw [Matrix.sub_apply, Matrix.sub_apply, (hz i).1, (hz i).2, (hzY i).1, (hzY i).2, sub_zero]
      exact ⟨rfl, rfl⟩
    · intro a b hba
      have := lead (.T a b) hba
      rw [Matrix.sub_apply]
      exact sub_eq_zero.mpr this.symm
    · intro a b hab
      have := lead (.Q a b) (Or.inl hab)
      rw [Matrix.sub_apply]
      exact sub_eq_zero.mpr this.symm
    · intro a ha
      have := lead (.Q a a) (Or.inr ⟨rfl, ha⟩)
      rw [Matrix.sub_apply]
      exact sub_eq_zero.mpr this.symm
  exact sub_eq_zero.mp hZ

/-! ### Upper triangular matrices of `g_0` -/

/-- The hypotheses on a matrix `E`: an even matrix of `osp(2M|2N)` of `ε`-degree `0`, upper
triangular for `posE` (the diagonal is allowed), without entries in the row or the column of
`none`. -/
structure IsUp0E (E : Matrix (IdxO N M) (IdxO N M) K) : Prop where
  even : ∀ i j, E i j ≠ 0 → pvV i j = false
  star : starM K E = -E
  deg : DegME 0 E
  up : ∀ i j, E i j ≠ 0 → posE i ≤ posE j
  nz : ∀ i : IdxO N M, E none i = 0 ∧ E i none = 0

-- `chiEE` and `ThetaE_up_vac` are in `OSPE/CasScalar.lean`.

theorem opLe_ThetaE_up (lam : Idx N M → K) {E : Matrix (IdxO N M) (IdxO N M) K}
    (hup : ∀ i j, E i j ≠ 0 → posE i ≤ posE j) :
    OpLe K (DVE N M) 0 0 (ThetaE lam E) := by
  rw [ThetaE_eq_sum]
  refine OpLe.sum _ fun i _ => OpLe.sum _ fun j _ => ?_
  by_cases h0 : E i j = 0
  · rw [h0, zero_smul]
    exact opLe_zero _
  · exact (opLe_rho_of_le (LamE lam) (Fin.le_def.mpr (hup i j h0))).smul _

/-- The commutator with an even matrix. -/
theorem ThetaE_comm_even (lam : Idx N M → K) (q : Bool) {E Y : Matrix (IdxO N M) (IdxO N M) K}
    (hE : ∀ i j, E i j ≠ 0 → pvV i j = false) (hY : ∀ i j, Y i j ≠ 0 → pvV i j = q) :
    ThetaE lam E * ThetaE lam Y = ThetaE lam Y * ThetaE lam E + ThetaE lam (E * Y - Y * E) := by
  have h := ThetaE_bracket lam false q E Y (fun i j h => (pvE_eq_pvV i j).trans (hE i j h))
    (fun i j h => (pvE_eq_pvV i j).trans (hY i j h))
  have e : sg K false q = 1 := rfl
  rw [e, one_smul, one_smul] at h
  rw [← h]
  abel

/-- The strictly lower triangular part of a matrix, for the order (II). -/
def lowPE (X : Matrix (IdxO N M) (IdxO N M) K) : Matrix (IdxO N M) (IdxO N M) K :=
  fun i j => if posE j < posE i then X i j else 0

/-- The upper triangular part of a matrix, for the order (II). -/
def upPE (X : Matrix (IdxO N M) (IdxO N M) K) : Matrix (IdxO N M) (IdxO N M) K :=
  fun i j => if posE j < posE i then 0 else X i j

theorem lowPE_add_upPE (X : Matrix (IdxO N M) (IdxO N M) K) : lowPE X + upPE X = X := by
  ext i j
  rw [Matrix.add_apply]
  unfold lowPE upPE
  split_ifs
  · rw [add_zero]
  · rw [zero_add]

theorem lowME_lowPE (X : Matrix (IdxO N M) (IdxO N M) K) : LowME (lowPE X) := by
  intro i j h
  unfold lowPE at h
  by_contra hlt
  rw [ite_neg' hlt] at h
  exact h rfl

theorem upPE_up (X : Matrix (IdxO N M) (IdxO N M) K) :
    ∀ i j, upPE X i j ≠ 0 → posE i ≤ posE j := by
  intro i j h
  unfold upPE at h
  by_contra hle
  rw [ite_pos' (not_le.mp hle)] at h
  exact h rfl

theorem posE_bar {i : IdxO N M} (hi : i ≠ none) : posE (barO i) = 2 * (N + M) - 1 - posE i := by
  rcases i with _ | ⟨_ | _, a⟩
  · exact absurd rfl hi
  · have := ordE_lt a
    show 2 * (N + M) - 1 - ordE a = 2 * (N + M) - 1 - ordE a
    rfl
  · have := ordE_lt a
    show ordE a = 2 * (N + M) - 1 - (2 * (N + M) - 1 - ordE a)
    omega

theorem posE_lt_two {i : IdxO N M} (hi : i ≠ none) : posE i < 2 * (N + M) := by
  rcases i with _ | ⟨_ | _, a⟩
  · exact absurd rfl hi
  · have := ordE_lt a
    show ordE a < 2 * (N + M)
    omega
  · have := ordE_lt a
    show 2 * (N + M) - 1 - ordE a < 2 * (N + M)
    omega

theorem posE_bar_lt {i j : IdxO N M} (hi : i ≠ none) (hj : j ≠ none) :
    posE (barO i) < posE (barO j) ↔ posE j < posE i := by
  have h1 := posE_lt_two hi
  have h2 := posE_lt_two hj
  rw [posE_bar hi, posE_bar hj]
  omega

theorem starM_lowPE {X : Matrix (IdxO N M) (IdxO N M) K} (hs : starM K X = -X)
    (hz : ∀ i : IdxO N M, X none i = 0 ∧ X i none = 0) :
    starM K (lowPE X) = -lowPE X := by
  ext i j
  rw [starM_apply, Matrix.neg_apply]
  unfold lowPE
  by_cases hn : i = none ∨ j = none
  · have h1 : X i j = 0 := by
      rcases hn with rfl | rfl
      · exact (hz j).1
      · exact (hz i).2
    have h2 : X (barO j) (barO i) = 0 := by
      rcases hn with rfl | rfl
      · exact (hz _).2
      · exact (hz _).1
    rw [h1, h2, ite_self, ite_self, mul_zero, neg_zero]
  · have hi : i ≠ none := fun h => hn (Or.inl h)
    have hj : j ≠ none := fun h => hn (Or.inr h)
    by_cases h : posE j < posE i
    · rw [ite_pos' ((posE_bar_lt hi hj).mpr h), ite_pos' h]
      exact starM_entry hs i j
    · rw [ite_neg' (fun h' => h ((posE_bar_lt hi hj).mp h')), ite_neg' h, mul_zero, neg_zero]

theorem degME_lowPE {k : ℤ} {X : Matrix (IdxO N M) (IdxO N M) K} (hd : DegME k X) :
    DegME k (lowPE X) := by
  intro i j h
  refine hd i j fun h0 => h ?_
  unfold lowPE
  rw [h0]
  split_ifs <;> rfl

theorem lowPE_none {X : Matrix (IdxO N M) (IdxO N M) K}
    (hz : ∀ i : IdxO N M, X none i = 0 ∧ X i none = 0) (i : IdxO N M) :
    lowPE X none i = 0 ∧ lowPE X i none = 0 := by
  unfold lowPE
  constructor
  · rw [(hz i).1]
    split_ifs <;> rfl
  · rw [(hz i).2]
    split_ifs <;> rfl

theorem lowPE_lead {g : Gen N M} (hg : IsNLE g) (X : Matrix (IdxO N M) (IdxO N M) K) :
    lowPE X (leadI g).1 (leadI g).2 = X (leadI g).1 (leadI g).2 := by
  unfold lowPE
  rw [ite_pos' hg.lead_lt]

theorem coefE_lowPE {g : Gen N M} (hg : IsNLE g) (X : Matrix (IdxO N M) (IdxO N M) K) :
    coefE (lowPE X) g = coefE X g := by
  unfold coefE
  rw [lowPE_lead hg]

/-- The commutator of an upper triangular matrix of `g_0` with a matrix of `osp`. -/
theorem comm_propsE {E Y : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0E E)
    (q : Bool) (k : ℤ) (hq : ∀ i j, Y i j ≠ 0 → pvV i j = q) (hs : starM K Y = -Y)
    (hd : DegME k Y) (hz : ∀ i : IdxO N M, Y none i = 0 ∧ Y i none = 0) :
    starM K (E * Y - Y * E) = -(E * Y - Y * E) ∧ DegME k (E * Y - Y * E) ∧
      (∀ i : IdxO N M, (E * Y - Y * E) none i = 0 ∧ (E * Y - Y * E) i none = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := starM_sbr false q E Y hE.even hq hE.star hs
    have e : sg K false q = 1 := rfl
    rwa [e, one_smul] at h
  · have h1 := hE.deg.mul hd
    have h2 := hd.mul hE.deg
    rw [zero_add] at h1
    rw [add_zero] at h2
    exact h1.sub h2
  · intro i
    constructor
    · rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [(hE.nz _).1, (hz _).1, zero_mul, Finset.sum_const_zero, sub_zero]
    · rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [(hE.nz _).2, (hz _).2, mul_zero, Finset.sum_const_zero, sub_zero]

/-! ### The derivation of an upper triangular matrix -/

/-- The derivation of the polynomial ring on the even lowering generators of `g_0` induced by
the adjoint action of `E` on `g_0 / b_0`. -/
noncomputable def DEE (E : Matrix (IdxO N M) (IdxO N M) K) :
    Derivation K (MvPolynomial (LEE N M) K) (MvPolynomial (LEE N M) K) :=
  MvPolynomial.mkDerivation K (fun g => ∑ g' : LEE N M,
    coefE (E * mat K false g.1 - mat K false g.1 * E) g'.1 • MvPolynomial.X g')

theorem DEE_X (E : Matrix (IdxO N M) (IdxO N M) K) (g : LEE N M) :
    DEE E (MvPolynomial.X g) = ∑ g' : LEE N M,
      coefE (E * mat K false g.1 - mat K false g.1 * E) g'.1 • MvPolynomial.X g' :=
  MvPolynomial.mkDerivation_X _ _ _

theorem LpolyE_X (g : LEE N M) : LpolyE K (MvPolynomial.X g) = lpolME (mat K false g.1) := by
  unfold LpolyE
  rw [MvPolynomial.aeval_X]

theorem LpolyE_DEE_X (E : Matrix (IdxO N M) (IdxO N M) K) (g : LEE N M) :
    LpolyE K (DEE E (MvPolynomial.X g)) = ∑ g' : LEE N M,
      coefE (E * mat K false g.1 - mat K false g.1 * E) g'.1 • lpolME (mat K false g'.1) := by
  rw [DEE_X, map_sum]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [map_smul, LpolyE_X]

theorem LpolyE_list (L : List (LEE N M)) :
    ((L.map Subtype.val).map (fun g => lpolME (mat K false g))).prod
      = LpolyE K (L.map MvPolynomial.X).prod := by
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  exact (LpolyE_X g).symm

/-- The operator of the lower part of the commutator of `E` with an even lowering generator. -/
theorem ThetaE_lowPE_comm [CharZero K] (lam : Idx N M → K)
    {E : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0E E) (g : LEE N M) :
    ThetaE lam (lowPE (E * mat K false g.1 - mat K false g.1 * E))
      = ∑ g' : LEE N M,
          coefE (E * mat K false g.1 - mat K false g.1 * E) g'.1
            • ThetaE lam (mat K false g'.1) := by
  obtain ⟨h1, h2, h3⟩ := comm_propsE hE false 0
    (fun i j h => (mat_parity false g.1 i j h).trans g.2.par) (starM_mat false g.1)
    (g.2.deg (K := K)) (fun i => mat_none g.1 i)
  have e := expand_LEE (lowPE (E * mat K false g.1 - mat K false g.1 * E)) (starM_lowPE h1 h3)
    (lowME_lowPE _) (degME_lowPE h2) (lowPE_none h3)
  conv_lhs => rw [e]
  rw [map_sum]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [map_smul, coefE_lowPE g'.2.nl]

/-- **The leading term of `E` on a word.** For an upper triangular matrix `E` of `g_0` and a
word in the even lowering generators with monomial `m`, the leading term of `E · word · vac` is
the symbol of `D_E m + χ_E m`. -/
theorem ThetaE_up_word [CharZero K] (lam : Idx N M → K)
    {E : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0E E) : ∀ L : List (LEE N M),
    ThetaE lam E (repE lam (gprod K false (L.map Subtype.val)) vac)
        - ftm (LpolyE K (DEE E (L.map MvPolynomial.X).prod
            + chiEE lam E • (L.map MvPolynomial.X).prod)) 1
      ∈ Fle K (DVE N M) 0 ((L.length : ℤ) - 1)
  | [] => by
    rw [List.map_nil, gprod_nil, map_one, Module.End.one_apply, ThetaE_up_vac lam hE.up,
      List.map_nil, List.prod_nil, Derivation.map_one_eq_zero, zero_add, map_smul, map_one,
      ftmE_smul_left]
    have : (chiEE lam E • (vac : Fock K (DVE N M) 0)) - chiEE lam E • ftm 1 1 = 0 := sub_self _
    rw [this]
    exact Submodule.zero_mem _
  | g :: L => by
    have ih := ThetaE_up_word lam hE L
    set u := repE lam (gprod K false (L.map Subtype.val)) vac with hu
    set m' : MvPolynomial (LEE N M) K := (L.map MvPolynomial.X).prod with hm'
    set Q' := LpolyE K (DEE E m' + chiEE lam E • m') with hQ'
    have hu_mem : u ∈ Fle K (DVE N M) 0 (L.length : ℤ) := by
      have := word_mem_FleE (K := K) lam (L.map Subtype.val)
      rwa [List.length_map] at this
    have hEu : ThetaE lam E u ∈ Fle K (DVE N M) 0 (L.length : ℤ) := by
      have := opLe_ThetaE_up lam hE.up _ _ hu_mem
      rwa [add_zero] at this
    have hQ_mem : ftm Q' 1 ∈ Fle K (DVE N M) 0 (L.length : ℤ) := by
      have := Submodule.sub_mem _ hEu (Fle_mono (by omega) ih)
      rwa [sub_sub_cancel] at this
    have hgeven : ∀ i j, mat K false g.1 i j ≠ 0 → pvV i j = false :=
      fun i j h => (mat_parity false g.1 i j h).trans g.2.par
    have hgevenE : ∀ i j, mat K false g.1 i j ≠ 0 → pvE i j = false :=
      fun i j h => (mat_parityE false g.1 i j h).trans g.2.par
    -- the word and the monomial
    have e1 : repE lam (gprod K false ((g :: L).map Subtype.val)) vac
        = ThetaE lam (mat K false g.1) u := by
      rw [List.map_cons, gprod_cons, map_mul, repE_gen, Module.End.mul_apply]
    have e2 : ThetaE lam E (ThetaE lam (mat K false g.1) u)
        = ThetaE lam (mat K false g.1) (ThetaE lam E u)
          + ThetaE lam (E * mat K false g.1 - mat K false g.1 * E) u := by
      have := congrArg (fun T : Op K (DVE N M) 0 => T u)
        (ThetaE_comm_even lam false hE.even hgeven)
      simpa only [Module.End.mul_apply, LinearMap.add_apply] using this
    have e3 : ThetaE lam (E * mat K false g.1 - mat K false g.1 * E) u
        = (∑ g' : LEE N M,
            coefE (E * mat K false g.1 - mat K false g.1 * E) g'.1
              • ThetaE lam (mat K false g'.1) u)
          + ThetaE lam (upPE (E * mat K false g.1 - mat K false g.1 * E)) u := by
      conv_lhs => rw [← lowPE_add_upPE (E * mat K false g.1 - mat K false g.1 * E)]
      rw [map_add, LinearMap.add_apply, ThetaE_lowPE_comm lam hE g, LinearMap.sum_apply]
      congr 1
    have e4 : LpolyE K (DEE E ((g :: L).map MvPolynomial.X).prod
          + chiEE lam E • ((g :: L).map MvPolynomial.X).prod)
        = lpolME (mat K false g.1) * Q'
          + (∑ g' : LEE N M,
              coefE (E * mat K false g.1 - mat K false g.1 * E) g'.1
                • lpolME (mat K false g'.1)) * LpolyE K m' := by
      rw [List.map_cons, List.prod_cons, ← hm', Derivation.leibniz, ← LpolyE_DEE_X, hQ',
        ← LpolyE_X, ← map_mul, ← map_mul, ← map_add]
      congr 1
      rw [smul_eq_mul, smul_eq_mul, mul_add, mul_smul_comm]
      ring
    rw [e1, e2, e3, e4, ftmE_add_left, List.length_cons]
    have t1 : ThetaE lam (mat K false g.1) (ThetaE lam E u)
          - ftm (lpolME (mat K false g.1) * Q') 1
        ∈ Fle K (DVE N M) 0 (L.length : ℤ) := by
      have a1 := opLe_ThetaE lam (mat K false g.1) _ _ ih
      have a2 := opLe_ThetaE_sub_ellME lam (g.2.low (K := K)) _ _ hQ_mem
      rw [← ellME_ftm hgevenE]
      have e : ThetaE lam (mat K false g.1) (ThetaE lam E u)
            - ellME (mat K false g.1) (ftm Q' 1)
          = ThetaE lam (mat K false g.1) (ThetaE lam E u - ftm Q' 1)
            + (ThetaE lam (mat K false g.1) - ellME (mat K false g.1)) (ftm Q' 1) := by
        rw [map_sub, LinearMap.sub_apply]
        abel
      rw [e]
      refine Submodule.add_mem _ ?_ ?_
      · have e' : (L.length : ℤ) - 1 + 1 = (L.length : ℤ) := by ring
        rwa [e'] at a1
      · rwa [add_zero] at a2
    have t2 : (∑ g' : LEE N M,
          coefE (E * mat K false g.1 - mat K false g.1 * E) g'.1
            • ThetaE lam (mat K false g'.1) u)
        - ftm ((∑ g' : LEE N M,
            coefE (E * mat K false g.1 - mat K false g.1 * E) g'.1
              • lpolME (mat K false g'.1)) * LpolyE K m') 1
        ∈ Fle K (DVE N M) 0 (L.length : ℤ) := by
      rw [Finset.sum_mul, ftmE_sum_left, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun g' _ => ?_
      rw [smul_mul_assoc, ftmE_smul_left, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      have := word_topE (K := K) lam ((g' :: L).map Subtype.val) (by
        intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact y.2)
      rw [List.map_cons, gprod_cons, map_mul, repE_gen, Module.End.mul_apply, List.map_cons,
        List.prod_cons, LpolyE_list, List.length_cons, List.length_map] at this
      have e' : ((L.length + 1 : ℕ) : ℤ) - 1 = (L.length : ℤ) := by push_cast; ring
      rwa [e'] at this
    have t3 : ThetaE lam (upPE (E * mat K false g.1 - mat K false g.1 * E)) u
        ∈ Fle K (DVE N M) 0 (L.length : ℤ) := by
      have := opLe_ThetaE_up lam (upPE_up (E * mat K false g.1 - mat K false g.1 * E)) _ _
        hu_mem
      rwa [add_zero] at this
    have e5 : ((L.length + 1 : ℕ) : ℤ) - 1 = (L.length : ℤ) := by push_cast; ring
    rw [e5]
    have e6 : ThetaE lam (mat K false g.1) (ThetaE lam E u)
          + ((∑ g' : LEE N M,
              coefE (E * mat K false g.1 - mat K false g.1 * E) g'.1
                • ThetaE lam (mat K false g'.1) u)
            + ThetaE lam (upPE (E * mat K false g.1 - mat K false g.1 * E)) u)
          - (ftm (lpolME (mat K false g.1) * Q') 1
            + ftm ((∑ g' : LEE N M,
              coefE (E * mat K false g.1 - mat K false g.1 * E) g'.1
                • lpolME (mat K false g'.1)) * LpolyE K m') 1)
        = (ThetaE lam (mat K false g.1) (ThetaE lam E u)
            - ftm (lpolME (mat K false g.1) * Q') 1)
          + ((∑ g' : LEE N M,
              coefE (E * mat K false g.1 - mat K false g.1 * E) g'.1
                • ThetaE lam (mat K false g'.1) u)
            - ftm ((∑ g' : LEE N M,
              coefE (E * mat K false g.1 - mat K false g.1 * E) g'.1
                • lpolME (mat K false g'.1)) * LpolyE K m') 1)
          + ThetaE lam (upPE (E * mat K false g.1 - mat K false g.1 * E)) u := by abel
    rw [e6]
    exact Submodule.add_mem _ (Submodule.add_mem _ t1 t2) t3

/-! ### The leading term of `E` on the quantisation of a polynomial -/

theorem ThetaE_up_monomial [CharZero K] (lam : Idx N M → K)
    {E : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0E E) (e : LEE N M →₀ ℕ) :
    ThetaE lam E (repE lam (QuE K (MvPolynomial.monomial e 1)) vac)
        - ftm (LpolyE K (DEE E (MvPolynomial.monomial e 1)
            + chiEE lam E • MvPolynomial.monomial e 1)) 1
      ∈ Fle K (DVE N M) 0 (((e.sum fun _ n => n : ℕ) : ℤ) - 1) := by
  have h := ThetaE_up_word lam hE (Finsupp.toMultiset e).toList
  rw [toList_prod_X, toList_length] at h
  rw [QuE_monomial]
  exact h

/-- **The leading term of `E` on `QuE p · vac`**, for a polynomial of degree at most `k`. -/
theorem ThetaE_up_QuE [CharZero K] (lam : Idx N M → K)
    {E : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0E E) (k : ℕ)
    (p : MvPolynomial (LEE N M) K) (hp : p.totalDegree ≤ k) :
    ThetaE lam E (repE lam (QuE K p) vac)
        - ftm (LpolyE K (DEE E (MvPolynomial.homogeneousComponent k p)
            + chiEE lam E • MvPolynomial.homogeneousComponent k p)) 1
      ∈ Fle K (DVE N M) 0 ((k : ℤ) - 1) := by
  classical
  have e1 : ThetaE lam E (repE lam (QuE K p) vac)
      = ∑ e ∈ p.support, p.coeff e
          • ThetaE lam E (repE lam (QuE K (MvPolynomial.monomial e 1)) vac) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mono_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul]
  have e2 : ftm (LpolyE K (DEE E (MvPolynomial.homogeneousComponent k p)
        + chiEE lam E • MvPolynomial.homogeneousComponent k p)) 1
      = ∑ e ∈ p.support, if e.degree = k then
          p.coeff e • ftm (LpolyE K (DEE E (MvPolynomial.monomial e 1)
            + chiEE lam E • MvPolynomial.monomial e 1)) 1 else 0 := by
    rw [MvPolynomial.homogeneousComponent_apply, map_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib, map_sum, ftmE_sum_left, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [mono_smul, Derivation.map_smul, smul_comm, ← smul_add, map_smul, ftmE_smul_left]
    · rfl
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun e he => ?_
  have hle : (e.sum fun _ n => n) ≤ k := (MvPolynomial.le_totalDegree he).trans hp
  split_ifs with hd
  · rw [← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    have := ThetaE_up_monomial (K := K) lam hE e
    have hd' : (e.sum fun _ n => n) = k := hd
    rwa [hd'] at this
  · rw [sub_zero]
    refine Submodule.smul_mem _ _ ?_
    have h1 := opLe_ThetaE_up lam hE.up _ _ (QuE_monomial_mem (K := K) lam e)
    rw [add_zero] at h1
    refine Fle_mono ?_ h1
    have hd' : (e.sum fun _ n => n) ≠ k := hd
    have : (e.sum fun _ n => n) < k := lt_of_le_of_ne hle hd'
    omega

/-! ### The derivation preserves the degree -/

theorem DEE_X_isHomogeneous (E : Matrix (IdxO N M) (IdxO N M) K) (g : LEE N M) :
    (DEE E (MvPolynomial.X g)).IsHomogeneous 1 := by
  rw [DEE_X]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun g' _ => ?_
  rw [MvPolynomial.smul_eq_C_mul]
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

theorem DEE_list_isHomogeneous (E : Matrix (IdxO N M) (IdxO N M) K) :
    ∀ L : List (LEE N M),
      (DEE E (L.map MvPolynomial.X).prod).IsHomogeneous L.length
  | [] => by
    rw [List.map_nil, List.prod_nil, Derivation.map_one_eq_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _
  | g :: L => by
    rw [List.map_cons, List.prod_cons, Derivation.leibniz, List.length_cons, smul_eq_mul,
      smul_eq_mul]
    refine MvPolynomial.IsHomogeneous.add ?_ ?_
    · have := (MvPolynomial.isHomogeneous_X K g).mul (DEE_list_isHomogeneous E L)
      rwa [add_comm] at this
    · exact (list_prod_X_isHomogeneous L).mul (DEE_X_isHomogeneous E g)

theorem DEE_isHomogeneous (E : Matrix (IdxO N M) (IdxO N M) K)
    {P : MvPolynomial (LEE N M) K} {k : ℕ} (hP : P.IsHomogeneous k) :
    (DEE E P).IsHomogeneous k := by
  classical
  have e := congrArg (DEE E) P.as_sum
  rw [e, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hdeg : d.degree = k := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hd) (hP.coeff_eq_zero h)
  rw [mono_smul, Derivation.map_smul, MvPolynomial.smul_eq_C_mul]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  have := DEE_list_isHomogeneous (K := K) E (Finsupp.toMultiset d).toList
  rw [toList_prod_X, toList_length] at this
  have hdeg' : (d.sum fun _ n => n) = k := hdeg
  rwa [hdeg'] at this

/-! ### The symbol of a vector of degree `-1` -/

/-- The symbol of `∑_c f_c · QuE (P c) · vac`. -/
noncomputable def osymbE (P : LOE N M → MvPolynomial (LEE N M) K) : Fock K (DVE N M) 0 :=
  ∑ c, ellME (mat K false c.1) (ftm (LpolyE K (P c)) 1)

theorem odd_topE (lam : Idx N M → K) {c : Gen N M} (hc : IsLOE c) {k : ℤ}
    {u : Fock K (DVE N M) 0} {P : MvPolynomial (BVar (DVE N M) 0) K}
    (hu : u ∈ Fle K (DVE N M) 0 k) (h : u - ftm P 1 ∈ Fle K (DVE N M) 0 (k - 1)) :
    ThetaE lam (mat K false c) u - ellME (mat K false c) (ftm P 1) ∈ Fle K (DVE N M) 0 k := by
  have e : ThetaE lam (mat K false c) u - ellME (mat K false c) (ftm P 1)
      = (ThetaE lam (mat K false c) - ellME (mat K false c)) u
        + ellME (mat K false c) (u - ftm P 1) := by
    rw [LinearMap.sub_apply, map_sub]
    abel
  rw [e]
  refine Submodule.add_mem _ ?_ ?_
  · have := opLe_ThetaE_sub_ellME lam (hc.low (K := K)) _ _ hu
    rwa [add_zero] at this
  · have := opLe_ellME (mat K false c) _ _ h
    rwa [sub_add_cancel] at this

/-- A vector `∑_c f_c · QuE (p c) · vac` with polynomials of degree at most `k` is its symbol
modulo the vectors of degree at most `k`. -/
theorem osymbE_top (lam : Idx N M → K) (k : ℕ)
    (p : LOE N M → MvPolynomial (LEE N M) K) (hp : ∀ c, (p c).totalDegree ≤ k) :
    (∑ c, ThetaE lam (mat K false c.1) (repE lam (QuE K (p c)) vac))
        - osymbE (fun c => MvPolynomial.homogeneousComponent k (p c))
      ∈ Fle K (DVE N M) 0 (k : ℤ) := by
  unfold osymbE
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun c _ => ?_
  exact odd_topE lam c.2 (Fle_mono (by exact_mod_cast hp c) (QuE_mem_Fle lam (p c)))
    (QuE_top lam k (p c) (hp c))

/-- A symbol of degree `k` that has degree at most `k` (instead of `k + 1`) is zero. -/
theorem osymbE_eq_zero [CharZero K] (k : ℕ)
    (P : LOE N M → MvPolynomial (LEE N M) K) (hP : ∀ c, (P c).IsHomogeneous k)
    (h : osymbE P ∈ Fle K (DVE N M) 0 (k : ℤ)) (c₀ : LOE N M) : P c₀ = 0 := by
  classical
  have hd := opLe_d (K := K)
    ((posVE (leadI c₀.1).1, posVE (leadI c₀.1).2) : Var (DVE N M) 0) _ _ h
  unfold osymbE at hd
  rw [map_sum] at hd
  have e : ∀ c : LOE N M,
      d ((posVE (leadI c₀.1).1, posVE (leadI c₀.1).2) : Var (DVE N M) 0)
        (ellME (mat K false c.1) (ftm (LpolyE K (P c)) 1))
      = if c = c₀ then ftm (LpolyE K (P c)) 1 else 0 := by
    intro c
    rw [d_lead_ellME c.2 c₀.2]
    by_cases hcc : c = c₀
    · rw [ite_pos' hcc, ite_pos' (congrArg Subtype.val hcc)]
    · rw [ite_neg' hcc, ite_neg' (fun h' => hcc (Subtype.ext h'))]
  rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_ite_eq' Finset.univ c₀,
    ite_pos' (Finset.mem_univ _)] at hd
  have e' : (k : ℤ) + -1 = (k : ℤ) - 1 := by ring
  rw [e'] at hd
  have h3 := eq_zero_of_isHomogeneous_of_mem_Fle k _ (LpolyE_isHomogeneous (hP c₀)) hd
  exact LpolyE_injective (h3.trans (map_zero _).symm)

/-! ### The action of `E` on the symbols -/

/-- The coefficients of `ad E` on the odd lowering generators (their leading coefficients are
`1`). -/
def aEE (E : Matrix (IdxO N M) (IdxO N M) K) (c c' : LOE N M) : K :=
  (E * mat K false c'.1 - mat K false c'.1 * E) (leadI c.1).1 (leadI c.1).2

theorem comm_LOE_expand [CharZero K] {E : Matrix (IdxO N M) (IdxO N M) K}
    (hE : IsUp0E E) (c' : LOE N M) :
    E * mat K false c'.1 - mat K false c'.1 * E
      = ∑ c : LOE N M, aEE E c c' • mat K false c.1 := by
  obtain ⟨h1, h2, h3⟩ := comm_propsE hE true (-1)
    (fun i j h => (mat_parity false c'.1 i j h).trans c'.2.par) (starM_mat false c'.1)
    (c'.2.deg (K := K)) (fun i => mat_none c'.1 i)
  exact expand_LOE _ h1 (lowME_of_degME_neg_one h2 h3) h2 h3

theorem osymbE_add (P Q : LOE N M → MvPolynomial (LEE N M) K) :
    osymbE (fun c => P c + Q c) = osymbE P + osymbE Q := by
  unfold osymbE
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_add, ftmE_add_left, map_add]

theorem osymbE_smul (a : K) (P : LOE N M → MvPolynomial (LEE N M) K) :
    osymbE (fun c => a • P c) = a • osymbE P := by
  unfold osymbE
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, ftmE_smul_left, map_smul]

/-- **The action of `E` on a vector of degree `-1`, on symbols.** -/
theorem ThetaE_up_osymbE [CharZero K] (lam : Idx N M → K)
    {E : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0E E) (k : ℕ)
    (p : LOE N M → MvPolynomial (LEE N M) K) (hp : ∀ c, (p c).totalDegree ≤ k) :
    ThetaE lam E (∑ c, ThetaE lam (mat K false c.1) (repE lam (QuE K (p c)) vac))
        - osymbE (fun c => DEE E (MvPolynomial.homogeneousComponent k (p c))
            + chiEE lam E • MvPolynomial.homogeneousComponent k (p c)
            + ∑ c', aEE E c c' • MvPolynomial.homogeneousComponent k (p c'))
      ∈ Fle K (DVE N M) 0 (k : ℤ) := by
  classical
  -- the two families of main terms
  have hu_mem : ∀ c : LOE N M,
      repE lam (QuE K (p c)) vac ∈ Fle K (DVE N M) 0 (k : ℤ) :=
    fun c => Fle_mono (by exact_mod_cast hp c) (QuE_mem_Fle lam (p c))
  have main : ∀ c : LOE N M,
      ThetaE lam E (ThetaE lam (mat K false c.1) (repE lam (QuE K (p c)) vac))
        - (ellME (mat K false c.1) (ftm (LpolyE K
              (DEE E (MvPolynomial.homogeneousComponent k (p c))
                + chiEE lam E • MvPolynomial.homogeneousComponent k (p c))) 1)
            + ∑ c'' : LOE N M, aEE E c'' c • ellME (mat K false c''.1)
                (ftm (LpolyE K (MvPolynomial.homogeneousComponent k (p c))) 1))
      ∈ Fle K (DVE N M) 0 (k : ℤ) := by
    intro c
    set u := repE lam (QuE K (p c)) vac with hu
    have hEu : ThetaE lam E u ∈ Fle K (DVE N M) 0 (k : ℤ) := by
      have := opLe_ThetaE_up lam hE.up _ _ (hu_mem c)
      rwa [add_zero] at this
    have e2 : ThetaE lam E (ThetaE lam (mat K false c.1) u)
        = ThetaE lam (mat K false c.1) (ThetaE lam E u)
          + ∑ c'' : LOE N M, aEE E c'' c • ThetaE lam (mat K false c''.1) u := by
      have := congrArg (fun T : Op K (DVE N M) 0 => T u)
        (ThetaE_comm_even lam true hE.even
          (fun i j h => (mat_parity false c.1 i j h).trans c.2.par))
      simp only [Module.End.mul_apply, LinearMap.add_apply] at this
      rw [this, comm_LOE_expand hE c, map_sum, LinearMap.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun c'' _ => ?_
      rw [map_smul, LinearMap.smul_apply]
    rw [e2]
    have t1 := odd_topE lam c.2 hEu (ThetaE_up_QuE lam hE k (p c) (hp c))
    have t2 : (∑ c'' : LOE N M, aEE E c'' c • ThetaE lam (mat K false c''.1) u)
        - ∑ c'' : LOE N M, aEE E c'' c • ellME (mat K false c''.1)
            (ftm (LpolyE K (MvPolynomial.homogeneousComponent k (p c))) 1)
        ∈ Fle K (DVE N M) 0 (k : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun c'' _ => ?_
      rw [← smul_sub]
      exact Submodule.smul_mem _ _
        (odd_topE lam c''.2 (hu_mem c) (QuE_top lam k (p c) (hp c)))
    have e3 : ∀ (x y a b : Fock K (DVE N M) 0), x + y - (a + b) = (x - a) + (y - b) := by
      intro x y a b
      abel
    rw [e3]
    exact Submodule.add_mem _ t1 t2
  -- reorganise the symbol
  have e : osymbE (fun c => DEE E (MvPolynomial.homogeneousComponent k (p c))
        + chiEE lam E • MvPolynomial.homogeneousComponent k (p c)
        + ∑ c', aEE E c c' • MvPolynomial.homogeneousComponent k (p c'))
      = ∑ c : LOE N M,
          (ellME (mat K false c.1) (ftm (LpolyE K
              (DEE E (MvPolynomial.homogeneousComponent k (p c))
                + chiEE lam E • MvPolynomial.homogeneousComponent k (p c))) 1)
            + ∑ c'' : LOE N M, aEE E c'' c • ellME (mat K false c''.1)
                (ftm (LpolyE K (MvPolynomial.homogeneousComponent k (p c))) 1)) := by
    unfold osymbE
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have e4 : ∀ c : LOE N M,
        ellME (mat K false c.1) (ftm (LpolyE K
            (DEE E (MvPolynomial.homogeneousComponent k (p c))
              + chiEE lam E • MvPolynomial.homogeneousComponent k (p c)
              + ∑ c', aEE E c c' • MvPolynomial.homogeneousComponent k (p c'))) 1)
        = ellME (mat K false c.1) (ftm (LpolyE K
            (DEE E (MvPolynomial.homogeneousComponent k (p c))
              + chiEE lam E • MvPolynomial.homogeneousComponent k (p c))) 1)
          + ∑ c' : LOE N M, aEE E c c' • ellME (mat K false c.1)
              (ftm (LpolyE K (MvPolynomial.homogeneousComponent k (p c'))) 1) := by
      intro c
      rw [map_add (LpolyE K), ftmE_add_left, map_add, map_sum, ftmE_sum_left, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [map_smul, ftmE_smul_left, map_smul]
    rw [Finset.sum_congr rfl fun c _ => e4 c, Finset.sum_add_distrib]
  rw [e, map_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun c _ => main c

/-- **The symbol equations.** If `E` acts on a vector `∑_c f_c · QuE (p c) · vac` by a scalar
`η`, then the components `P_c` of degree `k` of the `p c` satisfy
`D_E P_c + χ_E P_c + ∑_{c'} a_{c,c'} P_{c'} = η P_c`. -/
theorem symE_eq [CharZero K] (lam : Idx N M → K)
    {E : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0E E) (k : ℕ)
    (p : LOE N M → MvPolynomial (LEE N M) K) (hp : ∀ c, (p c).totalDegree ≤ k) (η : K)
    (h : ThetaE lam E (∑ c, ThetaE lam (mat K false c.1) (repE lam (QuE K (p c)) vac))
      = η • ∑ c, ThetaE lam (mat K false c.1) (repE lam (QuE K (p c)) vac))
    (c : LOE N M) :
    DEE E (MvPolynomial.homogeneousComponent k (p c))
        + chiEE lam E • MvPolynomial.homogeneousComponent k (p c)
        + ∑ c', aEE E c c' • MvPolynomial.homogeneousComponent k (p c')
      = η • MvPolynomial.homogeneousComponent k (p c) := by
  classical
  set A : LOE N M → MvPolynomial (LEE N M) K :=
    fun c => DEE E (MvPolynomial.homogeneousComponent k (p c))
      + chiEE lam E • MvPolynomial.homogeneousComponent k (p c)
      + ∑ c', aEE E c c' • MvPolynomial.homogeneousComponent k (p c') with hA
  set B : LOE N M → MvPolynomial (LEE N M) K :=
    fun c => MvPolynomial.homogeneousComponent k (p c) with hB
  have hBh : ∀ c, (B c).IsHomogeneous k :=
    fun c => MvPolynomial.homogeneousComponent_isHomogeneous k (p c)
  have hsm : ∀ (a : K) (P : MvPolynomial (LEE N M) K), P.IsHomogeneous k →
      (a • P).IsHomogeneous k := by
    intro a P hP
    rw [MvPolynomial.smul_eq_C_mul]
    exact hP.C_mul a
  have hAh : ∀ c, (A c).IsHomogeneous k := by
    intro c
    refine ((DEE_isHomogeneous E (hBh c)).add (hsm _ _ (hBh c))).add ?_
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun c' _ => hsm _ _ (hBh c')
  have h1 := ThetaE_up_osymbE lam hE k p hp
  have h2 := osymbE_top lam k p hp
  rw [h] at h1
  have h3 : osymbE (fun c => A c + (-η) • B c) ∈ Fle K (DVE N M) 0 (k : ℤ) := by
    rw [osymbE_add, osymbE_smul]
    have := Submodule.sub_mem _ (Submodule.smul_mem _ η h2) h1
    have e : η • ((∑ c, ThetaE lam (mat K false c.1) (repE lam (QuE K (p c)) vac))
          - osymbE B)
        - (η • (∑ c, ThetaE lam (mat K false c.1) (repE lam (QuE K (p c)) vac))
          - osymbE A)
        = osymbE A + (-η) • osymbE B := by
      rw [smul_sub, neg_smul]
      abel
    rwa [e] at this
  have h4 := osymbE_eq_zero k (fun c => A c + (-η) • B c)
    (fun c => (hAh c).add (hsm _ _ (hBh c))) h3 c
  have h5 : A c + (-η) • B c = 0 := h4
  rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h5
  exact h5

end OddSingularVector
