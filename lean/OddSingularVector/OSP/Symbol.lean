/-
The symbol calculus in the `δ`-degree `-1`.

* `expand_LE`, `expand_LO`: a lower triangular matrix of `osp` of `δ`-degree `0` (resp. `-1`) is the
  combination of the matrices of the even lowering generators of `g_0` (resp. of the odd lowering
  generators) with the coefficients read off at the leading entries.
-/
import OddSingularVector.OSP.Graded

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Expansion of lower triangular matrices of a given degree -/

theorem starM_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (IdxO N M) (IdxO N M) K) :
    starM K (∑ i ∈ s, f i) = ∑ i ∈ s, starM K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, starM_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, starM_add, ih]

theorem IsNL.lowM {odd : Bool} {g : Gen N M} (h : IsNL odd g) : LowM (mat K odd g) := by
  cases g with
  | T a b => exact lowM_T odd h
  | Q a b => exact lowM_Q odd a b
  | Rm a => exact lowM_Rm odd a
  | P a b => exact h.elim
  | Rp a => exact h.elim

theorem gdeg_eq (g : Gen N M) : gdeg g = dO (leadI g).1 - dO (leadI g).2 := rfl

/-- A lower triangular matrix of `osp` of `δ`-degree `k` is a combination of the matrices of the
normalised lowering generators of degree `k`, with the leading entries as coefficients. -/
theorem expand_of_deg [CharZero K] (odd : Bool) (k : ℤ) (hk : k ≠ -2) (P : Gen N M → Prop)
    [DecidablePred P] (hP : ∀ g, P g ↔ IsNL odd g ∧ gdeg g = k)
    (X : Matrix (IdxO N M) (IdxO N M) K) (hs : starM K X = -X) (hl : LowM X) (hd : DegM k X)
    (hz : odd = false → ∀ i : IdxO N M, X none i = 0 ∧ X i none = 0) :
    X = ∑ g : {g : Gen N M // P g}, X (leadI g.1).1 (leadI g.1).2 • mat K odd g.1 := by
  classical
  set Y : Matrix (IdxO N M) (IdxO N M) K :=
    ∑ g : {g : Gen N M // P g}, X (leadI g.1).1 (leadI g.1).2 • mat K odd g.1 with hY
  have hsY : starM K Y = -Y := by
    rw [hY, starM_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [starM_smul, starM_mat, smul_neg]
  have hlY : LowM Y := LowM.sum _ fun g _ => (((hP g.1).mp g.2).1.lowM).smul _
  -- the value of `Y` at the leading entry of a normalised lowering generator
  have lead : ∀ g₀ : Gen N M, IsNL odd g₀ →
      Y (leadI g₀).1 (leadI g₀).2 = X (leadI g₀).1 (leadI g₀).2 := by
    intro g₀ hg₀
    have e : Y (leadI g₀).1 (leadI g₀).2
        = ∑ g : {g : Gen N M // P g},
            if g.1 = g₀ then X (leadI g.1).1 (leadI g.1).2 else 0 := by
      rw [hY, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Matrix.smul_apply, mat_lead odd hg₀ ((hP g.1).mp g.2).1, smul_eq_mul]
      split_ifs
      · rw [mul_one]
      · rw [mul_zero]
    rw [e]
    by_cases hp : P g₀
    · rw [Finset.sum_eq_single (⟨g₀, hp⟩ : {g : Gen N M // P g})]
      · rw [ite_pos' rfl]
      · intro g _ hne
        rw [ite_neg' (fun h => hne (Subtype.ext h))]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hX : X (leadI g₀).1 (leadI g₀).2 = 0 := by
        by_contra hne
        exact hp ((hP g₀).mpr ⟨hg₀, hd _ _ hne⟩)
      rw [hX]
      refine Finset.sum_eq_zero fun g _ => ?_
      rw [ite_neg' (fun h : g.1 = g₀ => hp (h ▸ g.2))]
  have hZ : X - Y = 0 := by
    refine eq_zero_of_lead (X - Y) ?_ (hl.sub hlY) ?_ ?_ ?_ ?_
    · rw [starM_sub, hs, hsY]
      abel
    · intro a b hba
      have := lead (.T a b) hba
      rw [Matrix.sub_apply]
      exact sub_eq_zero.mpr this.symm
    · intro a b hab
      have := lead (.Q a b) hab
      rw [Matrix.sub_apply]
      exact sub_eq_zero.mpr this.symm
    · intro a ha
      have hdeg : dO (some (true, a) : IdxO N M) - dO (some (false, a)) ≠ k := by
        rw [dO_t, dO_f, ite_pos' ha, ite_pos' ha]
        intro h
        apply hk
        rw [← h]
        norm_num
      have hX : X (some (true, a)) (some (false, a)) = 0 := by
        by_contra hne
        exact hdeg (hd _ _ hne)
      have hY0 : Y (some (true, a)) (some (false, a)) = 0 := by
        rw [hY, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun g _ => ?_
        rw [Matrix.smul_apply]
        have : mat K odd g.1 (some (true, a)) (some (false, a)) = 0 := by
          by_contra hne
          have h1 := degM_mat (K := K) odd g.1 _ _ hne
          rw [((hP g.1).mp g.2).2] at h1
          exact hdeg h1
        rw [this, smul_zero]
      rw [Matrix.sub_apply, hX, hY0, sub_zero]
    · intro a
      cases odd with
      | true =>
        have := lead (.Rm a) rfl
        rw [Matrix.sub_apply]
        exact sub_eq_zero.mpr this.symm
      | false =>
        have hY0 : Y (some (true, a)) none = 0 := by
          rw [hY, Matrix.sum_apply]
          refine Finset.sum_eq_zero fun g _ => ?_
          rw [Matrix.smul_apply, (mat_none (K := K) g.1 _).2, smul_zero]
        rw [Matrix.sub_apply, ((hz rfl) _).2, hY0, sub_zero]
  exact sub_eq_zero.mp hZ

theorem isLE_iff (odd : Bool) (g : Gen N M) : IsLE odd g ↔ IsNL odd g ∧ gdeg g = 0 := by
  cases g with
  | T a b =>
    rw [gdeg_T]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := Fin.lt_def.mp h1
      by_cases hb : (b : ℕ) < N
      · rw [ite_pos' (h2 hb), ite_pos' hb, sub_self]
      · have ha : ¬ (a : ℕ) < N := fun ha => hb (lt_trans this ha)
        rw [ite_neg' ha, ite_neg' hb, sub_self]
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun hb => ?_⟩
      by_contra ha
      rw [ite_neg' ha, ite_pos' hb] at h2
      norm_num at h2
  | Q a b =>
    rw [gdeg_Q]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      have := Fin.lt_def.mp h2
      rw [ite_neg' (not_lt.mpr h1), ite_neg' (by omega), sub_self]
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      by_contra ha
      rw [ite_pos' (not_le.mp ha)] at h2
      split_ifs at h2 <;> norm_num at h2
  | Rm a =>
    rw [gdeg_Rm]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [ite_neg' (not_lt.mpr h2), sub_self]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra ha
      rw [ite_pos' (not_le.mp ha)] at h2
      norm_num at h2
  | P a b => exact ⟨fun h => h.elim, fun h => h.1.elim⟩
  | Rp a => exact ⟨fun h => h.elim, fun h => h.1.elim⟩

theorem isLO_iff (odd : Bool) (g : Gen N M) : IsLO odd g ↔ IsNL odd g ∧ gdeg g = -1 := by
  cases g with
  | T a b =>
    rw [gdeg_T]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Fin.lt_def.mpr (lt_of_lt_of_le h1 h2), ?_⟩
      rw [ite_neg' (not_lt.mpr h2), ite_pos' h1]
      norm_num
    · rintro ⟨h1, h2⟩
      have := Fin.lt_def.mp h1
      by_cases ha : (a : ℕ) < N
      · rw [ite_pos' ha, ite_pos' (lt_trans this ha)] at h2
        norm_num at h2
      · by_cases hb : (b : ℕ) < N
        · exact ⟨hb, not_lt.mp ha⟩
        · rw [ite_neg' ha, ite_neg' hb] at h2
          norm_num at h2
  | Q a b =>
    rw [gdeg_Q]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Fin.lt_def.mpr (lt_of_lt_of_le h1 h2), ?_⟩
      rw [ite_pos' h1, ite_neg' (not_lt.mpr h2)]
      norm_num
    · rintro ⟨h1, h2⟩
      have := Fin.lt_def.mp h1
      by_cases ha : (a : ℕ) < N
      · by_cases hb : (b : ℕ) < N
        · rw [ite_pos' ha, ite_pos' hb] at h2
          norm_num at h2
        · exact ⟨ha, not_lt.mp hb⟩
      · have hb : ¬ (b : ℕ) < N := fun hb => ha (lt_trans this hb)
        rw [ite_neg' ha, ite_neg' hb] at h2
        norm_num at h2
  | Rm a =>
    rw [gdeg_Rm]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [ite_pos' h2]; norm_num⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra ha
      rw [ite_neg' ha] at h2
      norm_num at h2
  | P a b => exact ⟨fun h => h.elim, fun h => h.1.elim⟩
  | Rp a => exact ⟨fun h => h.elim, fun h => h.1.elim⟩

/-- A lower triangular matrix of `osp` of `δ`-degree `0` is a combination of the matrices of the
even lowering generators of `g_0`. -/
theorem expand_LE [CharZero K] (odd : Bool) (X : Matrix (IdxO N M) (IdxO N M) K)
    (hs : starM K X = -X) (hl : LowM X) (hd : DegM 0 X)
    (hz : odd = false → ∀ i : IdxO N M, X none i = 0 ∧ X i none = 0) :
    X = ∑ g : LE odd N M, X (leadI g.1).1 (leadI g.1).2 • mat K odd g.1 :=
  expand_of_deg odd 0 (by norm_num) (IsLE odd) (isLE_iff odd) X hs hl hd hz

/-- A matrix of `osp` of `δ`-degree `-1` is a combination of the matrices of the odd lowering
generators. -/
theorem expand_LO [CharZero K] (odd : Bool) (X : Matrix (IdxO N M) (IdxO N M) K)
    (hs : starM K X = -X) (hl : LowM X) (hd : DegM (-1) X)
    (hz : odd = false → ∀ i : IdxO N M, X none i = 0 ∧ X i none = 0) :
    X = ∑ c : LO odd N M, X (leadI c.1).1 (leadI c.1).2 • mat K odd c.1 :=
  expand_of_deg odd (-1) (by norm_num) (IsLO odd) (isLO_iff odd) X hs hl hd hz

/-! ### Upper triangular matrices of `g_0` -/

/-- The hypotheses on a matrix `E`: an even matrix of `osp` of `δ`-degree `0`, upper triangular
(the diagonal is allowed). -/
structure IsUp0 (odd : Bool) (E : Matrix (IdxO N M) (IdxO N M) K) : Prop where
  even : ∀ i j, E i j ≠ 0 → pvV i j = false
  star : starM K E = -E
  deg : DegM 0 E
  up : ∀ i j, E i j ≠ 0 → (posV i : Idx (DV N M) 0) ≤ posV j
  nz : odd = false → ∀ i : IdxO N M, E none i = 0 ∧ E i none = 0

/-- The eigenvalue of an upper triangular matrix on the vacuum. -/
def chiE (lam : Idx N M → K) (E : Matrix (IdxO N M) (IdxO N M) K) : K :=
  ∑ i, E i i * LamV lam (posV i)

theorem Theta_up_vac (lam : Idx N M → K) {E : Matrix (IdxO N M) (IdxO N M) K}
    (hup : ∀ i j, E i j ≠ 0 → (posV i : Idx (DV N M) 0) ≤ posV j) :
    Theta lam E vac = chiE lam E • vac := by
  classical
  rw [Theta_eq_sum, LinearMap.sum_apply]
  unfold chiE
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [LinearMap.smul_apply, rhoV_vac_diag, smul_smul]
  · intro j _ hji
    by_cases h0 : E i j = 0
    · rw [h0, zero_smul, LinearMap.zero_apply]
    · have hle := hup i j h0
      have hne : (posV i : Idx (DV N M) 0) ≠ posV j := fun h => hji (posV_injective h).symm
      rw [LinearMap.smul_apply, rhoV_vac_of_lt lam (Fin.lt_def.mp (lt_of_le_of_ne hle hne)),
        smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem opLe_Theta_up (lam : Idx N M → K) {E : Matrix (IdxO N M) (IdxO N M) K}
    (hup : ∀ i j, E i j ≠ 0 → (posV i : Idx (DV N M) 0) ≤ posV j) :
    OpLe K (DV N M) 0 0 (Theta lam E) := by
  rw [Theta_eq_sum]
  refine OpLe.sum _ fun i _ => OpLe.sum _ fun j _ => ?_
  by_cases h0 : E i j = 0
  · rw [h0, zero_smul]
    exact opLe_zero _
  · exact (opLe_rho_of_le _ (hup i j h0)).smul _

/-- The commutator with an even matrix. -/
theorem Theta_comm_even (lam : Idx N M → K) (q : Bool) {E Y : Matrix (IdxO N M) (IdxO N M) K}
    (hE : ∀ i j, E i j ≠ 0 → pvV i j = false) (hY : ∀ i j, Y i j ≠ 0 → pvV i j = q) :
    Theta lam E * Theta lam Y = Theta lam Y * Theta lam E + Theta lam (E * Y - Y * E) := by
  have h := Theta_bracket lam false q E Y hE hY
  have e : sg K false q = 1 := rfl
  rw [e, one_smul, one_smul] at h
  rw [← h]
  abel

/-- The strictly lower triangular part of a matrix. -/
def lowP (X : Matrix (IdxO N M) (IdxO N M) K) : Matrix (IdxO N M) (IdxO N M) K :=
  fun i j => if (posV j : Idx (DV N M) 0) < posV i then X i j else 0

/-- The upper triangular part of a matrix. -/
def upP (X : Matrix (IdxO N M) (IdxO N M) K) : Matrix (IdxO N M) (IdxO N M) K :=
  fun i j => if (posV j : Idx (DV N M) 0) < posV i then 0 else X i j

theorem lowP_add_upP (X : Matrix (IdxO N M) (IdxO N M) K) : lowP X + upP X = X := by
  ext i j
  rw [Matrix.add_apply]
  unfold lowP upP
  split_ifs
  · rw [add_zero]
  · rw [zero_add]

theorem lowM_lowP (X : Matrix (IdxO N M) (IdxO N M) K) : LowM (lowP X) := by
  intro i j h
  unfold lowP at h
  by_contra hlt
  rw [ite_neg' hlt] at h
  exact h rfl

theorem upP_up (X : Matrix (IdxO N M) (IdxO N M) K) :
    ∀ i j, upP X i j ≠ 0 → (posV i : Idx (DV N M) 0) ≤ posV j := by
  intro i j h
  unfold upP at h
  by_contra hle
  rw [ite_pos' (not_le.mp hle)] at h
  exact h rfl

theorem posV_bar (i : IdxO N M) :
    ((posV (barO i) : Idx (DV N M) 0) : ℕ) = 2 * (N + M) - (posV i : Idx (DV N M) 0) := by
  rcases i with _ | ⟨_ | _, a⟩
  · show N + M = 2 * (N + M) - (N + M)
    omega
  · have := a.isLt
    show 2 * (N + M) - (a : ℕ) = 2 * (N + M) - (a : ℕ)
    rfl
  · have := a.isLt
    show (a : ℕ) = 2 * (N + M) - (2 * (N + M) - (a : ℕ))
    omega

theorem posV_le_two (i : IdxO N M) : ((posV i : Idx (DV N M) 0) : ℕ) ≤ 2 * (N + M) := by
  have := (posV i : Idx (DV N M) 0).isLt
  simp only [DV] at this
  omega

theorem posV_bar_lt (i j : IdxO N M) :
    (posV (barO i) : Idx (DV N M) 0) < posV (barO j) ↔ (posV j : Idx (DV N M) 0) < posV i := by
  have hi := posV_le_two i
  have hj := posV_le_two j
  rw [Fin.lt_def, Fin.lt_def, posV_bar, posV_bar]
  omega

theorem starM_lowP {X : Matrix (IdxO N M) (IdxO N M) K} (hs : starM K X = -X) :
    starM K (lowP X) = -lowP X := by
  ext i j
  rw [starM_apply, Matrix.neg_apply]
  unfold lowP
  by_cases h : (posV j : Idx (DV N M) 0) < posV i
  · rw [ite_pos' ((posV_bar_lt i j).mpr h), ite_pos' h]
    exact starM_entry hs i j
  · rw [ite_neg' (fun h' => h ((posV_bar_lt i j).mp h')), ite_neg' h, mul_zero, neg_zero]

theorem degM_lowP {k : ℤ} {X : Matrix (IdxO N M) (IdxO N M) K} (hd : DegM k X) :
    DegM k (lowP X) := by
  intro i j h
  refine hd i j fun h0 => h ?_
  unfold lowP
  rw [h0]
  split_ifs <;> rfl

theorem lowP_none {X : Matrix (IdxO N M) (IdxO N M) K}
    (hz : ∀ i : IdxO N M, X none i = 0 ∧ X i none = 0) (i : IdxO N M) :
    lowP X none i = 0 ∧ lowP X i none = 0 := by
  unfold lowP
  constructor
  · rw [(hz i).1]
    split_ifs <;> rfl
  · rw [(hz i).2]
    split_ifs <;> rfl

theorem lowP_lead {odd : Bool} {g : Gen N M} (hg : IsNL odd g)
    (X : Matrix (IdxO N M) (IdxO N M) K) :
    lowP X (leadI g).1 (leadI g).2 = X (leadI g).1 (leadI g).2 := by
  have hne : mat ℚ odd g (leadI g).1 (leadI g).2 ≠ 0 := by
    rw [mat_lead odd hg hg, ite_pos' rfl]
    exact one_ne_zero
  have hlt := (hg.lowM (K := ℚ)) _ _ hne
  unfold lowP
  rw [ite_pos' hlt]

/-- The commutator of an upper triangular matrix of `g_0` with a matrix of `osp`. -/
theorem comm_props (odd : Bool) {E Y : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0 odd E)
    (q : Bool) (k : ℤ) (hq : ∀ i j, Y i j ≠ 0 → pvV i j = q) (hs : starM K Y = -Y)
    (hd : DegM k Y) (hz : odd = false → ∀ i : IdxO N M, Y none i = 0 ∧ Y i none = 0) :
    starM K (E * Y - Y * E) = -(E * Y - Y * E) ∧ DegM k (E * Y - Y * E) ∧
      (odd = false → ∀ i : IdxO N M, (E * Y - Y * E) none i = 0 ∧ (E * Y - Y * E) i none = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := starM_sbr false q E Y hE.even hq hE.star hs
    have e : sg K false q = 1 := rfl
    rwa [e, one_smul] at h
  · have h1 := hE.deg.mul hd
    have h2 := hd.mul hE.deg
    rw [zero_add] at h1
    rw [add_zero] at h2
    exact h1.sub h2
  · intro ho i
    constructor
    · rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [(hE.nz ho _).1, (hz ho _).1, zero_mul, Finset.sum_const_zero, sub_zero]
    · rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [(hE.nz ho _).2, (hz ho _).2, mul_zero, Finset.sum_const_zero, sub_zero]

/-! ### The derivation of an upper triangular matrix -/

/-- The derivation of the polynomial ring on the even lowering generators of `g_0` induced by
the adjoint action of `E` on `g_0 / b_0`. -/
noncomputable def DE (odd : Bool) (E : Matrix (IdxO N M) (IdxO N M) K) :
    Derivation K (MvPolynomial (LE odd N M) K) (MvPolynomial (LE odd N M) K) :=
  MvPolynomial.mkDerivation K (fun g => ∑ g' : LE odd N M,
    (E * mat K odd g.1 - mat K odd g.1 * E) (leadI g'.1).1 (leadI g'.1).2 • MvPolynomial.X g')

theorem DE_X (odd : Bool) (E : Matrix (IdxO N M) (IdxO N M) K) (g : LE odd N M) :
    DE odd E (MvPolynomial.X g) = ∑ g' : LE odd N M,
      (E * mat K odd g.1 - mat K odd g.1 * E) (leadI g'.1).1 (leadI g'.1).2
        • MvPolynomial.X g' :=
  MvPolynomial.mkDerivation_X _ _ _

theorem Lpoly_X (odd : Bool) (g : LE odd N M) :
    Lpoly K odd (MvPolynomial.X g) = lpolM (mat K odd g.1) := by
  unfold Lpoly
  rw [MvPolynomial.aeval_X]

theorem Lpoly_DE_X (odd : Bool) (E : Matrix (IdxO N M) (IdxO N M) K) (g : LE odd N M) :
    Lpoly K odd (DE odd E (MvPolynomial.X g)) = ∑ g' : LE odd N M,
      (E * mat K odd g.1 - mat K odd g.1 * E) (leadI g'.1).1 (leadI g'.1).2
        • lpolM (mat K odd g'.1) := by
  rw [DE_X, map_sum]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [map_smul, Lpoly_X]

theorem Lpoly_list (odd : Bool) (L : List (LE odd N M)) :
    ((L.map Subtype.val).map (fun g => lpolM (mat K odd g))).prod
      = Lpoly K odd (L.map MvPolynomial.X).prod := by
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  exact (Lpoly_X odd g).symm

/-- The operator of the lower part of the commutator of `E` with an even lowering generator. -/
theorem Theta_lowP_comm [CharZero K] (odd : Bool) (lam : Idx N M → K)
    {E : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0 odd E) (g : LE odd N M) :
    Theta lam (lowP (E * mat K odd g.1 - mat K odd g.1 * E))
      = ∑ g' : LE odd N M,
          (E * mat K odd g.1 - mat K odd g.1 * E) (leadI g'.1).1 (leadI g'.1).2
            • Theta lam (mat K odd g'.1) := by
  obtain ⟨h1, h2, h3⟩ := comm_props odd hE false 0
    (fun i j h => (mat_parity odd g.1 i j h).trans g.2.par) (starM_mat odd g.1)
    (g.2.deg (K := K)) (by rintro rfl i; exact mat_none g.1 i)
  have e := expand_LE odd (lowP (E * mat K odd g.1 - mat K odd g.1 * E)) (starM_lowP h1)
    (lowM_lowP _) (degM_lowP h2) (fun ho => lowP_none (h3 ho))
  conv_lhs => rw [e]
  rw [map_sum]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [map_smul, lowP_lead g'.2.nl]

/-- **The leading term of `E` on a word.** For an upper triangular matrix `E` of `g_0` and a
word in the even lowering generators with monomial `m`, the leading term of `E · word · vac` is
the symbol of `D_E m + χ_E m`. -/
theorem Theta_up_word [CharZero K] (odd : Bool) (lam : Idx N M → K)
    {E : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0 odd E) : ∀ L : List (LE odd N M),
    Theta lam E (repO odd lam (gprod K odd (L.map Subtype.val)) vac)
        - ftm (Lpoly K odd (DE odd E (L.map MvPolynomial.X).prod
            + chiE lam E • (L.map MvPolynomial.X).prod)) 1
      ∈ Fle K (DV N M) 0 ((L.length : ℤ) - 1)
  | [] => by
    rw [List.map_nil, gprod_nil, map_one, Module.End.one_apply, Theta_up_vac lam hE.up,
      List.map_nil, List.prod_nil, Derivation.map_one_eq_zero, zero_add, map_smul, map_one,
      ftm_smul_left]
    have : (chiE lam E • (vac : Fock K (DV N M) 0)) - chiE lam E • ftm 1 1 = 0 := sub_self _
    rw [this]
    exact Submodule.zero_mem _
  | g :: L => by
    have ih := Theta_up_word odd lam hE L
    set u := repO odd lam (gprod K odd (L.map Subtype.val)) vac with hu
    set m' : MvPolynomial (LE odd N M) K := (L.map MvPolynomial.X).prod with hm'
    set Q' := Lpoly K odd (DE odd E m' + chiE lam E • m') with hQ'
    have hu_mem : u ∈ Fle K (DV N M) 0 (L.length : ℤ) := by
      have := word_mem_Fle (K := K) odd lam (L.map Subtype.val)
      rwa [List.length_map] at this
    have hEu : Theta lam E u ∈ Fle K (DV N M) 0 (L.length : ℤ) := by
      have := opLe_Theta_up lam hE.up _ _ hu_mem
      rwa [add_zero] at this
    have hQ_mem : ftm Q' 1 ∈ Fle K (DV N M) 0 (L.length : ℤ) := by
      have := Submodule.sub_mem _ hEu (Fle_mono (by omega) ih)
      rwa [sub_sub_cancel] at this
    have hgeven : ∀ i j, mat K odd g.1 i j ≠ 0 → pvV i j = false :=
      fun i j h => (mat_parity odd g.1 i j h).trans g.2.par
    -- the word and the monomial
    have e1 : repO odd lam (gprod K odd ((g :: L).map Subtype.val)) vac
        = Theta lam (mat K odd g.1) u := by
      rw [List.map_cons, gprod_cons, map_mul, repO_gen, Module.End.mul_apply]
    have e2 : Theta lam E (Theta lam (mat K odd g.1) u)
        = Theta lam (mat K odd g.1) (Theta lam E u)
          + Theta lam (E * mat K odd g.1 - mat K odd g.1 * E) u := by
      have := congrArg (fun T : Op K (DV N M) 0 => T u)
        (Theta_comm_even lam false hE.even hgeven)
      simpa only [Module.End.mul_apply, LinearMap.add_apply] using this
    have e3 : Theta lam (E * mat K odd g.1 - mat K odd g.1 * E) u
        = (∑ g' : LE odd N M,
            (E * mat K odd g.1 - mat K odd g.1 * E) (leadI g'.1).1 (leadI g'.1).2
              • Theta lam (mat K odd g'.1) u)
          + Theta lam (upP (E * mat K odd g.1 - mat K odd g.1 * E)) u := by
      conv_lhs => rw [← lowP_add_upP (E * mat K odd g.1 - mat K odd g.1 * E)]
      rw [map_add, LinearMap.add_apply, Theta_lowP_comm odd lam hE g, LinearMap.sum_apply]
      congr 1
    have e4 : Lpoly K odd (DE odd E ((g :: L).map MvPolynomial.X).prod
          + chiE lam E • ((g :: L).map MvPolynomial.X).prod)
        = lpolM (mat K odd g.1) * Q'
          + (∑ g' : LE odd N M,
              (E * mat K odd g.1 - mat K odd g.1 * E) (leadI g'.1).1 (leadI g'.1).2
                • lpolM (mat K odd g'.1)) * Lpoly K odd m' := by
      rw [List.map_cons, List.prod_cons, ← hm', Derivation.leibniz, ← Lpoly_DE_X, hQ', ← Lpoly_X,
        ← map_mul, ← map_mul, ← map_add]
      congr 1
      rw [smul_eq_mul, smul_eq_mul, mul_add, mul_smul_comm]
      ring
    rw [e1, e2, e3, e4, ftm_add_left, List.length_cons]
    have t1 : Theta lam (mat K odd g.1) (Theta lam E u) - ftm (lpolM (mat K odd g.1) * Q') 1
        ∈ Fle K (DV N M) 0 (L.length : ℤ) := by
      have a1 := opLe_Theta lam (mat K odd g.1) _ _ ih
      have a2 := opLe_Theta_sub_ellM lam (g.2.low (K := K)) _ _ hQ_mem
      rw [← ellM_ftm hgeven]
      have e : Theta lam (mat K odd g.1) (Theta lam E u) - ellM (mat K odd g.1) (ftm Q' 1)
          = Theta lam (mat K odd g.1) (Theta lam E u - ftm Q' 1)
            + (Theta lam (mat K odd g.1) - ellM (mat K odd g.1)) (ftm Q' 1) := by
        rw [map_sub, LinearMap.sub_apply]
        abel
      rw [e]
      refine Submodule.add_mem _ ?_ ?_
      · have e' : (L.length : ℤ) - 1 + 1 = (L.length : ℤ) := by ring
        rwa [e'] at a1
      · rwa [add_zero] at a2
    have t2 : (∑ g' : LE odd N M,
          (E * mat K odd g.1 - mat K odd g.1 * E) (leadI g'.1).1 (leadI g'.1).2
            • Theta lam (mat K odd g'.1) u)
        - ftm ((∑ g' : LE odd N M,
            (E * mat K odd g.1 - mat K odd g.1 * E) (leadI g'.1).1 (leadI g'.1).2
              • lpolM (mat K odd g'.1)) * Lpoly K odd m') 1
        ∈ Fle K (DV N M) 0 (L.length : ℤ) := by
      rw [Finset.sum_mul, ftm_sum_left, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun g' _ => ?_
      rw [smul_mul_assoc, ftm_smul_left, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      have := word_top (K := K) odd lam ((g' :: L).map Subtype.val) (by
        intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact y.2)
      rw [List.map_cons, gprod_cons, map_mul, repO_gen, Module.End.mul_apply, List.map_cons,
        List.prod_cons, Lpoly_list, List.length_cons, List.length_map] at this
      have e' : ((L.length + 1 : ℕ) : ℤ) - 1 = (L.length : ℤ) := by push_cast; ring
      rwa [e'] at this
    have t3 : Theta lam (upP (E * mat K odd g.1 - mat K odd g.1 * E)) u
        ∈ Fle K (DV N M) 0 (L.length : ℤ) := by
      have := opLe_Theta_up lam (upP_up (E * mat K odd g.1 - mat K odd g.1 * E)) _ _ hu_mem
      rwa [add_zero] at this
    have e5 : ((L.length + 1 : ℕ) : ℤ) - 1 = (L.length : ℤ) := by push_cast; ring
    rw [e5]
    have e6 : Theta lam (mat K odd g.1) (Theta lam E u)
          + ((∑ g' : LE odd N M,
              (E * mat K odd g.1 - mat K odd g.1 * E) (leadI g'.1).1 (leadI g'.1).2
                • Theta lam (mat K odd g'.1) u)
            + Theta lam (upP (E * mat K odd g.1 - mat K odd g.1 * E)) u)
          - (ftm (lpolM (mat K odd g.1) * Q') 1
            + ftm ((∑ g' : LE odd N M,
              (E * mat K odd g.1 - mat K odd g.1 * E) (leadI g'.1).1 (leadI g'.1).2
                • lpolM (mat K odd g'.1)) * Lpoly K odd m') 1)
        = (Theta lam (mat K odd g.1) (Theta lam E u) - ftm (lpolM (mat K odd g.1) * Q') 1)
          + ((∑ g' : LE odd N M,
              (E * mat K odd g.1 - mat K odd g.1 * E) (leadI g'.1).1 (leadI g'.1).2
                • Theta lam (mat K odd g'.1) u)
            - ftm ((∑ g' : LE odd N M,
              (E * mat K odd g.1 - mat K odd g.1 * E) (leadI g'.1).1 (leadI g'.1).2
                • lpolM (mat K odd g'.1)) * Lpoly K odd m') 1)
          + Theta lam (upP (E * mat K odd g.1 - mat K odd g.1 * E)) u := by abel
    rw [e6]
    exact Submodule.add_mem _ (Submodule.add_mem _ t1 t2) t3

/-! ### The leading term of `E` on the quantisation of a polynomial -/

theorem toList_prod_X {σ : Type*} (e : σ →₀ ℕ) :
    ((Finsupp.toMultiset e).toList.map (MvPolynomial.X : σ → MvPolynomial σ K)).prod
      = MvPolynomial.monomial e 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, ← Multiset.prod_coe, ← Multiset.map_coe,
    Multiset.coe_toList, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

theorem toList_length {σ : Type*} (e : σ →₀ ℕ) :
    (Finsupp.toMultiset e).toList.length = e.sum fun _ n => n := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

theorem Theta_up_monomial [CharZero K] (odd : Bool) (lam : Idx N M → K)
    {E : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0 odd E) (e : LE odd N M →₀ ℕ) :
    Theta lam E (repO odd lam (Qu K odd (MvPolynomial.monomial e 1)) vac)
        - ftm (Lpoly K odd (DE odd E (MvPolynomial.monomial e 1)
            + chiE lam E • MvPolynomial.monomial e 1)) 1
      ∈ Fle K (DV N M) 0 (((e.sum fun _ n => n : ℕ) : ℤ) - 1) := by
  have h := Theta_up_word odd lam hE (Finsupp.toMultiset e).toList
  rw [toList_prod_X, toList_length] at h
  rw [Qu_monomial]
  exact h

/-- **The leading term of `E` on `Qu p · vac`**, for a polynomial of degree at most `k`. -/
theorem Theta_up_Qu [CharZero K] (odd : Bool) (lam : Idx N M → K)
    {E : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0 odd E) (k : ℕ)
    (p : MvPolynomial (LE odd N M) K) (hp : p.totalDegree ≤ k) :
    Theta lam E (repO odd lam (Qu K odd p) vac)
        - ftm (Lpoly K odd (DE odd E (MvPolynomial.homogeneousComponent k p)
            + chiE lam E • MvPolynomial.homogeneousComponent k p)) 1
      ∈ Fle K (DV N M) 0 ((k : ℤ) - 1) := by
  classical
  have e1 : Theta lam E (repO odd lam (Qu K odd p) vac)
      = ∑ e ∈ p.support, p.coeff e
          • Theta lam E (repO odd lam (Qu K odd (MvPolynomial.monomial e 1)) vac) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mono_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul]
  have e2 : ftm (Lpoly K odd (DE odd E (MvPolynomial.homogeneousComponent k p)
        + chiE lam E • MvPolynomial.homogeneousComponent k p)) 1
      = ∑ e ∈ p.support, if e.degree = k then
          p.coeff e • ftm (Lpoly K odd (DE odd E (MvPolynomial.monomial e 1)
            + chiE lam E • MvPolynomial.monomial e 1)) 1 else 0 := by
    rw [MvPolynomial.homogeneousComponent_apply, map_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib, map_sum, ftm_sum_left, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [mono_smul, Derivation.map_smul, smul_comm, ← smul_add, map_smul, ftm_smul_left]
    · rfl
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun e he => ?_
  have hle : (e.sum fun _ n => n) ≤ k := (MvPolynomial.le_totalDegree he).trans hp
  split_ifs with hd
  · rw [← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    have := Theta_up_monomial (K := K) odd lam hE e
    have hd' : (e.sum fun _ n => n) = k := hd
    rwa [hd'] at this
  · rw [sub_zero]
    refine Submodule.smul_mem _ _ ?_
    have h1 := opLe_Theta_up lam hE.up _ _ (Qu_monomial_mem (K := K) odd lam e)
    rw [add_zero] at h1
    refine Fle_mono ?_ h1
    have hd' : (e.sum fun _ n => n) ≠ k := hd
    have : (e.sum fun _ n => n) < k := lt_of_le_of_ne hle hd'
    omega

/-! ### The derivation preserves the degree -/

theorem DE_X_isHomogeneous (odd : Bool) (E : Matrix (IdxO N M) (IdxO N M) K) (g : LE odd N M) :
    (DE odd E (MvPolynomial.X g)).IsHomogeneous 1 := by
  rw [DE_X]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun g' _ => ?_
  rw [MvPolynomial.smul_eq_C_mul]
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

theorem list_prod_X_isHomogeneous {σ : Type*} : ∀ L : List σ,
    ((L.map (MvPolynomial.X : σ → MvPolynomial σ K)).prod).IsHomogeneous L.length
  | [] => by
    rw [List.map_nil, List.prod_nil]
    exact MvPolynomial.isHomogeneous_one _ _
  | g :: L => by
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact (MvPolynomial.isHomogeneous_X K g).mul (list_prod_X_isHomogeneous L)

theorem DE_list_isHomogeneous (odd : Bool) (E : Matrix (IdxO N M) (IdxO N M) K) :
    ∀ L : List (LE odd N M),
      (DE odd E (L.map MvPolynomial.X).prod).IsHomogeneous L.length
  | [] => by
    rw [List.map_nil, List.prod_nil, Derivation.map_one_eq_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _
  | g :: L => by
    rw [List.map_cons, List.prod_cons, Derivation.leibniz, List.length_cons, smul_eq_mul,
      smul_eq_mul]
    refine MvPolynomial.IsHomogeneous.add ?_ ?_
    · have := (MvPolynomial.isHomogeneous_X K g).mul (DE_list_isHomogeneous odd E L)
      rwa [add_comm] at this
    · exact (list_prod_X_isHomogeneous L).mul (DE_X_isHomogeneous odd E g)

theorem DE_isHomogeneous (odd : Bool) (E : Matrix (IdxO N M) (IdxO N M) K)
    {P : MvPolynomial (LE odd N M) K} {k : ℕ} (hP : P.IsHomogeneous k) :
    (DE odd E P).IsHomogeneous k := by
  classical
  have e := congrArg (DE odd E) P.as_sum
  rw [e, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hdeg : d.degree = k := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hd) (hP.coeff_eq_zero h)
  rw [mono_smul, Derivation.map_smul, MvPolynomial.smul_eq_C_mul]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  have := DE_list_isHomogeneous (K := K) odd E (Finsupp.toMultiset d).toList
  rw [toList_prod_X, toList_length] at this
  have hdeg' : (d.sum fun _ n => n) = k := hdeg
  rwa [hdeg'] at this

/-! ### The symbol of a vector of degree `-1` -/

/-- The symbol of `∑_c f_c · Qu (P c) · vac`. -/
noncomputable def osymb (odd : Bool) (P : LO odd N M → MvPolynomial (LE odd N M) K) :
    Fock K (DV N M) 0 :=
  ∑ c, ellM (mat K odd c.1) (ftm (Lpoly K odd (P c)) 1)

theorem odd_top (odd : Bool) (lam : Idx N M → K) {c : Gen N M} (hc : IsLO odd c) {k : ℤ}
    {u : Fock K (DV N M) 0} {P : MvPolynomial (BVar (DV N M) 0) K}
    (hu : u ∈ Fle K (DV N M) 0 k) (h : u - ftm P 1 ∈ Fle K (DV N M) 0 (k - 1)) :
    Theta lam (mat K odd c) u - ellM (mat K odd c) (ftm P 1) ∈ Fle K (DV N M) 0 k := by
  have e : Theta lam (mat K odd c) u - ellM (mat K odd c) (ftm P 1)
      = (Theta lam (mat K odd c) - ellM (mat K odd c)) u
        + ellM (mat K odd c) (u - ftm P 1) := by
    rw [LinearMap.sub_apply, map_sub]
    abel
  rw [e]
  refine Submodule.add_mem _ ?_ ?_
  · have := opLe_Theta_sub_ellM lam (hc.low (K := K)) _ _ hu
    rwa [add_zero] at this
  · have := opLe_ellM (mat K odd c) _ _ h
    rwa [sub_add_cancel] at this

/-- A vector `∑_c f_c · Qu (p c) · vac` with polynomials of degree at most `k` is its symbol
modulo the vectors of degree at most `k`. -/
theorem osymb_top (odd : Bool) (lam : Idx N M → K) (k : ℕ)
    (p : LO odd N M → MvPolynomial (LE odd N M) K) (hp : ∀ c, (p c).totalDegree ≤ k) :
    (∑ c, Theta lam (mat K odd c.1) (repO odd lam (Qu K odd (p c)) vac))
        - osymb odd (fun c => MvPolynomial.homogeneousComponent k (p c))
      ∈ Fle K (DV N M) 0 (k : ℤ) := by
  unfold osymb
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun c _ => ?_
  exact odd_top odd lam c.2 (Fle_mono (by exact_mod_cast hp c) (Qu_mem_Fle odd lam (p c)))
    (Qu_top odd lam k (p c) (hp c))

/-- A symbol of degree `k` that has degree at most `k` (instead of `k + 1`) is zero. -/
theorem osymb_eq_zero [CharZero K] (odd : Bool) (k : ℕ)
    (P : LO odd N M → MvPolynomial (LE odd N M) K) (hP : ∀ c, (P c).IsHomogeneous k)
    (h : osymb odd P ∈ Fle K (DV N M) 0 (k : ℤ)) (c₀ : LO odd N M) : P c₀ = 0 := by
  classical
  have hd := opLe_d (K := K) ((posV (leadI c₀.1).1, posV (leadI c₀.1).2) : Var (DV N M) 0) _ _ h
  unfold osymb at hd
  rw [map_sum] at hd
  have e : ∀ c : LO odd N M,
      d ((posV (leadI c₀.1).1, posV (leadI c₀.1).2) : Var (DV N M) 0)
        (ellM (mat K odd c.1) (ftm (Lpoly K odd (P c)) 1))
      = if c = c₀ then ftm (Lpoly K odd (P c)) 1 else 0 := by
    intro c
    rw [d_lead_ellM odd c.2 c₀.2]
    by_cases hcc : c = c₀
    · rw [ite_pos' hcc, ite_pos' (congrArg Subtype.val hcc)]
    · rw [ite_neg' hcc, ite_neg' (fun h' => hcc (Subtype.ext h'))]
  rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_ite_eq' Finset.univ c₀,
    ite_pos' (Finset.mem_univ _)] at hd
  have e' : (k : ℤ) + -1 = (k : ℤ) - 1 := by ring
  rw [e'] at hd
  have h3 := eq_zero_of_isHomogeneous_of_mem_Fle k _ (Lpoly_isHomogeneous odd (hP c₀)) hd
  exact Lpoly_injective odd (h3.trans (map_zero _).symm)

/-! ### The action of `E` on the symbols -/

/-- The coefficients of `ad E` on the odd lowering generators. -/
def aE (odd : Bool) (E : Matrix (IdxO N M) (IdxO N M) K) (c c' : LO odd N M) : K :=
  (E * mat K odd c'.1 - mat K odd c'.1 * E) (leadI c.1).1 (leadI c.1).2

theorem lowM_of_degM_neg_one {X : Matrix (IdxO N M) (IdxO N M) K} (hd : DegM (-1) X) :
    LowM X := by
  intro i j h
  have d := hd i j h
  rcases i with _ | ⟨_ | _, a⟩ <;> rcases j with _ | ⟨_ | _, b⟩
  · rw [dO_n] at d
    norm_num at d
  · exact posV_lt_nf b
  · rw [dO_n, dO_t] at d
    split_ifs at d <;> norm_num at d
  · rw [dO_f, dO_n] at d
    split_ifs at d <;> norm_num at d
  · rw [dO_f, dO_f] at d
    refine (posV_lt_ff a b).mpr (Fin.lt_def.mpr ?_)
    by_cases ha : (a : ℕ) < N
    · rw [ite_pos' ha] at d
      split_ifs at d <;> norm_num at d
    · by_cases hb : (b : ℕ) < N
      · omega
      · rw [ite_neg' ha, ite_neg' hb] at d
        norm_num at d
  · rw [dO_f, dO_t] at d
    split_ifs at d <;> norm_num at d
  · exact posV_lt_tn a
  · exact posV_lt_tf a b
  · rw [dO_t, dO_t] at d
    refine (posV_lt_tt a b).mpr (Fin.lt_def.mpr ?_)
    by_cases ha : (a : ℕ) < N
    · by_cases hb : (b : ℕ) < N
      · rw [ite_pos' ha, ite_pos' hb] at d
        norm_num at d
      · omega
    · rw [ite_neg' ha] at d
      split_ifs at d <;> norm_num at d

theorem comm_LO_expand [CharZero K] (odd : Bool) {E : Matrix (IdxO N M) (IdxO N M) K}
    (hE : IsUp0 odd E) (c' : LO odd N M) :
    E * mat K odd c'.1 - mat K odd c'.1 * E
      = ∑ c : LO odd N M, aE odd E c c' • mat K odd c.1 := by
  obtain ⟨h1, h2, h3⟩ := comm_props odd hE true (-1)
    (fun i j h => (mat_parity odd c'.1 i j h).trans c'.2.par) (starM_mat odd c'.1)
    (c'.2.deg (K := K)) (by rintro rfl i; exact mat_none c'.1 i)
  exact expand_LO odd _ h1 (lowM_of_degM_neg_one h2) h2 h3

theorem osymb_add (odd : Bool) (P Q : LO odd N M → MvPolynomial (LE odd N M) K) :
    osymb odd (fun c => P c + Q c) = osymb odd P + osymb odd Q := by
  unfold osymb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_add, ftm_add_left, map_add]

theorem osymb_smul (odd : Bool) (a : K) (P : LO odd N M → MvPolynomial (LE odd N M) K) :
    osymb odd (fun c => a • P c) = a • osymb odd P := by
  unfold osymb
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, ftm_smul_left, map_smul]

/-- **The action of `E` on a vector of degree `-1`, on symbols.** -/
theorem Theta_up_osymb [CharZero K] (odd : Bool) (lam : Idx N M → K)
    {E : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0 odd E) (k : ℕ)
    (p : LO odd N M → MvPolynomial (LE odd N M) K) (hp : ∀ c, (p c).totalDegree ≤ k) :
    Theta lam E (∑ c, Theta lam (mat K odd c.1) (repO odd lam (Qu K odd (p c)) vac))
        - osymb odd (fun c => DE odd E (MvPolynomial.homogeneousComponent k (p c))
            + chiE lam E • MvPolynomial.homogeneousComponent k (p c)
            + ∑ c', aE odd E c c' • MvPolynomial.homogeneousComponent k (p c'))
      ∈ Fle K (DV N M) 0 (k : ℤ) := by
  classical
  -- the two families of main terms
  have hu_mem : ∀ c : LO odd N M,
      repO odd lam (Qu K odd (p c)) vac ∈ Fle K (DV N M) 0 (k : ℤ) :=
    fun c => Fle_mono (by exact_mod_cast hp c) (Qu_mem_Fle odd lam (p c))
  have main : ∀ c : LO odd N M,
      Theta lam E (Theta lam (mat K odd c.1) (repO odd lam (Qu K odd (p c)) vac))
        - (ellM (mat K odd c.1) (ftm (Lpoly K odd
              (DE odd E (MvPolynomial.homogeneousComponent k (p c))
                + chiE lam E • MvPolynomial.homogeneousComponent k (p c))) 1)
            + ∑ c'' : LO odd N M, aE odd E c'' c • ellM (mat K odd c''.1)
                (ftm (Lpoly K odd (MvPolynomial.homogeneousComponent k (p c))) 1))
      ∈ Fle K (DV N M) 0 (k : ℤ) := by
    intro c
    set u := repO odd lam (Qu K odd (p c)) vac with hu
    have hEu : Theta lam E u ∈ Fle K (DV N M) 0 (k : ℤ) := by
      have := opLe_Theta_up lam hE.up _ _ (hu_mem c)
      rwa [add_zero] at this
    have e2 : Theta lam E (Theta lam (mat K odd c.1) u)
        = Theta lam (mat K odd c.1) (Theta lam E u)
          + ∑ c'' : LO odd N M, aE odd E c'' c • Theta lam (mat K odd c''.1) u := by
      have := congrArg (fun T : Op K (DV N M) 0 => T u)
        (Theta_comm_even lam true hE.even
          (fun i j h => (mat_parity odd c.1 i j h).trans c.2.par))
      simp only [Module.End.mul_apply, LinearMap.add_apply] at this
      rw [this, comm_LO_expand odd hE c, map_sum, LinearMap.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun c'' _ => ?_
      rw [map_smul, LinearMap.smul_apply]
    rw [e2]
    have t1 := odd_top odd lam c.2 hEu (Theta_up_Qu odd lam hE k (p c) (hp c))
    have t2 : (∑ c'' : LO odd N M, aE odd E c'' c • Theta lam (mat K odd c''.1) u)
        - ∑ c'' : LO odd N M, aE odd E c'' c • ellM (mat K odd c''.1)
            (ftm (Lpoly K odd (MvPolynomial.homogeneousComponent k (p c))) 1)
        ∈ Fle K (DV N M) 0 (k : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun c'' _ => ?_
      rw [← smul_sub]
      exact Submodule.smul_mem _ _
        (odd_top odd lam c''.2 (hu_mem c) (Qu_top odd lam k (p c) (hp c)))
    have e3 : ∀ (x y a b : Fock K (DV N M) 0), x + y - (a + b) = (x - a) + (y - b) := by
      intro x y a b
      abel
    rw [e3]
    exact Submodule.add_mem _ t1 t2
  -- reorganise the symbol
  have e : osymb odd (fun c => DE odd E (MvPolynomial.homogeneousComponent k (p c))
        + chiE lam E • MvPolynomial.homogeneousComponent k (p c)
        + ∑ c', aE odd E c c' • MvPolynomial.homogeneousComponent k (p c'))
      = ∑ c : LO odd N M,
          (ellM (mat K odd c.1) (ftm (Lpoly K odd
              (DE odd E (MvPolynomial.homogeneousComponent k (p c))
                + chiE lam E • MvPolynomial.homogeneousComponent k (p c))) 1)
            + ∑ c'' : LO odd N M, aE odd E c'' c • ellM (mat K odd c''.1)
                (ftm (Lpoly K odd (MvPolynomial.homogeneousComponent k (p c))) 1)) := by
    unfold osymb
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have e4 : ∀ c : LO odd N M,
        ellM (mat K odd c.1) (ftm (Lpoly K odd
            (DE odd E (MvPolynomial.homogeneousComponent k (p c))
              + chiE lam E • MvPolynomial.homogeneousComponent k (p c)
              + ∑ c', aE odd E c c' • MvPolynomial.homogeneousComponent k (p c'))) 1)
        = ellM (mat K odd c.1) (ftm (Lpoly K odd
            (DE odd E (MvPolynomial.homogeneousComponent k (p c))
              + chiE lam E • MvPolynomial.homogeneousComponent k (p c))) 1)
          + ∑ c' : LO odd N M, aE odd E c c' • ellM (mat K odd c.1)
              (ftm (Lpoly K odd (MvPolynomial.homogeneousComponent k (p c'))) 1) := by
      intro c
      rw [map_add (Lpoly K odd), ftm_add_left, map_add, map_sum, ftm_sum_left, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [map_smul, ftm_smul_left, map_smul]
    rw [Finset.sum_congr rfl fun c _ => e4 c, Finset.sum_add_distrib]
  rw [e, map_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun c _ => main c

/-- **The symbol equations.** If `E` acts on a vector `∑_c f_c · Qu (p c) · vac` by a scalar
`η`, then the components `P_c` of degree `k` of the `p c` satisfy
`D_E P_c + χ_E P_c + ∑_{c'} a_{c,c'} P_{c'} = η P_c`. -/
theorem sym_eq [CharZero K] (odd : Bool) (lam : Idx N M → K)
    {E : Matrix (IdxO N M) (IdxO N M) K} (hE : IsUp0 odd E) (k : ℕ)
    (p : LO odd N M → MvPolynomial (LE odd N M) K) (hp : ∀ c, (p c).totalDegree ≤ k) (η : K)
    (h : Theta lam E (∑ c, Theta lam (mat K odd c.1) (repO odd lam (Qu K odd (p c)) vac))
      = η • ∑ c, Theta lam (mat K odd c.1) (repO odd lam (Qu K odd (p c)) vac))
    (c : LO odd N M) :
    DE odd E (MvPolynomial.homogeneousComponent k (p c))
        + chiE lam E • MvPolynomial.homogeneousComponent k (p c)
        + ∑ c', aE odd E c c' • MvPolynomial.homogeneousComponent k (p c')
      = η • MvPolynomial.homogeneousComponent k (p c) := by
  classical
  set A : LO odd N M → MvPolynomial (LE odd N M) K :=
    fun c => DE odd E (MvPolynomial.homogeneousComponent k (p c))
      + chiE lam E • MvPolynomial.homogeneousComponent k (p c)
      + ∑ c', aE odd E c c' • MvPolynomial.homogeneousComponent k (p c') with hA
  set B : LO odd N M → MvPolynomial (LE odd N M) K :=
    fun c => MvPolynomial.homogeneousComponent k (p c) with hB
  have hBh : ∀ c, (B c).IsHomogeneous k :=
    fun c => MvPolynomial.homogeneousComponent_isHomogeneous k (p c)
  have hsm : ∀ (a : K) (P : MvPolynomial (LE odd N M) K), P.IsHomogeneous k →
      (a • P).IsHomogeneous k := by
    intro a P hP
    rw [MvPolynomial.smul_eq_C_mul]
    exact hP.C_mul a
  have hAh : ∀ c, (A c).IsHomogeneous k := by
    intro c
    refine ((DE_isHomogeneous odd E (hBh c)).add (hsm _ _ (hBh c))).add ?_
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun c' _ => hsm _ _ (hBh c')
  have h1 := Theta_up_osymb odd lam hE k p hp
  have h2 := osymb_top odd lam k p hp
  rw [h] at h1
  have h3 : osymb odd (fun c => A c + (-η) • B c) ∈ Fle K (DV N M) 0 (k : ℤ) := by
    rw [osymb_add, osymb_smul]
    have := Submodule.sub_mem _ (Submodule.smul_mem _ η h2) h1
    have e : η • ((∑ c, Theta lam (mat K odd c.1) (repO odd lam (Qu K odd (p c)) vac))
          - osymb odd B)
        - (η • (∑ c, Theta lam (mat K odd c.1) (repO odd lam (Qu K odd (p c)) vac))
          - osymb odd A)
        = osymb odd A + (-η) • osymb odd B := by
      rw [smul_sub, neg_smul]
      abel
    rwa [e] at this
  have h4 := osymb_eq_zero odd k (fun c => A c + (-η) • B c)
    (fun c => (hAh c).add (hsm _ _ (hBh c))) h3 c
  have h5 : A c + (-η) • B c = 0 := h4
  rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h5
  exact h5

end OddSingularVector
