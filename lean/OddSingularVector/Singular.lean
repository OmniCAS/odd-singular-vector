/-
Theorem 1 of Liu–Luo–Wang, first half: for a `β`-atypical weight `λ` the vector `S_{-β} v` is
annihilated by `n⁺` and has weight `λ - β`, for every vector `v` of weight `λ` annihilated by `n⁺`
in any `U(gl(m|n))`-module.

The proof does not regroup the sum over subsets as the paper does. With `c` the scalars (3)–(4) put

  `h_p^x = E_{x,p} v`,   `h_{r+1}^x = c_{r+1} h_r^x + E_{x,r+1} h_r^{r+1}`   (`x > r + 1`),

so that `S v = h_{q-1}^q` (`Recursion.lean`). By induction on `r` (structure `Stage`):

* `low`:  `E_{j,j+1} h_r^x = 0` for `j < r`;
* `mid`:  `E_{r,r+1} h_r^{r+1} = κ_r h_{r-1}^r`, and `mid'`: `E_{r,r+1} h_r^x = ∓ E_{x,r+1} h_{r-1}^r`
  for `x > r + 1`;
* `high`: `E_{j,j+1} h_r^x = [x = j+1] h_r^j` for `j > r`.

The scalars enter through two identities: `kappa_step` (used in `low`) and `kappa_last`
(`κ_{q-1} = 0`); atypicality is used exactly when the odd simple root is involved.
-/
import OddSingularVector.Recursion

namespace OddSingularVector

universe u v

variable {K : Type u} [Field K] {m n : ℕ}

/-! ### Signs -/

theorem ite_pos' {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem sgn_diag_left (i a b : Idx m n) : sgn K i i a b = 1 := by
  unfold sgn
  simp

theorem sgn_far {r r' x : Idx m n} (h : (r' : ℕ) = r + 1) (hx : (r' : ℕ) < x) :
    sgn K r r' x r' = 1 := by
  unfold sgn
  rw [ite_neg']
  rintro ⟨h1, h2⟩
  have hr : (r : ℕ) < m ∧ m ≤ (r' : ℕ) := by
    by_contra hcon
    exact h1 ⟨fun _ => by omega, fun _ => by omega⟩
  exact h2 ⟨fun _ => by omega, fun _ => by omega⟩

theorem sgn_far' {r r' x : Idx m n} (h : (r' : ℕ) = r + 1) (hx : (r' : ℕ) < x) :
    sgn K r r' x r = sgn K r r' r' r := by
  unfold sgn
  have e : (¬((r : ℕ) < m ↔ (r' : ℕ) < m) ∧ ¬((x : ℕ) < m ↔ (r : ℕ) < m)) ↔
      (¬((r : ℕ) < m ↔ (r' : ℕ) < m) ∧ ¬((r' : ℕ) < m ↔ (r : ℕ) < m)) := by
    constructor
    · rintro ⟨h1, -⟩
      have hr : (r : ℕ) < m ∧ m ≤ (r' : ℕ) := by
        by_contra hcon
        exact h1 ⟨fun _ => by omega, fun _ => by omega⟩
      exact ⟨h1, fun hh => by have := hh.mpr hr.1; omega⟩
    · rintro ⟨h1, -⟩
      have hr : (r : ℕ) < m ∧ m ≤ (r' : ℕ) := by
        by_contra hcon
        exact h1 ⟨fun _ => by omega, fun _ => by omega⟩
      exact ⟨h1, fun hh => by have := hh.mpr hr.1; omega⟩
  rw [if_congr e rfl rfl]

theorem sgn_adj_eq_one {r r' : Idx m n} (h : (r' : ℕ) = r + 1)
    (h' : (r' : ℕ) < m ∨ m ≤ (r : ℕ)) : sgn K r r' r' r = 1 := by
  unfold sgn
  rw [ite_neg']
  rintro ⟨h1, -⟩
  exact h1 ⟨fun _ => by omega, fun _ => by omega⟩

theorem sgn_adj_eq_neg {r r' : Idx m n} (h1 : (r : ℕ) < m) (h2 : m ≤ (r' : ℕ)) :
    sgn K r r' r' r = -1 := by
  unfold sgn
  rw [ite_pos']
  exact ⟨fun hh => by have := hh.mp h1; omega, fun hh => by have := hh.mpr h1; omega⟩

/-! ### The scalar `κ` -/

/-- `κ_r = c_r + λ_r + 1 ∓ λ_{r+1}` (`+` exactly when `E_{r,r+1}` is odd). -/
def kappa (lam : Idx m n → K) (p q r r' : Idx m n) : K :=
  cCoeff lam p q r + lam r + 1 - sgn K r r' r' r * lam r'

theorem cCoeff_self (lam : Idx m n → K) (p q : Idx m n) (hp : (p : ℕ) < m) :
    cCoeff lam p q p = -1 := by
  unfold cCoeff
  rw [ite_pos' hp]
  ring

theorem kappa_step (lam : Idx m n → K) (p q r r' : Idx m n) (hat : Atypical lam p q)
    (h : (r' : ℕ) = r + 1) :
    kappa lam p q r r' = sgn K r r' r' r * cCoeff lam p q r' := by
  have hc : ((r' : ℕ) : K) = ((r : ℕ) : K) + 1 := by rw [h, Nat.cast_add, Nat.cast_one]
  unfold kappa
  by_cases b : (r' : ℕ) < m
  · have a : (r : ℕ) < m := by omega
    rw [sgn_adj_eq_one h (Or.inl b)]
    unfold cCoeff
    rw [ite_pos' a, ite_pos' b, hc]
    ring
  · by_cases a : (r : ℕ) < m
    · rw [sgn_adj_eq_neg a (by omega)]
      have h0 : (r : ℕ) + 1 = m := by omega
      have hm : ((r : ℕ) : K) + 1 = (m : K) := by
        have := congrArg (Nat.cast : ℕ → K) h0
        push_cast at this
        exact this
      unfold cCoeff
      rw [ite_pos' a, ite_neg' b, hc]
      unfold Atypical at hat
      linear_combination hat + 2 * hm
    · rw [sgn_adj_eq_one h (Or.inr (by omega))]
      unfold cCoeff
      rw [ite_neg' a, ite_neg' b, hc]
      ring

theorem kappa_last (lam : Idx m n → K) (p q r : Idx m n) (hq : m ≤ (q : ℕ))
    (hat : Atypical lam p q) (h : (q : ℕ) = r + 1) :
    kappa lam p q r q = 0 := by
  have hc : ((q : ℕ) : K) = ((r : ℕ) : K) + 1 := by rw [h, Nat.cast_add, Nat.cast_one]
  unfold kappa
  by_cases a : (r : ℕ) < m
  · rw [sgn_adj_eq_neg a hq]
    have h0 : (r : ℕ) + 1 = m := by omega
    have hm : ((r : ℕ) : K) + 1 = (m : K) := by
      have := congrArg (Nat.cast : ℕ → K) h0
      push_cast at this
      exact this
    unfold cCoeff
    rw [ite_pos' a]
    unfold Atypical at hat
    linear_combination hat + 2 * hm + hc
  · rw [sgn_adj_eq_one h (Or.inr (by omega))]
    unfold cCoeff
    rw [ite_neg' a, hc]
    ring

theorem shift_right (lam : Idx m n → K) {p x : Idx m n} (h : x ≠ p) :
    shift lam p x x = lam x + 1 := by
  unfold shift
  rw [ite_neg' h, ite_pos' rfl]
  ring

theorem shift_other (lam : Idx m n → K) {p x i : Idx m n} (h : i ≠ p) (h' : i ≠ x) :
    shift lam p x i = lam i := by
  unfold shift
  rw [ite_neg' h, ite_neg' h']
  ring

section Module

set_option linter.unusedSectionVars false

variable {M : Type v} [AddCommGroup M] [Module (U K m n) M] [Module K M]
  [IsScalarTower K (U K m n) M]

/-! ### Weights -/

theorem HasWeight.add {mu : Idx m n → K} {w w' : M} (h : HasWeight K mu w)
    (h' : HasWeight K mu w') : HasWeight K mu (w + w') := by
  rw [hasWeight_iff] at *
  intro i
  rw [smul_add, h i, h' i, smul_add]

theorem HasWeight.smul {mu : Idx m n → K} {w : M} (h : HasWeight K mu w) (a : K) :
    HasWeight K mu (a • w) := by
  rw [hasWeight_iff] at *
  intro i
  rw [smul_comm', h i, smul_comm]

theorem HasWeight.congr {mu mu' : Idx m n → K} {w : M} (h : HasWeight K mu w)
    (e : ∀ i, mu i = mu' i) : HasWeight K mu' w := by
  rw [hasWeight_iff] at *
  intro i
  rw [h i, e i]

/-- A vector annihilated by the simple root vectors `E_{j,j+1}` is annihilated by `n⁺`. -/
theorem isPrimitive_of_simple (w : M)
    (h : ∀ j j' : Idx m n, (j' : ℕ) = j + 1 → E K j j' • w = 0) : IsPrimitive K m n w := by
  have key : ∀ d : ℕ, ∀ i j : Idx m n, (j : ℕ) = i + d + 1 → E K i j • w = 0 := by
    intro d
    induction d with
    | zero => intro i j hij; exact h i j (by omega)
    | succ d ih =>
      intro i j hij
      have hlt : (j : ℕ) - 1 < m + n := by have := j.isLt; omega
      let j₀ : Idx m n := ⟨(j : ℕ) - 1, hlt⟩
      have hj₀ : (j₀ : ℕ) = (j : ℕ) - 1 := rfl
      have e := E_smul_E_smul (K := K) i j₀ j₀ j w
      rw [h j₀ j (by omega), ih i j₀ (by omega), smul_zero, smul_zero, smul_zero, ite_pos' rfl,
        ite_neg' (Fin.ne_of_val_ne (by omega))] at e
      simpa using e.symm
  intro i j hij
  rw [Fin.lt_def] at hij
  exact key ((j : ℕ) - i - 1) i j (by omega)

/-! ### The recursion on vectors -/

variable (lam : Idx m n → K) (p q : Idx m n) (v : M)

/-- `h_r^x`, with `r = p + k`. -/
def hvec (k : ℕ) (x : Idx m n) : M := HH (cCoeff lam p q) p (desc p k) x • v

/-- `h_{r-1}^r` with `r = p + k`; it is `v` for `k = 0`. -/
def prevVec : ℕ → M
  | 0 => v
  | k + 1 => hvec lam p q v k (posOr p ((p : ℕ) + k + 1))

theorem hvec_zero (x : Idx m n) : hvec lam p q v 0 x = E K x p • v := rfl

theorem hvec_succ (k : ℕ) (x r' : Idx m n) (hr' : (r' : ℕ) = p + k + 1) :
    hvec lam p q v (k + 1) x
      = cCoeff lam p q r' • hvec lam p q v k x + E K x r' • hvec lam p q v k r' := by
  have e : posOr p ((p : ℕ) + k + 1) = r' := posOr_eq r' hr'
  simp only [hvec, desc, HH_cons, e, add_smul, mul_smul, smul_assoc]

theorem prevVec_succ (k : ℕ) (r' : Idx m n) (hr' : (r' : ℕ) = p + k + 1) :
    prevVec lam p q v (k + 1) = hvec lam p q v k r' := by
  have e : posOr p ((p : ℕ) + k + 1) = r' := posOr_eq r' hr'
  simp only [prevVec, e]

variable {lam p q v}

/-- `h_r^x` has weight `λ - ε_p + ε_x`. -/
theorem hasWeight_hvec (hw : HasWeight K lam v) :
    ∀ (k : ℕ) (x : Idx m n), (p : ℕ) + k < x → HasWeight K (shift lam p x) (hvec lam p q v k x) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [hvec_zero]
    refine (hw.E_smul x p (Fin.ne_of_val_ne (by omega))).congr fun i => ?_
    unfold shift
    ring
  | succ k ih =>
    intro x hx
    have hlt : (p : ℕ) + k + 1 < m + n := by have := x.isLt; omega
    let r' : Idx m n := ⟨(p : ℕ) + k + 1, hlt⟩
    have hr' : (r' : ℕ) = p + k + 1 := rfl
    rw [hvec_succ lam p q v k x r' hr']
    refine ((ih x (by omega)).smul _).add ?_
    refine ((ih r' (by omega)).E_smul x r' (Fin.ne_of_val_ne (by omega))).congr fun i => ?_
    unfold shift
    ring

/-- The invariants of the recursion at the stage `r = p + k`. -/
structure Stage (lam : Idx m n → K) (p q : Idx m n) (v : M) (k : ℕ) : Prop where
  low : ∀ j j' x : Idx m n, (j' : ℕ) = j + 1 → (j' : ℕ) ≤ p + k → (p : ℕ) + k < x →
    E K j j' • hvec lam p q v k x = 0
  mid : ∀ r r' : Idx m n, (r : ℕ) = p + k → (r' : ℕ) = p + k + 1 →
    E K r r' • hvec lam p q v k r' = kappa lam p q r r' • prevVec lam p q v k
  mid' : ∀ r r' x : Idx m n, (r : ℕ) = p + k → (r' : ℕ) = p + k + 1 → (r' : ℕ) < x →
    E K r r' • hvec lam p q v k x = (-sgn K r r' r' r) • E K x r' • prevVec lam p q v k
  high : ∀ j j' x : Idx m n, (j' : ℕ) = j + 1 → (p : ℕ) + k < j → (p : ℕ) + k < x →
    E K j j' • hvec lam p q v k x = if x = j' then hvec lam p q v k j else 0

theorem stage_zero (hp : (p : ℕ) < m) (hv : IsPrimitive K m n v) (hw : HasWeight K lam v) :
    Stage lam p q v 0 := by
  rw [hasWeight_iff] at hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j j' x hj hj' hx
    rw [hvec_zero, E_smul_E_smul, hv j j' (by rw [Fin.lt_def]; omega), smul_zero, smul_zero,
      ite_neg' (Fin.ne_of_val_ne (by omega)), ite_neg' (Fin.ne_of_val_ne (by omega))]
    simp
  · intro r r' hr hr'
    have hrp : r = p := Fin.ext (by omega)
    subst hrp
    rw [hvec_zero, E_smul_E_smul, hv r r' (by rw [Fin.lt_def]; omega), smul_zero, smul_zero,
      ite_pos' rfl, ite_pos' rfl, hw r, hw r']
    simp only [prevVec, kappa, cCoeff_self lam r q hp]
    rw [zero_add, smul_smul, ← sub_smul]
    congr 1
    ring
  · intro r r' x hr hr' hx
    have hrp : r = p := Fin.ext (by omega)
    subst hrp
    rw [hvec_zero, E_smul_E_smul, hv r r' (by rw [Fin.lt_def]; omega), smul_zero, smul_zero,
      ite_neg' (Fin.ne_of_val_ne (by omega)), ite_pos' rfl, sgn_far' (by omega) hx]
    simp only [prevVec]
    rw [zero_add, zero_sub, neg_smul]
  · intro j j' x hj hj' hx
    rw [hvec_zero, E_smul_E_smul, hv j j' (by rw [Fin.lt_def]; omega), smul_zero, smul_zero,
      ite_neg' (Fin.ne_of_val_ne (by omega) : ¬ p = j)]
    simp only [hvec_zero, zero_add, smul_zero, sub_zero]
    by_cases hx' : x = j'
    · subst hx'
      simp
    · rw [ite_neg' hx', ite_neg' (fun h => hx' h.symm)]

theorem stage_succ (hat : Atypical lam p q) (hw : HasWeight K lam v) (k : ℕ)
    (hk : (p : ℕ) + k + 1 < q) (ih : Stage lam p q v k) : Stage lam p q v (k + 1) := by
  have hlt : (p : ℕ) + k + 1 < m + n := by have := q.isLt; omega
  obtain ⟨r', hr'⟩ : ∃ r' : Idx m n, (r' : ℕ) = p + k + 1 := ⟨⟨_, hlt⟩, rfl⟩
  have hwt := hasWeight_hvec (p := p) (q := q) hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- low
    intro j j' x hj hj' hx
    rw [hvec_succ lam p q v k x r' hr', smul_add, smul_comm', E_smul_E_smul,
      ite_neg' (Fin.ne_of_val_ne (by omega)), ite_neg' (Fin.ne_of_val_ne (by omega))]
    by_cases hcase : (j' : ℕ) ≤ p + k
    · rw [ih.low j j' x hj hcase (by omega), ih.low j j' r' hj hcase (by omega)]
      simp
    · have hj'r' : j' = r' := Fin.ext (by omega)
      subst hj'r'
      have hκ := kappa_step lam p q j j' hat (by omega)
      rw [ih.mid' j j' x (by omega) (by omega) (by omega), ih.mid j j' (by omega) (by omega),
        sgn_far (by omega) (by omega), smul_comm' (kappa lam p q j j'), hκ]
      simp only [smul_zero, add_zero, sub_zero, smul_smul]
      rw [← add_smul]
      convert zero_smul K (E K x j' • prevVec lam p q v k) using 2
      ring
  · -- mid
    intro s s' hs hs'
    have hss : s = r' := Fin.ext (by omega)
    subst hss
    have e1 := (hasWeight_iff _ _).mp (hwt k s (by omega)) s
    have e2 := (hasWeight_iff _ _).mp (hwt k s (by omega)) s'
    rw [shift_right lam (Fin.ne_of_val_ne (by omega))] at e1
    rw [shift_other lam (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))] at e2
    rw [hvec_succ lam p q v k s' s hs, smul_add, smul_comm', E_smul_E_smul,
      ih.high s s' s' (by omega) (by omega) (by omega),
      ih.high s s' s (by omega) (by omega) (by omega),
      ite_pos' rfl, ite_pos' rfl, ite_pos' rfl, ite_neg' (Fin.ne_of_val_ne (by omega)), e1, e2,
      prevVec_succ lam p q v k s hs]
    simp only [kappa, smul_zero, zero_add, smul_smul]
    module
  · -- mid'
    intro s s' x hs hs' hx
    have hss : s = r' := Fin.ext (by omega)
    subst hss
    rw [hvec_succ lam p q v k x s hs, smul_add, smul_comm', E_smul_E_smul,
      ih.high s s' x (by omega) (by omega) (by omega),
      ih.high s s' s (by omega) (by omega) (by omega),
      ite_neg' (Fin.ne_of_val_ne (by omega)), ite_neg' (Fin.ne_of_val_ne (by omega)),
      ite_neg' (Fin.ne_of_val_ne (by omega)), ite_pos' rfl, sgn_far' (by omega) hx,
      prevVec_succ lam p q v k s hs]
    simp only [smul_zero, zero_add, zero_sub, neg_smul]
  · -- high
    intro j j' x hj hjgt hx
    rw [hvec_succ lam p q v k x r' hr', hvec_succ lam p q v k j r' hr', smul_add, smul_comm',
      E_smul_E_smul, ih.high j j' x hj (by omega) (by omega),
      ih.high j j' r' hj (by omega) (by omega), ite_neg' (Fin.ne_of_val_ne (by omega) : ¬ r' = j'),
      ite_neg' (Fin.ne_of_val_ne (by omega) : ¬ r' = j)]
    by_cases hx' : x = j'
    · subst hx'
      simp
    · have hx'' : ¬ j' = x := fun h => hx' h.symm
      simp [hx', hx'']

theorem stage_all (hp : (p : ℕ) < m) (hat : Atypical lam p q) (hv : IsPrimitive K m n v)
    (hw : HasWeight K lam v) : ∀ k : ℕ, (p : ℕ) + k < q → Stage lam p q v k := by
  intro k
  induction k with
  | zero => intro _; exact stage_zero hp hv hw
  | succ k ih => intro hk; exact stage_succ hat hw k (by omega) (ih (by omega))

/-- `S_{-β} v = h_{q-1}^q`. -/
theorem S_smul_eq_hvec (hpq : (p : ℕ) < q) :
    S lam p q • v = hvec lam p q v ((q : ℕ) - p - 1) q := by
  unfold hvec
  rw [S_eq_HH, sort_Ioo p ((q : ℕ) - p - 1) q (by omega)]

/-- **Theorem 1, first half, in any module.** If `v` has weight `λ` and is annihilated by `n⁺`,
and `λ` is `β`-atypical, then `S_{-β} v` is annihilated by `n⁺`. -/
theorem isPrimitive_S_smul (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ)) (hat : Atypical lam p q)
    (hv : IsPrimitive K m n v) (hw : HasWeight K lam v) : IsPrimitive K m n (S lam p q • v) := by
  have hpq : (p : ℕ) < q := by omega
  rw [S_smul_eq_hvec hpq]
  set k := (q : ℕ) - p - 1 with hkdef
  have st := stage_all hp hat hv hw k (by omega)
  apply isPrimitive_of_simple
  intro j j' hj
  rcases Nat.lt_trichotomy (j : ℕ) ((p : ℕ) + k) with h1 | h1 | h1
  · exact st.low j j' q hj (by omega) (by omega)
  · have hj'q : j' = q := Fin.ext (by omega)
    subst hj'q
    rw [st.mid j j' h1 (by omega), kappa_last lam p j' j hq hat (by omega), zero_smul]
  · rw [st.high j j' q hj h1 (by omega), ite_neg' (Fin.ne_of_val_ne (by omega))]

/-- The weight of `S_{-β} v` is `λ - β`, for every weight `λ`. -/
theorem hasWeight_S_smul (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ)) (hw : HasWeight K lam v) :
    HasWeight K (shift lam p q) (S lam p q • v) := by
  have hpq : (p : ℕ) < q := by omega
  rw [S_smul_eq_hvec hpq]
  exact hasWeight_hvec hw _ q (by omega)

end Module

end OddSingularVector
