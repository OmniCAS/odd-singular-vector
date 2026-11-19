/-
The top term of the chain-sum vector, and the exact set where it vanishes.

* `ellM_comm_even`, `d_ellM_ftm`, `lpolM_ne_zero`: the creation parts of the operators of the model.
* `mem_SeN_iff`, `lowM_so`, `even_so`, …: the letters of the chains are lower matrices with even
  entries.
-/
import OddSingularVector.OSP.ChainFormula
import OddSingularVector.OSP.ChainTopAbs

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Creation parts -/

theorem y_comm_even {v w : Var (DV N M) 0} (hv : pv v = false) :
    (y v * y w : Op K (DV N M) 0) = y w * y v := by
  rw [y_mul_y, hv]
  simp [sg]

/-- The creation part of a matrix with even entries commutes with every creation part. -/
theorem ellM_comm_even {X : Matrix (IdxO N M) (IdxO N M) K}
    (hX : ∀ i j, X i j ≠ 0 → pvV i j = false) (Y : Matrix (IdxO N M) (IdxO N M) K) :
    (ellM X * ellM Y : Op K (DV N M) 0) = ellM Y * ellM X := by
  have key : ∀ i j : IdxO N M,
      (X i j • y ((posV i, posV j) : Var (DV N M) 0) : Op K (DV N M) 0) * ellM Y
        = ellM Y * (X i j • y ((posV i, posV j) : Var (DV N M) 0)) := by
    intro i j
    by_cases h : X i j = 0
    · rw [h, zero_smul, zero_mul, mul_zero]
    · have hv : pv ((posV i, posV j) : Var (DV N M) 0) = false := hX i j h
      rw [smul_mul_assoc, mul_smul_comm]
      congr 1
      unfold ellM
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, y_comm_even hv]
  show (∑ i, ∑ j, X i j • y ((posV i, posV j) : Var (DV N M) 0) : Op K (DV N M) 0) * ellM Y
    = ellM Y * ∑ i, ∑ j, X i j • y ((posV i, posV j) : Var (DV N M) 0)
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => key i j

theorem ellM_comm_even_apply {X : Matrix (IdxO N M) (IdxO N M) K}
    (hX : ∀ i j, X i j ≠ 0 → pvV i j = false) (Y : Matrix (IdxO N M) (IdxO N M) K)
    (u : Fock K (DV N M) 0) : ellM X (ellM Y u) = ellM Y (ellM X u) :=
  congrArg (fun T : Op K (DV N M) 0 => T u) (ellM_comm_even hX Y)

/-- The annihilation operator of an odd variable picks the entry of the matrix. -/
theorem d_ellM_ftm (Y : Matrix (IdxO N M) (IdxO N M) K) {i₀ j₀ : IdxO N M}
    (hodd : pv ((posV i₀, posV j₀) : Var (DV N M) 0) = true)
    (P : MvPolynomial (BVar (DV N M) 0) K) :
    d ((posV i₀, posV j₀) : Var (DV N M) 0) (ellM Y (ftm P 1)) = Y i₀ j₀ • ftm P 1 := by
  classical
  have key : ∀ i j : IdxO N M,
      d ((posV i₀, posV j₀) : Var (DV N M) 0)
        ((Y i j • y ((posV i, posV j) : Var (DV N M) 0)) (ftm P 1))
      = if i = i₀ ∧ j = j₀ then Y i j • ftm P 1 else 0 := by
    intro i j
    rw [LinearMap.smul_apply, map_smul, d_y_apply', d_odd_ftm_one hodd, map_zero, smul_zero,
      zero_add]
    by_cases he : i = i₀ ∧ j = j₀
    · rw [ite_pos' he, ite_pos' (by rw [he.1, he.2])]
    · rw [ite_neg' he, ite_neg' (fun h => he ⟨(posV_injective (congrArg Prod.fst h)).symm,
        (posV_injective (congrArg Prod.snd h)).symm⟩), smul_zero]
  unfold ellM
  rw [LinearMap.sum_apply, map_sum]
  have e1 : ∀ i : IdxO N M,
      d ((posV i₀, posV j₀) : Var (DV N M) 0)
        ((∑ j, Y i j • y ((posV i, posV j) : Var (DV N M) 0)) (ftm P 1))
      = ∑ j, if i = i₀ ∧ j = j₀ then Y i j • ftm P 1 else 0 := by
    intro i
    rw [LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => key i j
  rw [Finset.sum_congr rfl fun i _ => e1 i, sum_sum_ite_and (fun i j => Y i j • ftm P 1) _ _]

/-- The linear polynomial of a matrix with a non-zero even entry is not zero. -/
theorem lpolM_ne_zero {X : Matrix (IdxO N M) (IdxO N M) K} {i₀ j₀ : IdxO N M}
    (hpar : pv ((posV i₀, posV j₀) : Var (DV N M) 0) = false) (hX : X i₀ j₀ ≠ 0) :
    lpolM X ≠ 0 := by
  classical
  intro h0
  have key : MvPolynomial.eval
      (fun b : BVar (DV N M) 0 => if b = ⟨(posV i₀, posV j₀), hpar⟩ then (1 : K) else 0)
      (lpolM X) = X i₀ j₀ := by
    unfold lpolM
    rw [map_sum, Finset.sum_eq_single i₀, map_sum, Finset.sum_eq_single j₀]
    · rw [dite_pos' hpar, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, ite_pos' rfl, mul_one]
    · intro j _ hj
      by_cases h : pv ((posV i₀, posV j) : Var (DV N M) 0) = false
      · rw [dite_pos' h, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, ite_neg' (fun e => hj (posV_injective
            (congrArg Prod.snd (congrArg Subtype.val e)))), mul_zero]
      · rw [dite_neg' h, map_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : pv ((posV i, posV j) : Var (DV N M) 0) = false
      · rw [dite_pos' h, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, ite_neg' (fun e => hi (posV_injective
            (congrArg Prod.fst (congrArg Subtype.val e)))), mul_zero]
      · rw [dite_neg' h, map_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h0, map_zero] at key
  exact hX key.symm

/-! ### The positions of the block of the `ε`'s -/

theorem mem_SeN_iff {odd : Bool} {k : ℕ} :
    k ∈ SeN odd N M ↔ N ≤ k ∧ k ≤ 2 * (N + M) - N ∧ (k = N + M → odd = true) := by
  constructor
  · intro hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    refine ⟨(Se_pos_bounds hx).1, (Se_pos_bounds hx).2, fun h => ?_⟩
    by_contra ho
    have ho' : odd = false := by
      cases odd
      · rfl
      · exact absurd rfl ho
    have hne := Se_ne_none hx ho'
    rcases x with _ | ⟨_ | _, a⟩
    · exact hne rfl
    · have ha := a.isLt
      have e : (a : ℕ) = N + M := h
      omega
    · have ha := a.isLt
      have e : 2 * (N + M) - (a : ℕ) = N + M := h
      omega
  · rintro ⟨h1, h2, h3⟩
    by_cases hk : k < N + M
    · have hm : (some (false, ⟨k, hk⟩) : IdxO N M) ∈ Se odd :=
        q_mem_Se odd false (q := ⟨k, hk⟩) h1
      exact Finset.mem_image.mpr ⟨_, hm, rfl⟩
    · by_cases hk2 : k = N + M
      · have ho := h3 hk2
        have hm : (none : IdxO N M) ∈ Se odd :=
          mem_Se.mpr ⟨(mem_Sall_iff odd _).mpr (fun h => by
            rw [ho] at h
            exact absurd h (by decide)), rfl⟩
        exact Finset.mem_image.mpr ⟨none, hm, hk2.symm⟩
      · have hk3 : 2 * (N + M) - k < N + M := by omega
        have hm : (some (true, ⟨2 * (N + M) - k, hk3⟩) : IdxO N M) ∈ Se odd :=
          q_mem_Se odd true (q := ⟨2 * (N + M) - k, hk3⟩) (by
            show N ≤ 2 * (N + M) - k
            omega)
        refine Finset.mem_image.mpr ⟨_, hm, ?_⟩
        show 2 * (N + M) - (2 * (N + M) - k) = k
        omega

/-! ### The letters of the chains -/

/-- A letter of a chain of the block of the `ε`'s is a lower matrix. -/
theorem lowM_so {odd : Bool} {a b : ℕ} (ha : a ∈ SeN odd N M) (hb : b ∈ SeN odd N M)
    (hlt : b < a) : LowM (FM K (Matrix.single (atO a : IdxO N M) (atO b) 1)) := by
  refine FM_single_low ?_
  rw [Fin.lt_def, ← posO_eq, ← posO_eq, posO_atO ha, posO_atO hb]
  exact hlt

/-- A letter of a chain of the block of the `ε`'s has even entries. -/
theorem even_so {odd : Bool} {a b : ℕ} (ha : a ∈ SeN odd N M) (hb : b ∈ SeN odd N M) :
    ∀ i j, FM K (Matrix.single (atO a : IdxO N M) (atO b) 1) i j ≠ 0 → pvV i j = false := by
  intro i j hne
  rw [FM_single_parity _ _ i j hne]
  exact pvV_of_dO_eq ((dO_of_Se (atO_mem_Se ha)).trans (dO_of_Se (atO_mem_Se hb)).symm)

/-- A letter of a chain of the block of the `δ`'s is a lower matrix. -/
theorem lowM_gl {k k' : Idx N M} (hlt : k < k') :
    LowM (FM K (Matrix.single (some (false, k') : IdxO N M) (some (false, k)) 1)) :=
  FM_single_low ((posV_lt_ff k' k).mpr hlt)

/-- A letter of a chain of the block of the `δ`'s has even entries. -/
theorem even_gl {k k' : Idx N M} (hk : (k : ℕ) < N) (hk' : (k' : ℕ) < N) :
    ∀ i j, FM K (Matrix.single (some (false, k') : IdxO N M) (some (false, k)) 1) i j ≠ 0 →
      pvV i j = false := by
  intro i j hne
  rw [FM_single_parity _ _ i j hne]
  refine pvV_of_dO_eq ?_
  rw [dO_f, dO_f, ite_pos' hk, ite_pos' hk']

/-- The odd letter is a lower matrix. -/
theorem lowM_odd {odd : Bool} {x : IdxO N M} (hx : x ∈ Se odd) {k : Idx N M}
    (hk : (k : ℕ) < N) : LowM (FM K (Matrix.single x (some (false, k)) 1)) := by
  refine FM_single_low ?_
  rw [Fin.lt_def, posV_false, ← posO_eq]
  exact lt_of_lt_of_le hk (Se_pos_bounds hx).1

/-- The odd letter: its entry at its own place is `1`, and this place is odd. -/
theorem odd_letter {odd : Bool} {x : IdxO N M} (hx : x ∈ Se odd) {k : Idx N M}
    (hk : (k : ℕ) < N) :
    FM K (Matrix.single x (some (false, k)) 1) x (some (false, k)) = 1
      ∧ pv ((posV x, posV (some (false, k) : IdxO N M)) : Var (DV N M) 0) = true := by
  have hpk : pO (some (false, k) : IdxO N M) = true := decide_eq_true hk
  constructor
  · rw [FM_single_apply, ite_pos' ⟨rfl, rfl⟩]
    have hne : ¬ (barO (some (false, k) : IdxO N M) = x ∧ barO x = some (false, k)) := by
      rintro ⟨h1, -⟩
      have h2 := pO_of_Se hx
      rw [← h1, pO_barO, hpk] at h2
      exact Bool.noConfusion h2
    rw [ite_neg' hne, mul_zero, add_zero]
  · show pvV x (some (false, k)) = true
    rw [pvV_eq, pO_of_Se hx, hpk]
    rfl

/-! ### The top vector of a chain of even letters -/

/-- The polynomial of the top chain: the product of the linear polynomials of the letters. -/
noncomputable def polyTop (X : ℕ → Matrix (IdxO N M) (IdxO N M) K)
    (P₀ : MvPolynomial (BVar (DV N M) 0) K) : ℕ → MvPolynomial (BVar (DV N M) 0) K
  | 0 => P₀
  | k + 1 => lpolM (X k) * polyTop X P₀ k

theorem polyTop_isHomogeneous (X : ℕ → Matrix (IdxO N M) (IdxO N M) K)
    {P₀ : MvPolynomial (BVar (DV N M) 0) K} {d₀ : ℕ} (h₀ : P₀.IsHomogeneous d₀) :
    ∀ k, (polyTop X P₀ k).IsHomogeneous (d₀ + k)
  | 0 => h₀
  | k + 1 => by
    have h := (lpolM_isHomogeneous (X k)).mul (polyTop_isHomogeneous X h₀ k)
    rwa [show 1 + (d₀ + k) = d₀ + (k + 1) by omega] at h

theorem polyTop_ne_zero (X : ℕ → Matrix (IdxO N M) (IdxO N M) K)
    {P₀ : MvPolynomial (BVar (DV N M) 0) K} (h₀ : P₀ ≠ 0) (n : ℕ)
    (hX : ∀ k, k < n → lpolM (X k) ≠ 0) : ∀ k, k ≤ n → polyTop X P₀ k ≠ 0
  | 0, _ => h₀
  | k + 1, hk =>
    mul_ne_zero (hX k (by omega)) (polyTop_ne_zero X h₀ n hX k (by omega))

/-- The top vector of a chain whose letters are creation parts of matrices with even entries. -/
theorem chainTop_ellM {ι : Type*} (L' : ι → ι → Op K (DV N M) 0) (f : ℕ → ι)
    (X : ℕ → Matrix (IdxO N M) (IdxO N M) K) (n : ℕ)
    (hX : ∀ k, k < n → ∀ i j, X k i j ≠ 0 → pvV i j = false)
    (hL' : ∀ k, k < n → L' (f (k + 1)) (f k) = ellM (X k))
    (Y : Matrix (IdxO N M) (IdxO N M) K) (c : K) (P₀ : MvPolynomial (BVar (DV N M) 0) K) :
    ∀ k, k ≤ n → chainTop L' f (c • ellM Y (ftm P₀ 1)) k
      = c • ellM Y (ftm (polyTop X P₀ k) 1)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [chainTop_succ, chainTop_ellM L' f X n hX hL' Y c P₀ k (by omega), hL' k (by omega),
      map_smul, ellM_comm_even_apply (hX k (by omega)), ellM_ftm (hX k (by omega))]
    rfl

/-- An operator that commutes with the operators of the chains passes to the last vectors of a
chain sum. -/
theorem apply_chainSum {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*} [LinearOrder ι]
    (T : Module.End K V) (c : ι → K) (κ : K) (L : ι → ι → Module.End K V) (E : ι → V) (γ : K)
    (P : ι → Prop) (hc : ∀ a b, P a → P b → T * L a b = L a b * T)
    (S : Finset ι) (hS : ∀ x ∈ S, P x) {i : ι} (hi : P i) :
    T (chainSum c κ L E γ S i) = chainSum c κ L (fun x => T (E x)) γ S i := by
  unfold chainSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [map_smul, apply_chainVec T L E P hc _ i hi
    (fun x hx => hS x (Finset.mem_powerset.mp hI ((Finset.mem_sort _).mp hx)))]

/-! ### The block of the `δ`'s -/

/-- The positions of the `δ`'s from the last one downwards. -/
def glE (hN : 0 < N) (k : ℕ) : Idx N M := ⟨N - 1 - k, by omega⟩

theorem glE_val (hN : 0 < N) (k : ℕ) : ((glE (M := M) hN k : Idx N M) : ℕ) = N - 1 - k := rfl

theorem glE_lt_N (hN : 0 < N) (k : ℕ) : ((glE (M := M) hN k : Idx N M) : ℕ) < N := by
  rw [glE_val]
  omega

theorem glE_lt (hN : 0 < N) {j k : ℕ} (hjk : j < k) (hk : k < N) :
    glE (M := M) hN k < glE hN j := by
  refine Fin.lt_def.mpr ?_
  rw [glE_val, glE_val]
  omega

theorem glE_injOn (hN : 0 < N) {j k : ℕ} (hj : j < N) (hk : k < N)
    (h : glE (M := M) hN j = glE hN k) : j = k := by
  have h' := congrArg (fun a : Idx N M => (a : ℕ)) h
  simp only [glE_val] at h'
  omega

/-- The letters of the top chain of the block of the `δ`'s. -/
noncomputable def glX (hN : 0 < N) (k : ℕ) : Matrix (IdxO N M) (IdxO N M) K :=
  FM K (Matrix.single (some (false, glE hN k)) (some (false, glE (M := M) hN (k + 1))) 1)

theorem colsO_glE (hN : 0 < N) {m : ℕ} (hm : m < N) :
    colsO (glE (M := M) hN m) = (Finset.range m).image (glE hN) := by
  ext k
  unfold colsO
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨-, h1, h2⟩
    have h1' := Fin.lt_def.mp h1
    rw [glE_val] at h1'
    refine ⟨N - 1 - (k : ℕ), Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
    rw [glE_val]
    omega
  · rintro ⟨j, hj, rfl⟩
    have hj' := Finset.mem_range.mp hj
    exact ⟨Finset.mem_univ _, glE_lt hN hj' hm, glE_lt_N hN j⟩

theorem range_filter_lt {n m : ℕ} (hm : m < n) :
    (Finset.range n).filter (· < m) = Finset.range m := by
  ext k
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  omega

/-- The product of the factors of `Cas Sd` applied to `ThF x (0, glE m₀) vac` as a chain sum
indexed by the positions counted from the last `δ`. -/
theorem aeval_Pgl_chainN (odd : Bool) (lam : Idx N M → K) {x : IdxO N M} (hx : x ∈ Se odd)
    (hN : 0 < N) {m₀ : ℕ} (hm : m₀ < N) :
    Polynomial.aeval (Cas lam Sd)
        (Pgl lam ((posV (some (false, glE hN m₀) : IdxO N M) : Idx (DV N M) 0) : ℕ))
        (ThF lam x (some (false, glE hN m₀)) vac)
      = chainSum (fun m => cgl lam (some (false, glE hN m))) 2
          (fun m m' => ThF lam (some (false, glE hN m')) (some (false, glE hN m)))
          (fun m => ThF lam x (some (false, glE hN m)) vac)
          (cgl lam (some (false, glE hN m₀))) (Finset.range m₀) m₀ := by
  classical
  have hmem : ∀ m : ℕ, (some (false, glE hN m) : IdxO N M) ∈ (Sd : Finset (IdxO N M)) :=
    fun m => fp_mem_Sd (glE_lt_N hN m)
  have hcomm : ∀ m ∈ Finset.range N, ∀ m' ∈ Finset.range N,
      Commute (ThF lam (some (false, glE hN m')) (some (false, glE hN m))) (Cas lam Sd) := by
    intro m _ m' _
    exact Cas_comm_ThF odd lam (Or.inl rfl)
      ((mem_Sd.mp (hmem m')).trans (mem_Sd.mp (hmem m)).symm)
      (fun _ => ⟨Option.some_ne_none _, Option.some_ne_none _⟩)
  have hT : ∀ m ∈ Finset.range N, Cas lam Sd (ThF lam x (some (false, glE hN m)) vac)
      = cgl lam (some (false, glE hN m)) • ThF lam x (some (false, glE hN m)) vac
        + (2 : K) • ∑ m' ∈ (Finset.range N).filter (· < m),
            ThF lam (some (false, glE hN m')) (some (false, glE hN m))
              (ThF lam x (some (false, glE hN m')) vac) := by
    intro m hm'
    have hmN := Finset.mem_range.mp hm'
    rw [Cas_Sd_vac' odd lam hx (hmem m), sum_Sd_gt, colsO_glE hN hmN, range_filter_lt hmN,
      Finset.sum_image fun a ha b hb h =>
        glE_injOn hN (lt_trans (Finset.mem_range.mp ha) hmN)
          (lt_trans (Finset.mem_range.mp hb) hmN) h]
  have key := chainSum_eq_aeval (Finset.range N) (fun m => cgl lam (some (false, glE hN m))) 2
    (Cas lam Sd) (fun m m' => ThF lam (some (false, glE hN m')) (some (false, glE hN m)))
    (fun m => ThF lam x (some (false, glE hN m)) vac) hcomm hT (Finset.mem_range.mpr hm)
  rw [range_filter_lt hm] at key
  have hP : Pgl lam ((posV (some (false, glE hN m₀) : IdxO N M) : Idx (DV N M) 0) : ℕ)
      = ∏ m ∈ Finset.range m₀,
          (Polynomial.X - Polynomial.C (cgl lam (some (false, glE hN m)))) := by
    rw [Pgl_eq, colsO_glE hN hm,
      Finset.prod_image fun a ha b hb h =>
        glE_injOn hN (lt_trans (Finset.mem_range.mp ha) hm)
          (lt_trans (Finset.mem_range.mp hb) hm) h]
  rw [hP]
  exact key

/-- **The top term of the product of the factors of `Cas Sd`** applied to
`ThF x (0, glE m₀) vac`. -/
theorem gl_top (odd : Bool) (lam : Idx N M → K) {x : IdxO N M} (hx : x ∈ Se odd)
    (hN : 0 < N) {m₀ : ℕ} (hm : m₀ < N) :
    Polynomial.aeval (Cas lam Sd)
        (Pgl lam ((posV (some (false, glE hN m₀) : IdxO N M) : Idx (DV N M) 0) : ℕ))
        (ThF lam x (some (false, glE hN m₀)) vac) ∈ Fle K (DV N M) 0 (1 + (m₀ : ℤ))
      ∧ Polynomial.aeval (Cas lam Sd)
          (Pgl lam ((posV (some (false, glE hN m₀) : IdxO N M) : Idx (DV N M) 0) : ℕ))
          (ThF lam x (some (false, glE hN m₀)) vac)
        - (2 : K) ^ m₀ • ellM (FM K (Matrix.single x (some (false, glE hN 0)) 1))
            (ftm (polyTop (glX hN) 1 m₀) 1)
        ∈ Fle K (DV N M) 0 (1 + (m₀ : ℤ) - 1) := by
  classical
  have key := chainSum_top (Fle K (DV N M) 0) (fun a b h => Fle_mono h)
    (fun m => cgl lam (some (false, glE hN m))) 2 (cgl lam (some (false, glE hN m₀)))
    (fun m m' => ThF lam (some (false, glE hN m')) (some (false, glE hN m)))
    (fun m m' => ellM (FM K
      (Matrix.single (some (false, glE hN m')) (some (false, glE (M := M) hN m)) 1)))
    (fun m => ThF lam x (some (false, glE hN m)) vac) (fun _ => True) ∅ (fun k => k) m₀ 1
    (ellM (FM K (Matrix.single x (some (false, glE hN 0)) 1)) vac)
    (fun j k hjk _ => hjk) (fun _ _ => trivial)
    (fun x hx => absurd hx (Finset.notMem_empty x))
    (fun i _ k _ e u hu => opLe_Theta lam _ e u hu)
    (fun k _ e u hu => opLe_ellM _ e u hu)
    (fun k hk e u hu => by
      have h := opLe_Theta_sub_ellM lam
        (lowM_gl (glE_lt hN (Nat.lt_succ_self k) (by omega))) e u hu
      rwa [LinearMap.sub_apply, add_zero] at h)
    (fun i _ => by
      rw [chainSum_empty]
      have h := opLe_Theta lam (FM K (Matrix.single x (some (false, glE hN i)) 1)) 0 vac
        vac_mem_Fle
      rwa [zero_add] at h)
    (by
      have h := opLe_ellM (FM K (Matrix.single x (some (false, glE hN 0)) 1)) 0
        (vac : Fock K (DV N M) 0) vac_mem_Fle
      rwa [zero_add] at h)
    (by
      rw [chainSum_empty]
      have h := opLe_Theta_sub_ellM lam (lowM_odd hx (glE_lt_N hN 0)) 0 vac vac_mem_Fle
      rw [LinearMap.sub_apply, add_zero] at h
      rw [sub_self]
      exact h)
    m₀ (le_refl _)
  have htop := chainTop_ellM
    (fun m m' => ellM (FM K
      (Matrix.single (some (false, glE hN m')) (some (false, glE (M := M) hN m)) 1)))
    (fun k => k) (glX hN) m₀
    (fun k _ => even_gl (glE_lt_N hN (k + 1)) (glE_lt_N hN k)) (fun k _ => rfl)
    (FM K (Matrix.single x (some (false, glE hN 0)) 1)) 1 1 m₀ (le_refl _)
  rw [one_smul, one_smul] at htop
  have htop' : chainTop
      (fun m m' => ellM (FM K
        (Matrix.single (some (false, glE hN m')) (some (false, glE (M := M) hN m)) 1)))
      (fun k => k) (ellM (FM K (Matrix.single x (some (false, glE hN 0)) 1)) vac) m₀
      = ellM (FM K (Matrix.single x (some (false, glE hN 0)) 1))
          (ftm (polyTop (glX hN) 1 m₀) 1) := htop
  rw [Finset.empty_union, Finset.image_id'] at key
  have h1 := key.1 m₀ trivial
  have h3 := key.2.2
  rw [← aeval_Pgl_chainN odd lam hx hN hm] at h1 h3
  rw [htop'] at h3
  exact ⟨h1, h3⟩

/-! ### The candidate as a chain sum of chain sums -/

theorem wCas_eq_chainSum (odd : Bool) (lam : Idx N M → K) {i₀ : IdxO N M} (hi : i₀ ∈ Se odd)
    {p : Idx N M} (hp : (p : ℕ) < N) :
    wCas odd lam i₀ (some (false, p))
      = chainSum (fun n => cso odd lam (atO n)) 4 (fun n l => ThF lam (atO n) (atO l))
          (fun n => Polynomial.aeval (Cas lam Sd)
            (Pgl lam ((posV (some (false, p) : IdxO N M) : Idx (DV N M) 0) : ℕ))
            (ThF lam (atO n) (some (false, p)) vac))
          (cso odd lam i₀) (rowsO odd N M (posO i₀)) (posO i₀) := by
  classical
  have hTL : ∀ a b : ℕ, a ∈ SeN odd N M → b ∈ SeN odd N M →
      Polynomial.aeval (Cas lam Sd)
          (Pgl lam ((posV (some (false, p) : IdxO N M) : Idx (DV N M) 0) : ℕ))
        * ThF lam (atO a) (atO b)
      = ThF lam (atO a) (atO b) * Polynomial.aeval (Cas lam Sd)
          (Pgl lam ((posV (some (false, p) : IdxO N M) : Idx (DV N M) 0) : ℕ)) := by
    intro a b ha hb
    have ha' := atO_mem_Se ha
    have hb' := atO_mem_Se hb
    exact (commute_aeval (Cas_comm_ThF odd lam (Or.inl rfl)
      ((mem_Se.mp ha').2.trans (mem_Se.mp hb').2.symm)
      (fun ho => ⟨Se_ne_none ha' ho, Se_ne_none hb' ho⟩)) _).symm
  have hS : ∀ x ∈ rowsO odd N M (posO i₀), x ∈ SeN odd N M := by
    intro x hx
    rw [rowsO_eq hi] at hx
    exact (Finset.mem_filter.mp hx).1
  unfold wCas
  rw [aeval_Pso_chain odd lam hi (fp_mem_Sd hp)]
  exact apply_chainSum _ (fun n => cso odd lam (atO n)) 4 (fun n l => ThF lam (atO n) (atO l))
    (fun n => ThF lam (atO n) (some (false, p)) vac) (cso odd lam i₀)
    (fun n => n ∈ SeN odd N M) hTL _ hS (posO_mem_SeN hi)

/-! ### A vector with a non-zero top term -/

/-- A vector whose top term is `c • ellM Y (ftm Pt 1)`, with `Pt ≠ 0` homogeneous of degree `k` and
`Y` with the entry `1` at an odd place, has degree exactly `k + 1`. -/
theorem not_mem_Fle_of_top [CharZero K] {w : Fock K (DV N M) 0} {c : K} (hc : c ≠ 0)
    {Y : Matrix (IdxO N M) (IdxO N M) K} {x₀ y₀ : IdxO N M}
    (hodd : pv ((posV x₀, posV y₀) : Var (DV N M) 0) = true) (hY : Y x₀ y₀ = 1)
    {Pt : MvPolynomial (BVar (DV N M) 0) K} {k : ℕ} (hPt : Pt.IsHomogeneous k) (hPt0 : Pt ≠ 0)
    (h : w - c • ellM Y (ftm Pt 1) ∈ Fle K (DV N M) 0 (k : ℤ)) :
    w ∉ Fle K (DV N M) 0 (k : ℤ) := by
  intro hw
  have h2 : c • ellM Y (ftm Pt 1) ∈ Fle K (DV N M) 0 (k : ℤ) := by
    have := Submodule.sub_mem _ hw h
    rwa [sub_sub_cancel] at this
  have h3 : ellM Y (ftm Pt 1) ∈ Fle K (DV N M) 0 (k : ℤ) := by
    have := Submodule.smul_mem _ c⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have h4 := d_Fle (K := K) ((posV x₀, posV y₀) : Var (DV N M) 0) (k : ℤ) h3
  rw [Submodule.mem_comap, d_ellM_ftm Y hodd Pt, hY, one_smul] at h4
  exact hPt0 (eq_zero_of_isHomogeneous_of_mem_Fle k Pt hPt h4)

/-! ### The block of the `ε`'s without a gap -/

theorem posO_barO (z : IdxO N M) : posO (barO z) = 2 * (N + M) - posO z := by
  rcases z with _ | ⟨_ | _, a⟩
  · show N + M = 2 * (N + M) - (N + M)
    omega
  · rfl
  · have ha := a.isLt
    show (a : ℕ) = 2 * (N + M) - (2 * (N + M) - (a : ℕ))
    omega

/-- The letters of the top chain of the block of the `ε`'s, along consecutive positions. -/
noncomputable def soX (k : ℕ) : Matrix (IdxO N M) (IdxO N M) K :=
  FM K (Matrix.single (atO (N + k + 1)) (atO (N + k)) 1)

/-- A letter between two positions that are not opposite has the entry `1` at its own place. -/
theorem so_letter_entry {odd : Bool} {a b : ℕ} (ha : a ∈ SeN odd N M) (hb : b ∈ SeN odd N M)
    (hab : a + b ≠ 2 * (N + M)) :
    FM K (Matrix.single (atO a : IdxO N M) (atO b) 1) (atO a) (atO b) = 1 := by
  rw [FM_single_apply, ite_pos' ⟨rfl, rfl⟩]
  have hne : ¬ (barO (atO b : IdxO N M) = atO a ∧ barO (atO a : IdxO N M) = atO b) := by
    rintro ⟨h1, -⟩
    have h2 := congrArg posO h1
    rw [posO_barO, posO_atO ha, posO_atO hb] at h2
    have hb2 := (mem_SeN_iff.mp hb).2.1
    omega
  rw [ite_neg' hne, mul_zero, add_zero]

theorem lpolM_so_ne_zero {odd : Bool} {a b : ℕ} (ha : a ∈ SeN odd N M) (hb : b ∈ SeN odd N M)
    (hab : a + b ≠ 2 * (N + M)) :
    lpolM (FM K (Matrix.single (atO a : IdxO N M) (atO b) 1)) ≠ 0 := by
  have hpar : pv ((posV (atO a : IdxO N M), posV (atO b : IdxO N M)) : Var (DV N M) 0) = false :=
    pvV_of_dO_eq ((dO_of_Se (atO_mem_Se ha)).trans (dO_of_Se (atO_mem_Se hb)).symm)
  refine lpolM_ne_zero hpar ?_
  rw [so_letter_entry ha hb hab]
  exact one_ne_zero

theorem lpolM_glX_ne_zero (hN : 0 < N) (k : ℕ) : lpolM (glX (K := K) (M := M) hN k) ≠ 0 := by
  have hpar : pv ((posV (some (false, glE hN k) : IdxO N M),
      posV (some (false, glE hN (k + 1)) : IdxO N M)) : Var (DV N M) 0) = false := by
    refine pvV_of_dO_eq ?_
    rw [dO_f, dO_f, ite_pos' (glE_lt_N hN k), ite_pos' (glE_lt_N hN (k + 1))]
  refine lpolM_ne_zero hpar ?_
  unfold glX
  rw [FM_single_apply, ite_pos' ⟨rfl, rfl⟩]
  have hne : ¬ (barO (some (false, glE hN (k + 1)) : IdxO N M) = some (false, glE hN k)
      ∧ barO (some (false, glE hN k) : IdxO N M) = some (false, glE hN (k + 1))) := by
    rintro ⟨h1, -⟩
    have h2 : (some (true, glE hN (k + 1)) : IdxO N M) = some (false, glE hN k) := h1
    simp at h2
  rw [ite_neg' hne, mul_zero, add_zero]
  exact one_ne_zero

theorem rowsO_eq_image {odd : Bool} {n₀ : ℕ} (hNn : N ≤ n₀)
    (hB : ∀ k, N ≤ k → k ≤ n₀ → k ∈ SeN odd N M) :
    rowsO odd N M n₀ = (Finset.range (n₀ - N)).image (fun k => N + k) := by
  ext k
  unfold rowsO
  rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    exact ⟨k - N, Finset.mem_range.mpr (by omega), by omega⟩
  · rintro ⟨j, hj, rfl⟩
    have hj' := Finset.mem_range.mp hj
    exact ⟨⟨by omega, by omega⟩, (mem_SeN_iff.mp (hB (N + j) (by omega) (by omega))).2.2⟩

/-- **The top term of the candidate** when the positions of the block of the `ε`'s from the first
one up to `i₀` have no gap. -/
theorem wCas_top_B (odd : Bool) (lam : Idx N M → K) {i₀ : IdxO N M} (hi : i₀ ∈ Se odd)
    (hN : 0 < N) {m₀ : ℕ} (hm : m₀ < N)
    (hB : ∀ k, N ≤ k → k ≤ posO i₀ → k ∈ SeN odd N M) :
    wCas odd lam i₀ (some (false, glE hN m₀))
        - ((4 : K) ^ (posO i₀ - N) * (2 : K) ^ m₀)
          • ellM (FM K (Matrix.single (atO N) (some (false, glE hN 0)) 1))
              (ftm (polyTop soX (polyTop (glX hN) 1 m₀) (posO i₀ - N)) 1)
      ∈ Fle K (DV N M) 0 ((m₀ + (posO i₀ - N) : ℕ) : ℤ) := by
  classical
  have hNle : N ≤ posO i₀ := (Se_pos_bounds hi).1
  have hQ : ∀ k, k ≤ posO i₀ - N → N + k ∈ SeN odd N M :=
    fun k hk => hB (N + k) (Nat.le_add_right N k) (by omega)
  have hNmem : N ∈ SeN odd N M := hQ 0 (Nat.zero_le _)
  have g := gl_top odd lam (atO_mem_Se hNmem) hN hm
  have key := chainSum_top (Fle K (DV N M) 0) (fun a b h => Fle_mono h)
    (fun n => cso odd lam (atO n)) 4 (cso odd lam i₀)
    (fun n l => ThF lam (atO n) (atO l))
    (fun n l => ellM (FM K (Matrix.single (atO n : IdxO N M) (atO l) 1)))
    (fun n => Polynomial.aeval (Cas lam Sd)
      (Pgl lam ((posV (some (false, glE hN m₀) : IdxO N M) : Idx (DV N M) 0) : ℕ))
      (ThF lam (atO n) (some (false, glE hN m₀)) vac))
    (fun i => i ∈ SeN odd N M) ∅ (fun k => N + k) (posO i₀ - N) (1 + (m₀ : ℤ))
    ((2 : K) ^ m₀ • ellM (FM K (Matrix.single (atO N) (some (false, glE hN 0)) 1))
      (ftm (polyTop (glX hN) 1 m₀) 1))
    (fun j k hjk _ => Nat.add_lt_add_left hjk N) hQ
    (fun x hx => absurd hx (Finset.notMem_empty x))
    (fun i _ k _ e u hu => opLe_Theta lam _ e u hu)
    (fun k _ e u hu => opLe_ellM _ e u hu)
    (fun k hk e u hu => by
      have h := opLe_Theta_sub_ellM lam
        (lowM_so (hQ (k + 1) (by omega)) (hQ k (by omega)) (by omega)) e u hu
      rwa [LinearMap.sub_apply, add_zero] at h)
    (fun i hi' => by
      rw [chainSum_empty]
      exact (gl_top odd lam (atO_mem_Se hi') hN hm).1)
    (by
      have h := Submodule.sub_mem _ g.1 (Fle_mono (by omega) g.2)
      rwa [sub_sub_cancel] at h)
    (by
      rw [chainSum_empty]
      exact g.2)
    (posO i₀ - N) (le_refl _)
  have htop := chainTop_ellM
    (fun n l => ellM (FM K (Matrix.single (atO n : IdxO N M) (atO l) 1)))
    (fun k => N + k) soX (posO i₀ - N)
    (fun k hk => even_so (hQ (k + 1) (by omega)) (hQ k (by omega))) (fun k _ => rfl)
    (FM K (Matrix.single (atO N) (some (false, glE hN 0)) 1)) ((2 : K) ^ m₀)
    (polyTop (glX hN) 1 m₀) (posO i₀ - N) (le_refl _)
  have h3 := key.2.2
  have hstart : N + (posO i₀ - N) = posO i₀ := by omega
  have e : (1 : ℤ) + (m₀ : ℤ) + ((posO i₀ - N : ℕ) : ℤ) - 1 = ((m₀ + (posO i₀ - N) : ℕ) : ℤ) := by
    push_cast
    ring
  rw [Finset.empty_union, ← rowsO_eq_image hNle hB, htop, hstart,
    ← wCas_eq_chainSum odd lam hi (glE_lt_N hN m₀), smul_smul, e] at h3
  exact h3

/-- In that case the candidate is not zero. -/
theorem wCas_ne_zero_B [CharZero K] (odd : Bool) (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ Se odd) (hN : 0 < N) {m₀ : ℕ} (hm : m₀ < N)
    (hB : ∀ k, N ≤ k → k ≤ posO i₀ → k ∈ SeN odd N M) :
    wCas odd lam i₀ (some (false, glE hN m₀)) ≠ 0 := by
  have hNle : N ≤ posO i₀ := (Se_pos_bounds hi).1
  have hQ : ∀ k, k ≤ posO i₀ - N → N + k ∈ SeN odd N M :=
    fun k hk => hB (N + k) (Nat.le_add_right N k) (by omega)
  have hNmem : N ∈ SeN odd N M := hQ 0 (Nat.zero_le _)
  have hol := odd_letter (K := K) (atO_mem_Se hNmem) (glE_lt_N (M := M) hN 0)
  have hPt : (polyTop (K := K) (M := M) soX (polyTop (glX hN) 1 m₀) (posO i₀ - N)).IsHomogeneous
      (m₀ + (posO i₀ - N)) := by
    have h1 := polyTop_isHomogeneous (glX (K := K) (M := M) hN)
      (MvPolynomial.isHomogeneous_one _ _) m₀
    rw [Nat.zero_add] at h1
    exact polyTop_isHomogeneous soX h1 (posO i₀ - N)
  have hPt0 : polyTop (K := K) (M := M) soX (polyTop (glX hN) 1 m₀) (posO i₀ - N) ≠ 0 := by
    refine polyTop_ne_zero soX
      (polyTop_ne_zero (glX hN) one_ne_zero m₀ (fun k _ => lpolM_glX_ne_zero hN k) m₀ (le_refl _))
      (posO i₀ - N) (fun k hk => ?_) (posO i₀ - N) (le_refl _)
    exact lpolM_so_ne_zero (hQ (k + 1) (by omega)) (hQ k (by omega)) (by omega)
  have hc : ((4 : K) ^ (posO i₀ - N) * (2 : K) ^ m₀) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  intro h0
  refine not_mem_Fle_of_top hc hol.2 hol.1 hPt hPt0 (wCas_top_B odd lam hi hN hm hB) ?_
  rw [h0]
  exact Submodule.zero_mem _

end OddSingularVector
