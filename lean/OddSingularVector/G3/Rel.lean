/-
The bracket of `G(3)` in the enveloping algebra: `genG_mul`, from the defining relations `RelG`.

For every defining relation `a ~ b` of `UG` and every algebra homomorphism `φ` out of the free
algebra, `φ a = φ x φ y - (-1)^{|x||y|} φ y φ x` and `φ b = ∑ z, bcG x y z • φ z` for a pair of
basis elements `(x, y)` (`relG_image`). The right-hand sides are computed constructor by
constructor (`rhs_*`), from the kernel checks of `G3/RelChk.lean`:

* `RelG.g2` holds for every coefficient family `c` with
  `[mat x, mat y] = ∑ c_z mat z`; the coefficients of the table satisfy this identity
  (`comm_matG2`), and they are the only ones, since the matrices of `G_2` are linearly independent
  (`coeff_unique_G2`, by the dual linear forms `dualFunG`);
* `RelG.VV` holds for every `c` with `tr(X ∑ c_z mat z) = bW7(X e_p, e_q)` for all `X ∈ G_2`;
  `μ₇` of the table satisfies it (`trace_mu7G`), and it is the only one, since the trace form of
  `G_2` is non-degenerate (`coeff_unique_VV`, by the inverse `ginvFunG` of the Gram matrix).

Then `genG_mul` holds for the pairs of the relations, and for the reversed pairs by super
antisymmetry (`genG_mul_rev`). Everything needs `[CharZero K]` (the structure constants are
rational).
-/
import OddSingularVector.G3.RelChk

namespace OddSingularVector

open Finset

universe u v

/-! ### The positions of `G_2` -/

theorem isGNG_posNG (x : GenG) : isGNG (posNG x) = isGG x := by
  have h := chk_kindG
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h x (mem_posListG x)

theorem isGNG_posN2 (g : GenG2) : isGNG (posN2 g) = true := isGNG_posNG (.G g)

theorem of_isGNG {n : ℕ} (h : isGNG n = true) :
    n < 31 ∧ posN2 (gen2AtG n) = n ∧ genAtG n = .G (gen2AtG n) := by
  have hn : n < 40 := by
    by_contra hc
    have hlen : kindTabG.length ≤ n := by
      simp only [kindTabG, List.length_cons, List.length_nil]
      omega
    have e : kindNG n = 5 := List.getD_eq_default _ _ hlen
    simp [isGNG, e] at h
  have k := chk_gposG
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at k
  rcases k n (List.mem_range.mpr hn) with k | ⟨⟨k1, k2⟩, k3⟩
  · rw [h] at k
    exact absurd k (by decide)
  · exact ⟨k1, k2, k3⟩

theorem mem_gposLG {n : ℕ} : n ∈ gposLG ↔ n < 31 ∧ isGNG n = true := by
  simp [gposLG, List.mem_filter, List.mem_range]

theorem posN2_mem_gposLG (g : GenG2) : posN2 g ∈ gposLG :=
  mem_gposLG.mpr ⟨posNG_lt (.G g), isGNG_posN2 g⟩

theorem brNG_G2 (x y : GenG2) :
    ∀ p ∈ brNG (posN2 x) (posN2 y), isGNG p.1 = true := by
  have h := chk_GG
  simp only [List.all_eq_true] at h
  exact h _ (posN2_mem_gposLG x) _ (posN2_mem_gposLG y)

theorem mu7NG_G2 (p q : W7) : ∀ t ∈ mu7NG (idxWG p) (idxWG q), isGNG t.1 = true := by
  have h := chk_mu7G
  simp only [List.all_eq_true] at h
  exact h _ (List.mem_range.mpr (idxWG_lt p)) _ (List.mem_range.mpr (idxWG_lt q))

theorem genAtG_vposNG (p : W7) (d : Bool) : genAtG (vposNG (idxWG p) d) = .V p d := by
  rw [← posNG_V, genAtG_posNG]

theorem sum7G_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ((List.range 7).map f).sum = sum7G f := by
  show (List.map f [0, 1, 2, 3, 4, 5, 6]).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sum7G, add_zero]
  abel

/-! ### Sums -/

section Sums

variable {K : Type u} [Field K]

theorem lc_fintypeG {M : Type*} [AddCommGroup M] [Module K M] (w : GenG2 → M) (c : GenG2 →₀ K) :
    Finsupp.linearCombination K w c = ∑ g, c g • w g := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  intro i
  exact zero_smul _ _

theorem sum_cfG2_smul {M : Type*} [AddCommGroup M] [Module K M] (l : List (ℕ × ℤ))
    (hl : ∀ p ∈ l, isGNG p.1 = true) (Φ : GenG2 → M) :
    ∑ g, ((cfG l (posN2 g) : ℤ) : K) • Φ g
      = (l.map fun p => ((p.2 : ℤ) : K) • Φ (gen2AtG p.1)).sum :=
  sum_cfG_smul posN2 gen2AtG gen2AtG_posN2 Φ l (fun p hp => (of_isGNG (hl p hp)).2.1)

theorem sum_map_castG {α : Type*} (l : List α) (f : α → ℤ) (c : K) :
    (l.map fun t => ((f t : ℤ) : K) * c).sum = (((l.map f).sum : ℤ) : K) * c := by
  induction l with
  | nil => simp
  | cons t l ih => simp [ih, add_mul]

theorem sum_map_scaleG {M : Type*} [AddCommGroup M] [Module K M] (c : ℤ) (l : List (ℕ × ℤ))
    (g : ℕ → M) :
    ((scaleG c l).map fun p => ((p.2 : ℤ) : K) • g p.1).sum
      = ((c : ℤ) : K) • (l.map fun p => ((p.2 : ℤ) : K) • g p.1).sum := by
  induction l with
  | nil => simp [scaleG]
  | cons p l ih =>
    have e : scaleG c (p :: l) = (p.1, c * p.2) :: scaleG c l := rfl
    rw [e, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, smul_add, smul_smul]
    push_cast
    rfl

variable [CharZero K]

/-- A sum against the structure constants, through any sparse vector with the same
coefficients as the table. -/
theorem sum_bcG_smul_eq {M : Type*} [AddCommGroup M] [Module K M] (x y : GenG)
    (l : List (ℕ × ℤ)) (hl : eqCfG (brNG (posNG x) (posNG y)) l = true)
    (hl' : ∀ p ∈ l, p.1 < 31) (Φ : GenG → M) :
    ∑ z, (bcG x y z : K) • Φ z
      = (2 : K)⁻¹ • (l.map fun p => ((p.2 : ℤ) : K) • Φ (genAtG p.1)).sum := by
  rw [← sum_cfG_smul posNG genAtG genAtG_posNG Φ l (fun p hp => posNG_genAtG (hl' p hp)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [bcG_cast, bZG, cfG_eq_of_eqCfG hl, smul_smul, div_eq_inv_mul]

/-- When `[x, y]` lies in `G_2`. -/
theorem sum_bcG_G2_smul {M : Type*} [AddCommGroup M] [Module K M] (x y : GenG)
    (hl : ∀ p ∈ brNG (posNG x) (posNG y), isGNG p.1 = true) (Φ : GenG → M) :
    ∑ g, (bcG x y (.G g) : K) • Φ (.G g) = ∑ z, (bcG x y z : K) • Φ z := by
  rw [sum_bcG_smul]
  have h := sum_cfG2_smul (K := K) _ hl (fun g => Φ (.G g))
  rw [← List.map_congr_left (fun p hp => by rw [(of_isGNG (hl p hp)).2.2]), ← h,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [bcG_cast, smul_smul, div_eq_inv_mul]
  rfl

end Sums

/-! ### The matrices of `G_2`: commutators, linear independence, the Gram matrix -/

section Matrices

variable {K : Type u} [Field K] [CharZero K]

theorem matG2_mul_apply (x y : GenG2) (i j : W7) :
    (matG2 K x * matG2 K y) i j
      = ((sum7G fun R => mZG (posN2 x) (idxWG i) R * mZG (posN2 y) R (idxWG j) : ℤ) : K) / 4 := by
  rw [Matrix.mul_apply]
  simp only [matG2_eq]
  rw [sum_W7G (fun R =>
    (mZG (posN2 x) (idxWG i) R : K) / 2 * ((mZG (posN2 y) R (idxWG j) : K) / 2))]
  simp only [sum7G]
  push_cast
  ring

/-- **The brackets of `G_2` are the commutators of the matrices.** -/
theorem comm_matG2 (x y : GenG2) :
    matG2 K x * matG2 K y - matG2 K y * matG2 K x
      = ∑ g, (bcG (.G x) (.G y) (.G g) : K) • matG2 K g := by
  ext i j
  rw [Matrix.sub_apply, matG2_mul_apply, matG2_mul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hl := brNG_G2 x y
  have h := sum_cfG2_smul (K := K) _ hl (fun g => matG2 K g i j)
  simp only [smul_eq_mul] at h
  have e : ∀ g, (bcG (.G x) (.G y) (.G g) : K) * matG2 K g i j
      = 2⁻¹ * (((cfG (brNG (posN2 x) (posN2 y)) (posN2 g) : ℤ) : K) * matG2 K g i j) := by
    intro g
    rw [bcG_cast]
    unfold bZG
    simp only [posNG]
    ring
  rw [Finset.sum_congr rfl fun g _ => e g, ← Finset.mul_sum, h]
  have e2 : ((brNG (posN2 x) (posN2 y)).map fun p => ((p.2 : ℤ) : K) * matG2 K (gen2AtG p.1) i j)
      = (brNG (posN2 x) (posN2 y)).map fun p =>
          ((p.2 * mZG p.1 (idxWG i) (idxWG j) : ℤ) : K) * 2⁻¹ :=
    List.map_congr_left fun p hp => by
      rw [matG2_eq, (of_isGNG (hl p hp)).2.1]
      push_cast
      ring
  rw [e2, sum_map_castG]
  have c := chk_comG (posN2_mem_gposLG x) (posN2_mem_gposLG y)
  unfold comChkG at c
  simp only [List.all_eq_true, beq_iff_eq] at c
  rw [← c _ (List.mem_range.mpr (idxWG_lt i)) _ (List.mem_range.mpr (idxWG_lt j))]
  simp only [sum7G]
  push_cast
  ring

/-- The linear form on matrices dual to the matrix of `g'`. -/
def dualFunG (g' : GenG2) (X : Matrix W7 W7 K) : K :=
  ((dualNG (posN2 g')).map fun t => ((t.2 : ℤ) : K) * X (wAtG (t.1 / 7)) (wAtG (t.1 % 7))).sum

theorem dualFunG_mat (g g' : GenG2) : dualFunG g' (matG2 K g) = if g = g' then 1 else 0 := by
  have k := chk_dualG
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at k
  obtain ⟨k1, k2⟩ := k _ (posN2_mem_gposLG g')
  have e := k2 _ (posN2_mem_gposLG g)
  unfold dualFunG
  have e2 : ((dualNG (posN2 g')).map fun t =>
        ((t.2 : ℤ) : K) * matG2 K g (wAtG (t.1 / 7)) (wAtG (t.1 % 7)))
      = (dualNG (posN2 g')).map fun t => ((t.2 * mZkG (posN2 g) t.1 : ℤ) : K) * 2⁻¹ :=
    List.map_congr_left fun t ht => by
      have h49 := k1 t ht
      rw [matG2_eq, idxWG_wAtG (by omega), idxWG_wAtG (by omega)]
      simp only [mZG, Nat.div_add_mod]
      push_cast
      ring
  rw [e2, sum_map_castG, e]
  by_cases hg : g = g'
  · subst hg
    simp
  · rw [ite_eq_right (fun h' => hg (posN2_injective h')), ite_eq_right hg]
    simp

theorem dualFunG_sum (a : GenG2 → K) (g' : GenG2) :
    dualFunG g' (∑ g, a g • matG2 K g) = a g' := by
  have lin : ∀ l : List (ℕ × ℤ),
      (l.map fun t =>
          ((t.2 : ℤ) : K) * (∑ g, a g • matG2 K g) (wAtG (t.1 / 7)) (wAtG (t.1 % 7))).sum
        = ∑ g, a g * (l.map fun t =>
            ((t.2 : ℤ) : K) * matG2 K g (wAtG (t.1 / 7)) (wAtG (t.1 % 7))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, List.map_cons, List.sum_cons]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      ring
  unfold dualFunG
  rw [lin]
  show ∑ g, a g * dualFunG g' (matG2 K g) = a g'
  simp only [dualFunG_mat, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- **The matrices of `G_2` are linearly independent.** -/
theorem coeff_unique_G2 {a b : GenG2 → K}
    (h : ∑ g, a g • matG2 K g = ∑ g, b g • matG2 K g) (g : GenG2) : a g = b g := by
  rw [← dualFunG_sum a g, h, dualFunG_sum]

theorem trace_matG2 (y g : GenG2) :
    Matrix.trace (matG2 K y * matG2 K g) = (gramZG (posN2 y) (posN2 g) : K) / 4 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matG2_eq]
  rw [sum_W7G (fun I => ∑ r : W7, (mZG (posN2 y) I (idxWG r) : K) / 2 *
    ((mZG (posN2 g) (idxWG r) I : K) / 2))]
  have e : ∀ I,
      ∑ r : W7, (mZG (posN2 y) I (idxWG r) : K) / 2 * ((mZG (posN2 g) (idxWG r) I : K) / 2)
      = sum7G fun R => (mZG (posN2 y) I R : K) / 2 * ((mZG (posN2 g) R I : K) / 2) :=
    fun I => sum_W7G (fun R => (mZG (posN2 y) I R : K) / 2 * ((mZG (posN2 g) R I : K) / 2))
  simp only [e, gramZG, sum7G]
  push_cast
  ring

omit [CharZero K] in
theorem trace_matG2_sum (y : GenG2) (a : GenG2 → K) :
    Matrix.trace (matG2 K y * ∑ g, a g • matG2 K g)
      = ∑ g, a g * Matrix.trace (matG2 K y * matG2 K g) := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The inverse of the Gram matrix, as linear forms on the functions on `G_2`. -/
def ginvFunG (g' : GenG2) (f : GenG2 → K) : K :=
  ((ginvNG (posN2 g')).map fun t => ((t.2 : ℤ) : K) * f (gen2AtG t.1)).sum / 6

theorem ginvFunG_trace (g g' : GenG2) :
    ginvFunG g' (fun y => Matrix.trace (matG2 K y * matG2 K g)) = if g = g' then 1 else 0 := by
  have k := chk_ginvG
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨k1, k2⟩ := k _ (posN2_mem_gposLG g')
  have e := k2 _ (posN2_mem_gposLG g)
  unfold ginvFunG
  have e2 : ((ginvNG (posN2 g')).map fun t =>
        ((t.2 : ℤ) : K) * Matrix.trace (matG2 K (gen2AtG t.1) * matG2 K g))
      = (ginvNG (posN2 g')).map fun t => ((t.2 * gramZG t.1 (posN2 g) : ℤ) : K) * 4⁻¹ :=
    List.map_congr_left fun t ht => by
      rw [trace_matG2, (of_isGNG (k1 t ht)).2.1]
      push_cast
      ring
  rw [e2, sum_map_castG, e]
  by_cases hg : g = g'
  · subst hg
    norm_num
  · rw [ite_eq_right (fun h' => hg (posN2_injective h')), ite_eq_right hg]
    simp

theorem ginvFunG_sum (a : GenG2 → K) (g' : GenG2) :
    ginvFunG g' (fun y => Matrix.trace (matG2 K y * ∑ g, a g • matG2 K g)) = a g' := by
  have lin : ∀ l : List (ℕ × ℤ),
      (l.map fun t =>
          ((t.2 : ℤ) : K) * Matrix.trace (matG2 K (gen2AtG t.1) * ∑ g, a g • matG2 K g)).sum
        = ∑ g, a g * (l.map fun t =>
            ((t.2 : ℤ) : K) * Matrix.trace (matG2 K (gen2AtG t.1) * matG2 K g)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, ih, trace_matG2_sum]
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      ring
  unfold ginvFunG
  rw [lin, Finset.sum_div]
  have e : ∀ g, a g * ((ginvNG (posN2 g')).map fun t =>
        ((t.2 : ℤ) : K) * Matrix.trace (matG2 K (gen2AtG t.1) * matG2 K g)).sum / 6
      = a g * ginvFunG g' (fun y => Matrix.trace (matG2 K y * matG2 K g)) := by
    intro g
    unfold ginvFunG
    ring
  simp only [e, ginvFunG_trace, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- **The trace form of `G_2` is non-degenerate.** -/
theorem coeff_unique_VV {a b : GenG2 → K}
    (h : ∀ y, Matrix.trace (matG2 K y * ∑ g, a g • matG2 K g)
      = Matrix.trace (matG2 K y * ∑ g, b g • matG2 K g)) (g : GenG2) : a g = b g := by
  rw [← ginvFunG_sum a g, ← ginvFunG_sum b g]
  exact congrArg (ginvFunG g) (funext h)

variable (K) in
/-- The coefficients of `μ₇(p, q)`. -/
def mu7cG (p q : W7) (g : GenG2) : K := (cfG (mu7NG (idxWG p) (idxWG q)) (posN2 g) : K) / 6

/-- **`μ₇` of the table satisfies the trace condition of `RelG.VV`.** -/
theorem trace_mu7G (p q : W7) (y : GenG2) :
    Matrix.trace (matG2 K y * ∑ g, mu7cG K p q g • matG2 K g) = ∑ r, matG2 K y r p * bW7 K r q := by
  rw [trace_matG2_sum]
  have hl := mu7NG_G2 p q
  have h := sum_cfG2_smul (K := K) _ hl (fun g => Matrix.trace (matG2 K y * matG2 K g))
  simp only [smul_eq_mul] at h
  have e : ∀ g, mu7cG K p q g * Matrix.trace (matG2 K y * matG2 K g)
      = 6⁻¹ * (((cfG (mu7NG (idxWG p) (idxWG q)) (posN2 g) : ℤ) : K) *
          Matrix.trace (matG2 K y * matG2 K g)) := by
    intro g
    unfold mu7cG
    ring
  rw [Finset.sum_congr rfl fun g _ => e g, ← Finset.mul_sum, h]
  have e2 : ((mu7NG (idxWG p) (idxWG q)).map fun t =>
        ((t.2 : ℤ) : K) * Matrix.trace (matG2 K y * matG2 K (gen2AtG t.1)))
      = (mu7NG (idxWG p) (idxWG q)).map fun t => ((t.2 * gramZG (posN2 y) t.1 : ℤ) : K) * 4⁻¹ :=
    List.map_congr_left fun t ht => by
      rw [trace_matG2, (of_isGNG (hl t ht)).2.1]
      push_cast
      ring
  rw [e2, sum_map_castG]
  have c := chk_traceG
  simp only [List.all_eq_true, beq_iff_eq] at c
  rw [c _ (posN2_mem_gposLG y) _ (List.mem_range.mpr (idxWG_lt p)) _
    (List.mem_range.mpr (idxWG_lt q))]
  simp only [matG2_eq, bW7_eq]
  rw [sum_W7G (fun R => (mZG (posN2 y) R (idxWG p) : K) / 2 * (bW7ZG R (idxWG q) : K))]
  simp only [sum7G]
  push_cast
  ring

end Matrices

/-! ### The right-hand sides of the relations -/

section Relations

variable {K : Type u} [Field K] [CharZero K] {A : Type v} [Ring A] [Algebra K A]
  (φ : FreeAlgebra K GenG →ₐ[K] A)

theorem rhs_zero (x y : GenG) (h : brNG (posNG x) (posNG y) = []) :
    (0 : A) = ∑ z, (bcG x y z : K) • φ (ιG K z) := by
  rw [sum_bcG_smul, h]
  simp

theorem rhs_single (x y : GenG) {n : ℕ} {c : ℤ} (h : brNG (posNG x) (posNG y) = [(n, c)]) :
    ∑ z, (bcG x y z : K) • φ (ιG K z) = ((c : K) / 2) • φ (ιG K (genAtG n)) := by
  rw [sum_bcG_smul, h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_smul]
  congr 1
  ring

/-- `RelG.g2`: the coefficients are those of the table, by linear independence. -/
theorem rhs_g2 (x y : GenG2) (c : GenG2 →₀ K)
    (hc : matG2 K x * matG2 K y - matG2 K y * matG2 K x
      = Finsupp.linearCombination K (matG2 K) c) :
    φ (Finsupp.linearCombination K (fun z => ιG K (.G z)) c)
      = ∑ z, (bcG (.G x) (.G y) z : K) • φ (ιG K z) := by
  have hu := coeff_unique_G2 (a := fun g => c g)
    (b := fun g => (bcG (.G x) (.G y) (.G g) : K)) (by rw [← lc_fintypeG, ← hc, comm_matG2])
  rw [lc_fintypeG, map_sum]
  simp only [map_smul]
  simp only [hu]
  exact sum_bcG_G2_smul (.G x) (.G y) (brNG_G2 x y) (fun z => φ (ιG K z))

theorem rhs_g2sl2 (x : GenG2) (B : GenG) (hB : B = .E ∨ B = .F ∨ B = .H) :
    (0 : A) = ∑ z, (bcG (.G x) B z : K) • φ (ιG K z) := by
  have h := chk_Gsl
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h _ (posN2_mem_gposLG x)
  rcases hB with rfl | rfl | rfl
  · exact rhs_zero φ _ _ h1
  · exact rhs_zero φ _ _ h2
  · exact rhs_zero φ _ _ h3

theorem rhs_hE : φ ((2 : K) • ιG K .E) = ∑ z, (bcG .H .E z : K) • φ (ιG K z) := by
  rw [rhs_single φ .H .E chk_sl.1, map_smul]
  norm_num
  rfl

theorem rhs_hF : φ ((-2 : K) • ιG K .F) = ∑ z, (bcG .H .F z : K) • φ (ιG K z) := by
  rw [rhs_single φ .H .F chk_sl.2.1, map_smul]
  norm_num
  rfl

theorem rhs_eF : φ (ιG K .H) = ∑ z, (bcG .E .F z : K) • φ (ιG K z) := by
  rw [rhs_single φ .E .F chk_sl.2.2.1]
  norm_num
  rfl

/-- `RelG.g2V`: the action of `G_2` on the odd part. -/
theorem rhs_g2V (x : GenG2) (p : W7) (d : Bool) :
    φ (∑ q, matG2 K x q p • ιG K (.V q d)) = ∑ z, (bcG (.G x) (.V p d) z : K) • φ (ιG K z) := by
  have h := chk_GV
  simp only [List.all_eq_true] at h
  have h1 := h _ (posN2_mem_gposLG x) _ (List.mem_range.mpr (idxWG_lt p)) d (by cases d <;> simp)
  have hv := chk_vposG
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  rw [sum_bcG_smul_eq (.G x) (.V p d) _ h1 (fun t ht => by
    simp only [gvLG, List.mem_map, List.mem_range] at ht
    obtain ⟨Q, hQ, rfl⟩ := ht
    exact (hv Q (List.mem_range.mpr hQ) d (by cases d <;> simp)).1)]
  rw [map_sum]
  simp only [map_smul, matG2_eq]
  have e : ∀ q : W7, ((mZG (posN2 x) (idxWG q) (idxWG p) : K) / 2) • φ (ιG K (.V q d))
      = (fun Q => ((mZG (posN2 x) Q (idxWG p) : K) / 2) • φ (ιG K (genAtG (vposNG Q d))))
          (idxWG q) := by
    intro q
    simp only [genAtG_vposNG]
  rw [Finset.sum_congr rfl fun q _ => e q,
    sum_W7G (fun Q => ((mZG (posN2 x) Q (idxWG p) : K) / 2) • φ (ιG K (genAtG (vposNG Q d))))]
  simp only [gvLG, List.map_map, Function.comp_def]
  rw [sum7G_range]
  simp only [sum7G, smul_add, smul_smul, div_eq_inv_mul]

/-- `RelG.sl2V`: the action of `sl(2)` on the odd part. -/
theorem rhs_sl2V (B : GenG) (hB : B = .E ∨ B = .F ∨ B = .H) (p : W7) (d : Bool) :
    φ (sl2V K B d p) = ∑ z, (bcG B (.V p d) z : K) • φ (ιG K z) := by
  have h := chk_slV
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨c1, c2⟩, c3⟩ := h _ (List.mem_range.mpr (idxWG_lt p)) d (by cases d <;> simp)
  rcases hB with rfl | rfl | rfl <;> cases d <;> simp only [Bool.false_eq_true, ite_false,
    ite_true] at c1 c2 c3
  · rw [← rhs_zero φ .E (.V p false) c1]
    simp [sl2V]
  · rw [rhs_single φ .E (.V p true) c1, genAtG_vposNG]
    simp [sl2V]
  · rw [rhs_single φ .F (.V p false) c2, genAtG_vposNG]
    simp [sl2V]
  · rw [← rhs_zero φ .F (.V p true) c2]
    simp [sl2V]
  · rw [rhs_single φ .H (.V p false) c3, genAtG_vposNG]
    simp [sl2V, sgnG]
  · rw [rhs_single φ .H (.V p true) c3, genAtG_vposNG]
    simp [sl2V, sgnG]

/-- `RelG.VV`: the coefficients of `μ₇` are those of the table, since the trace form of `G_2` is
non-degenerate. -/
theorem rhs_VV (p q : W7) (d d' : Bool) (c : GenG2 →₀ K)
    (hc : ∀ y : GenG2, Matrix.trace (matG2 K y * Finsupp.linearCombination K (matG2 K) c)
      = ∑ r, matG2 K y r p * bW7 K r q) :
    φ ((3 * psiG K d d') • Finsupp.linearCombination K (fun z => ιG K (.G z)) c
        - (2 * bW7 K p q) • momG K d d')
      = ∑ z, (bcG (.V p d) (.V q d') z : K) • φ (ιG K z) := by
  have hu : ∀ g, c g = mu7cG K p q g :=
    coeff_unique_VV (fun y => by rw [← lc_fintypeG, hc y, trace_mu7G])
  have hl := mu7NG_G2 p q
  have hS : ∑ g, mu7cG K p q g • φ (ιG K (.G g))
      = (6 : K)⁻¹ • ((mu7NG (idxWG p) (idxWG q)).map fun t =>
          ((t.2 : ℤ) : K) • φ (ιG K (genAtG t.1))).sum := by
    rw [← List.map_congr_left (fun t ht => by rw [(of_isGNG (hl t ht)).2.2]),
      ← sum_cfG2_smul (K := K) _ hl (fun g => φ (ιG K (.G g))), Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mu7cG, smul_smul, div_eq_inv_mul]
  have h := chk_VV
  simp only [List.all_eq_true] at h
  have hv := h _ (List.mem_range.mpr (idxWG_lt p)) _ (List.mem_range.mpr (idxWG_lt q)) d
    (by cases d <;> simp) d' (by cases d' <;> simp)
  rw [sum_bcG_smul_eq (.V p d) (.V q d') _ hv (fun t ht => by
    simp only [vvLG, List.mem_append, scaleG, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at ht
    rcases ht with ⟨t', ht', rfl⟩ | rfl | rfl | rfl
    · exact (of_isGNG (hl t' ht')).1
    all_goals norm_num)]
  rw [lc_fintypeG, map_sub, map_smul, map_smul, map_sum]
  simp only [map_smul, hu]
  rw [hS, psiG_eq, bW7_eq]
  simp only [vvLG, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [sum_map_scaleG (K := K) (psiZG d d') _ (fun n => φ (ιG K (genAtG n)))]
  have g0 : genAtG 0 = .E := rfl
  have g30 : genAtG 30 = .F := rfl
  have g16 : genAtG 16 = .H := rfl
  simp only [g0, g30, g16]
  cases d <;> cases d' <;> simp [momG, psiZG] <;> module

end Relations

/-! ### The relations -/

section Image

variable {K : Type u} [Field K] [CharZero K] {A : Type v} [Ring A] [Algebra K A]

/-- **Every defining relation of `UG` is a bracket relation of the table**: for every algebra
homomorphism `φ` out of the free algebra. -/
theorem relG_image (φ : FreeAlgebra K GenG →ₐ[K] A) {a b : FreeAlgebra K GenG}
    (h : RelG K a b) :
    ∃ x y : GenG, φ a = φ (ιG K x) * φ (ιG K y) - sgG K x y • (φ (ιG K y) * φ (ιG K x)) ∧
      φ b = ∑ z, (bcG x y z : K) • φ (ιG K z) := by
  cases h with
  | g2 x y c hc => exact ⟨.G x, .G y, by simp [sgG, gparG], rhs_g2 φ x y c hc⟩
  | g2sl2 x B hB =>
    refine ⟨.G x, B, ?_, by rw [map_zero]; exact rhs_g2sl2 φ x B hB⟩
    rcases hB with rfl | rfl | rfl <;> simp [sgG, gparG]
  | hE => exact ⟨.H, .E, by simp [sgG, gparG], rhs_hE φ⟩
  | hF => exact ⟨.H, .F, by simp [sgG, gparG], rhs_hF φ⟩
  | eF => exact ⟨.E, .F, by simp [sgG, gparG], rhs_eF φ⟩
  | g2V x p d => exact ⟨.G x, .V p d, by simp [sgG, gparG], rhs_g2V φ x p d⟩
  | sl2V B hB p d =>
    refine ⟨B, .V p d, ?_, rhs_sl2V φ B hB p d⟩
    rcases hB with rfl | rfl | rfl <;> simp [sgG, gparG]
  | VV p q d d' c hc =>
    exact ⟨.V p d, .V q d', by simp [sgG, gparG], rhs_VV φ p q d d' c hc⟩

end Image

/-! ### The bracket in `UG` -/

section Bracket

variable {K : Type u} [Field K] [CharZero K]

omit [CharZero K] in
theorem genG_mul_of_eq {x y : GenG}
    (h : genG K x * genG K y - sgG K x y • (genG K y * genG K x)
      = ∑ z, (bcG x y z : K) • genG K z) :
    genG K x * genG K y = sgG K x y • (genG K y * genG K x) + ∑ z, (bcG x y z : K) • genG K z := by
  rw [← h]
  abel

omit [CharZero K] in
theorem genG_mul_of_rel {a b : FreeAlgebra K GenG} (r : RelG K a b) {x y : GenG}
    (ha : RingQuot.mkAlgHom K (RelG K) a
      = genG K x * genG K y - sgG K x y • (genG K y * genG K x))
    (hb : RingQuot.mkAlgHom K (RelG K) b = ∑ z, (bcG x y z : K) • genG K z) :
    genG K x * genG K y = sgG K x y • (genG K y * genG K x) + ∑ z, (bcG x y z : K) • genG K z :=
  genG_mul_of_eq (by rw [← ha, ← hb]; exact RingQuot.mkAlgHom_rel K r)

/-- The bracket relation for the reversed pair, by super antisymmetry. -/
theorem genG_mul_rev {x y : GenG}
    (h : genG K x * genG K y
      = sgG K x y • (genG K y * genG K x) + ∑ z, (bcG x y z : K) • genG K z) :
    genG K y * genG K x = sgG K y x • (genG K x * genG K y) + ∑ z, (bcG y x z : K) • genG K z := by
  have e : ∑ z, (bcG y x z : K) • genG K z = -(sgG K x y • ∑ z, (bcG x y z : K) • genG K z) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [bcG_antisymm, smul_smul, neg_mul, neg_smul]
  rw [e, sgG_comm, h, smul_add, smul_smul, sgG_mul_self, one_smul]
  abel

theorem genG_mul_GG (x y : GenG2) :
    genG K (.G x) * genG K (.G y)
      = sgG K (.G x) (.G y) • (genG K (.G y) * genG K (.G x))
        + ∑ z, (bcG (.G x) (.G y) z : K) • genG K z := by
  let c : GenG2 →₀ K := Finsupp.equivFunOnFinite.symm fun g => (bcG (.G x) (.G y) (.G g) : K)
  have hc : matG2 K x * matG2 K y - matG2 K y * matG2 K x
      = Finsupp.linearCombination K (matG2 K) c := by
    rw [lc_fintypeG, comm_matG2]
    rfl
  exact genG_mul_of_rel (RelG.g2 x y c hc) (by simp [sgG, gparG]; rfl)
    (rhs_g2 (RingQuot.mkAlgHom K (RelG K)) x y c hc)

theorem genG_mul_Gsl (x : GenG2) (B : GenG) (hB : B = .E ∨ B = .F ∨ B = .H) :
    genG K (.G x) * genG K B
      = sgG K (.G x) B • (genG K B * genG K (.G x)) + ∑ z, (bcG (.G x) B z : K) • genG K z := by
  refine genG_mul_of_rel (RelG.g2sl2 x B hB) ?_ (by
    rw [map_zero]; exact rhs_g2sl2 (RingQuot.mkAlgHom K (RelG K)) x B hB)
  rcases hB with rfl | rfl | rfl <;> simp [sgG, gparG] <;> rfl

theorem genG_mul_HE :
    genG K .H * genG K .E = sgG K .H .E • (genG K .E * genG K .H)
      + ∑ z, (bcG .H .E z : K) • genG K z :=
  genG_mul_of_rel RelG.hE (by simp [sgG, gparG]; rfl) (rhs_hE (RingQuot.mkAlgHom K (RelG K)))

theorem genG_mul_HF :
    genG K .H * genG K .F = sgG K .H .F • (genG K .F * genG K .H)
      + ∑ z, (bcG .H .F z : K) • genG K z :=
  genG_mul_of_rel RelG.hF (by simp [sgG, gparG]; rfl) (rhs_hF (RingQuot.mkAlgHom K (RelG K)))

theorem genG_mul_EF :
    genG K .E * genG K .F = sgG K .E .F • (genG K .F * genG K .E)
      + ∑ z, (bcG .E .F z : K) • genG K z :=
  genG_mul_of_rel RelG.eF (by simp [sgG, gparG]; rfl) (rhs_eF (RingQuot.mkAlgHom K (RelG K)))

theorem genG_mul_GV (x : GenG2) (p : W7) (d : Bool) :
    genG K (.G x) * genG K (.V p d) = sgG K (.G x) (.V p d) • (genG K (.V p d) * genG K (.G x))
      + ∑ z, (bcG (.G x) (.V p d) z : K) • genG K z :=
  genG_mul_of_rel (RelG.g2V x p d) (by simp [sgG, gparG]; rfl)
    (rhs_g2V (RingQuot.mkAlgHom K (RelG K)) x p d)

theorem genG_mul_slV (B : GenG) (hB : B = .E ∨ B = .F ∨ B = .H) (p : W7) (d : Bool) :
    genG K B * genG K (.V p d) = sgG K B (.V p d) • (genG K (.V p d) * genG K B)
      + ∑ z, (bcG B (.V p d) z : K) • genG K z := by
  refine genG_mul_of_rel (RelG.sl2V B hB p d) ?_
    (rhs_sl2V (RingQuot.mkAlgHom K (RelG K)) B hB p d)
  rcases hB with rfl | rfl | rfl <;> simp [sgG, gparG] <;> rfl

theorem genG_mul_VV (p q : W7) (d d' : Bool) :
    genG K (.V p d) * genG K (.V q d')
      = sgG K (.V p d) (.V q d') • (genG K (.V q d') * genG K (.V p d))
        + ∑ z, (bcG (.V p d) (.V q d') z : K) • genG K z := by
  let c : GenG2 →₀ K := Finsupp.equivFunOnFinite.symm (mu7cG K p q)
  have hc : ∀ y : GenG2, Matrix.trace (matG2 K y * Finsupp.linearCombination K (matG2 K) c)
      = ∑ r, matG2 K y r p * bW7 K r q := fun y => by
    rw [lc_fintypeG]
    exact trace_mu7G p q y
  exact genG_mul_of_rel (RelG.VV p q d d' c hc) (by simp [sgG, gparG]; rfl)
    (rhs_VV (RingQuot.mkAlgHom K (RelG K)) p q d d' c hc)

theorem genG_mul_self {x : GenG} (hx : gparG x = false) (h : brNG (posNG x) (posNG x) = []) :
    genG K x * genG K x = sgG K x x • (genG K x * genG K x) + ∑ z, (bcG x x z : K) • genG K z := by
  have e : (0 : UG K) = ∑ z, (bcG x x z : K) • genG K z :=
    rhs_zero (RingQuot.mkAlgHom K (RelG K)) x x h
  rw [← e]
  simp [sgG, hx]

/-- **The bracket in `UG`**: `x y = (-1)^{|x||y|} y x + [x, y]` for basis elements, with the
structure constants of the table. -/
theorem genG_mul (x y : GenG) :
    genG K x * genG K y = sgG K x y • (genG K y * genG K x) + ∑ z, (bcG x y z : K) • genG K z := by
  rcases x with g | _ | _ | _ | ⟨p, d⟩ <;> rcases y with g' | _ | _ | _ | ⟨q, d'⟩
  · exact genG_mul_GG g g'
  · exact genG_mul_Gsl g .E (Or.inl rfl)
  · exact genG_mul_Gsl g .F (Or.inr (Or.inl rfl))
  · exact genG_mul_Gsl g .H (Or.inr (Or.inr rfl))
  · exact genG_mul_GV g q d'
  · exact genG_mul_rev (genG_mul_Gsl g' .E (Or.inl rfl))
  · exact genG_mul_self rfl chk_sl.2.2.2.1
  · exact genG_mul_EF
  · exact genG_mul_rev genG_mul_HE
  · exact genG_mul_slV .E (Or.inl rfl) q d'
  · exact genG_mul_rev (genG_mul_Gsl g' .F (Or.inr (Or.inl rfl)))
  · exact genG_mul_rev genG_mul_EF
  · exact genG_mul_self rfl chk_sl.2.2.2.2.1
  · exact genG_mul_rev genG_mul_HF
  · exact genG_mul_slV .F (Or.inr (Or.inl rfl)) q d'
  · exact genG_mul_rev (genG_mul_Gsl g' .H (Or.inr (Or.inr rfl)))
  · exact genG_mul_HE
  · exact genG_mul_HF
  · exact genG_mul_self rfl chk_sl.2.2.2.2.2
  · exact genG_mul_slV .H (Or.inr (Or.inr rfl)) q d'
  · exact genG_mul_rev (genG_mul_GV g' p d)
  · exact genG_mul_rev (genG_mul_slV .E (Or.inl rfl) p d)
  · exact genG_mul_rev (genG_mul_slV .F (Or.inr (Or.inl rfl)) p d)
  · exact genG_mul_rev (genG_mul_slV .H (Or.inr (Or.inr rfl)) p d)
  · exact genG_mul_VV p q d d'

end Bracket

end OddSingularVector
