/-
The bracket of `F(4)` in the enveloping algebra: `genF_mul`, from the defining relations `RelF`.

For every defining relation `a ~ b` of `UF4` and every algebra homomorphism `φ` out of the free
algebra, `φ a = φ x φ y - (-1)^{|x||y|} φ y φ x` and `φ b = ∑ z, bcF x y z • φ z` for a pair of
basis elements `(x, y)` (`relF_image`). The right-hand sides are computed constructor by
constructor (`rhsF_*`), from the kernel checks of `F4/RelChk.lean`:

* `RelF.VV` holds for every `c` with `tr(X ∑ c_z mat z) = ω(σ(X) s, t)` for all `X ∈ so(7)`;
  `μ₇` of the table satisfies it (`trace_mu7F`), and it is the only one, since the trace form of
  `so(7)` is non-degenerate (`coeff_unique_VVF`, by the inverse `ginvFunF` of the Gram matrix);
* `RelF.b7` holds for every coefficient family `c` with `[mat x, mat y] = ∑ c_z mat z`; the
  coefficients of the table satisfy this identity (`comm_matB7`), and they are the only ones,
  since the matrices of `so(7)` are linearly independent (`coeff_unique_B7`, from the
  non-degeneracy of the trace form);
* `RelF.b7V`: the spin matrices from the table (`spinF_eq`).

Then `genF_mul` holds for the pairs of the relations, and for the reversed pairs by super
antisymmetry (`genF_mul_rev`). Everything needs `[CharZero K]` (the structure constants are
rational).

This follows `G3/Rel.lean`.
-/
import OddSingularVector.F4.RelChk

namespace OddSingularVector

open Finset

universe u v

/-! ### The positions of `so(7)` -/

theorem isGNF_posNF (x : GenF) : isGNF (posNF x) = isGF x := by
  have h := chk_kindF
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h x (mem_posListF x)

theorem isGNF_posNB7 (g : GenB7) : isGNF (posNB7 g) = true := isGNF_posNF (.G g)

theorem of_isGNF {n : ℕ} (h : isGNF n = true) :
    n < 40 ∧ posNB7 (genB7AtF n) = n ∧ genAtF n = .G (genB7AtF n) := by
  have hn : n < 48 := by
    by_contra hc
    have hlen : kindTabF.length ≤ n := by
      simp only [kindTabF, List.length_cons, List.length_nil]
      omega
    have e : kindNF n = 5 := List.getD_eq_default _ _ hlen
    simp [isGNF, e] at h
  have k := chk_gposF
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at k
  rcases k n (List.mem_range.mpr hn) with k | ⟨⟨k1, k2⟩, k3⟩
  · rw [h] at k
    exact absurd k (by decide)
  · exact ⟨k1, k2, k3⟩

theorem mem_gposLF {n : ℕ} : n ∈ gposLF ↔ n < 40 ∧ isGNF n = true := by
  simp [gposLF, List.mem_filter, List.mem_range]

theorem posNB7_mem_gposLF (g : GenB7) : posNB7 g ∈ gposLF :=
  mem_gposLF.mpr ⟨posNF_lt (.G g), isGNF_posNB7 g⟩

theorem brNF_B7 (x y : GenB7) :
    ∀ p ∈ brNF (posNB7 x) (posNB7 y), isGNF p.1 = true := by
  have h := chk_GGF
  simp only [List.all_eq_true] at h
  exact h _ (posNB7_mem_gposLF x) _ (posNB7_mem_gposLF y)

theorem mu7NF_B7 (s t : SpinF) : ∀ p ∈ mu7NF (idxSF s) (idxSF t), isGNF p.1 = true := by
  have h := chk_mu7F
  simp only [List.all_eq_true] at h
  exact h _ (List.mem_range.mpr (idxSF_lt s)) _ (List.mem_range.mpr (idxSF_lt t))

/-! ### Sums -/

section Sums

variable {K : Type u} [Field K]

theorem lc_fintypeF {M : Type*} [AddCommGroup M] [Module K M] (w : GenB7 → M) (c : GenB7 →₀ K) :
    Finsupp.linearCombination K w c = ∑ g, c g • w g := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  intro i
  exact zero_smul _ _

theorem sum_cfB7_smul {M : Type*} [AddCommGroup M] [Module K M] (l : List (ℕ × ℤ))
    (hl : ∀ p ∈ l, isGNF p.1 = true) (Φ : GenB7 → M) :
    ∑ g, ((cfF l (posNB7 g) : ℤ) : K) • Φ g
      = (l.map fun p => ((p.2 : ℤ) : K) • Φ (genB7AtF p.1)).sum :=
  sum_cfF_smul posNB7 genB7AtF genB7AtF_posNB7 Φ l (fun p hp => (of_isGNF (hl p hp)).2.1)

theorem sum_map_castF {α : Type*} (l : List α) (f : α → ℤ) (c : K) :
    (l.map fun t => ((f t : ℤ) : K) * c).sum = (((l.map f).sum : ℤ) : K) * c := by
  induction l with
  | nil => simp
  | cons t l ih => simp [ih, add_mul]

theorem sum_map_scaleF {M : Type*} [AddCommGroup M] [Module K M] (c : ℤ) (l : List (ℕ × ℤ))
    (g : ℕ → M) :
    ((scaleF c l).map fun p => ((p.2 : ℤ) : K) • g p.1).sum
      = ((c : ℤ) : K) • (l.map fun p => ((p.2 : ℤ) : K) • g p.1).sum := by
  induction l with
  | nil => simp [scaleF]
  | cons p l ih =>
    have e : scaleF c (p :: l) = (p.1, c * p.2) :: scaleF c l := rfl
    rw [e, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, smul_add, smul_smul]
    push_cast
    rfl

variable [CharZero K]

/-- A sum against the structure constants, through any sparse vector with the same
coefficients as the table. -/
theorem sum_bcF_smul_eq {M : Type*} [AddCommGroup M] [Module K M] (x y : GenF)
    (l : List (ℕ × ℤ)) (hl : eqCfF (brNF (posNF x) (posNF y)) l = true)
    (hl' : ∀ p ∈ l, p.1 < 40) (Φ : GenF → M) :
    ∑ z, (bcF x y z : K) • Φ z
      = (2 : K)⁻¹ • (l.map fun p => ((p.2 : ℤ) : K) • Φ (genAtF p.1)).sum := by
  rw [← sum_cfF_smul posNF genAtF genAtF_posNF Φ l (fun p hp => posNF_genAtF (hl' p hp)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [bcF_cast, bZF, cfF_eq_of_eqCfF hl, smul_smul, div_eq_inv_mul]

/-- When `[x, y]` lies in `so(7)`. -/
theorem sum_bcF_B7_smul {M : Type*} [AddCommGroup M] [Module K M] (x y : GenF)
    (hl : ∀ p ∈ brNF (posNF x) (posNF y), isGNF p.1 = true) (Φ : GenF → M) :
    ∑ g, (bcF x y (.G g) : K) • Φ (.G g) = ∑ z, (bcF x y z : K) • Φ z := by
  rw [sum_bcF_smul]
  have h := sum_cfB7_smul (K := K) _ hl (fun g => Φ (.G g))
  rw [← List.map_congr_left (fun p hp => by rw [(of_isGNF (hl p hp)).2.2]), ← h,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [bcF_cast, smul_smul, div_eq_inv_mul]
  rfl

end Sums

/-! ### The matrices of `so(7)`: commutators, the Gram matrix, linear independence -/

section Matrices

variable {K : Type u} [Field K] [CharZero K]

theorem matB7_mul_apply (x y : GenB7) (i j : W7F) :
    (matB7 K x * matB7 K y) i j
      = ((sum7F fun R => mZF (posNB7 x) (idxWF i) R * mZF (posNB7 y) R (idxWF j) : ℤ) : K) := by
  rw [Matrix.mul_apply]
  simp only [matB7_eq]
  rw [sum_W7F (fun R => (mZF (posNB7 x) (idxWF i) R : K) * (mZF (posNB7 y) R (idxWF j) : K))]
  simp only [sum7F]
  push_cast
  ring

/-- **The brackets of `so(7)` are the commutators of the matrices.** -/
theorem comm_matB7 (x y : GenB7) :
    matB7 K x * matB7 K y - matB7 K y * matB7 K x
      = ∑ g, (bcF (.G x) (.G y) (.G g) : K) • matB7 K g := by
  ext i j
  rw [Matrix.sub_apply, matB7_mul_apply, matB7_mul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hl := brNF_B7 x y
  have h := sum_cfB7_smul (K := K) _ hl (fun g => matB7 K g i j)
  simp only [smul_eq_mul] at h
  have e : ∀ g, (bcF (.G x) (.G y) (.G g) : K) * matB7 K g i j
      = 2⁻¹ * (((cfF (brNF (posNB7 x) (posNB7 y)) (posNB7 g) : ℤ) : K) * matB7 K g i j) := by
    intro g
    rw [bcF_cast]
    unfold bZF
    simp only [posNF]
    ring
  rw [Finset.sum_congr rfl fun g _ => e g, ← Finset.mul_sum, h]
  have e2 : ((brNF (posNB7 x) (posNB7 y)).map fun p =>
        ((p.2 : ℤ) : K) * matB7 K (genB7AtF p.1) i j)
      = (brNF (posNB7 x) (posNB7 y)).map fun p =>
          ((p.2 * mZF p.1 (idxWF i) (idxWF j) : ℤ) : K) * 1 :=
    List.map_congr_left fun p hp => by
      rw [matB7_eq, (of_isGNF (hl p hp)).2.1]
      push_cast
      ring
  rw [e2, sum_map_castF]
  have c := chk_comF (posNB7_mem_gposLF x) (posNB7_mem_gposLF y)
  unfold comChkF at c
  simp only [List.all_eq_true, beq_iff_eq] at c
  rw [← c _ (List.mem_range.mpr (idxWF_lt i)) _ (List.mem_range.mpr (idxWF_lt j))]
  simp only [sum7F]
  push_cast
  ring

theorem trace_matB7 (y g : GenB7) :
    Matrix.trace (matB7 K y * matB7 K g) = (gramZF (posNB7 y) (posNB7 g) : K) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matB7_eq]
  rw [sum_W7F (fun I => ∑ r : W7F, (mZF (posNB7 y) I (idxWF r) : K) *
    (mZF (posNB7 g) (idxWF r) I : K))]
  have e : ∀ I,
      ∑ r : W7F, (mZF (posNB7 y) I (idxWF r) : K) * (mZF (posNB7 g) (idxWF r) I : K)
      = sum7F fun R => (mZF (posNB7 y) I R : K) * (mZF (posNB7 g) R I : K) :=
    fun I => sum_W7F (fun R => (mZF (posNB7 y) I R : K) * (mZF (posNB7 g) R I : K))
  simp only [e, gramZF, sum7F]
  push_cast
  ring

omit [CharZero K] in
theorem trace_matB7_sum (y : GenB7) (a : GenB7 → K) :
    Matrix.trace (matB7 K y * ∑ g, a g • matB7 K g)
      = ∑ g, a g * Matrix.trace (matB7 K y * matB7 K g) := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The inverse of the Gram matrix, as linear forms on the functions on `so(7)`. -/
def ginvFunF (g' : GenB7) (f : GenB7 → K) : K :=
  ((ginvNF (posNB7 g')).map fun t => ((t.2 : ℤ) : K) * f (genB7AtF t.1)).sum / 2

theorem ginvFunF_trace (g g' : GenB7) :
    ginvFunF g' (fun y => Matrix.trace (matB7 K y * matB7 K g)) = if g = g' then 1 else 0 := by
  have k := chk_ginvF
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨k1, k2⟩ := k _ (posNB7_mem_gposLF g')
  have e := k2 _ (posNB7_mem_gposLF g)
  unfold ginvFunF
  have e2 : ((ginvNF (posNB7 g')).map fun t =>
        ((t.2 : ℤ) : K) * Matrix.trace (matB7 K (genB7AtF t.1) * matB7 K g))
      = (ginvNF (posNB7 g')).map fun t => ((t.2 * gramZF t.1 (posNB7 g) : ℤ) : K) * 1 :=
    List.map_congr_left fun t ht => by
      rw [trace_matB7, (of_isGNF (k1 t ht)).2.1]
      push_cast
      ring
  rw [e2, sum_map_castF, e]
  by_cases hg : g = g'
  · subst hg
    norm_num
  · rw [ite_eq_right (fun h' => hg (posNB7_injective h')), ite_eq_right hg]
    simp

theorem ginvFunF_sum (a : GenB7 → K) (g' : GenB7) :
    ginvFunF g' (fun y => Matrix.trace (matB7 K y * ∑ g, a g • matB7 K g)) = a g' := by
  have lin : ∀ l : List (ℕ × ℤ),
      (l.map fun t =>
          ((t.2 : ℤ) : K) * Matrix.trace (matB7 K (genB7AtF t.1) * ∑ g, a g • matB7 K g)).sum
        = ∑ g, a g * (l.map fun t =>
            ((t.2 : ℤ) : K) * Matrix.trace (matB7 K (genB7AtF t.1) * matB7 K g)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, ih, trace_matB7_sum]
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      ring
  unfold ginvFunF
  rw [lin, Finset.sum_div]
  have e : ∀ g, a g * ((ginvNF (posNB7 g')).map fun t =>
        ((t.2 : ℤ) : K) * Matrix.trace (matB7 K (genB7AtF t.1) * matB7 K g)).sum / 2
      = a g * ginvFunF g' (fun y => Matrix.trace (matB7 K y * matB7 K g)) := by
    intro g
    unfold ginvFunF
    ring
  simp only [e, ginvFunF_trace, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- **The trace form of `so(7)` is non-degenerate.** -/
theorem coeff_unique_VVF {a b : GenB7 → K}
    (h : ∀ y, Matrix.trace (matB7 K y * ∑ g, a g • matB7 K g)
      = Matrix.trace (matB7 K y * ∑ g, b g • matB7 K g)) (g : GenB7) : a g = b g := by
  rw [← ginvFunF_sum a g, ← ginvFunF_sum b g]
  exact congrArg (ginvFunF g) (funext h)

/-- **The matrices of `so(7)` are linearly independent.** -/
theorem coeff_unique_B7 {a b : GenB7 → K}
    (h : ∑ g, a g • matB7 K g = ∑ g, b g • matB7 K g) (g : GenB7) : a g = b g :=
  coeff_unique_VVF (fun y => by rw [h]) g

variable (K) in
/-- The coefficients of `μ₇(s, t)`. -/
def mu7cF (s t : SpinF) (g : GenB7) : K := (cfF (mu7NF (idxSF s) (idxSF t)) (posNB7 g) : K) / 4

/-- **`μ₇` of the table satisfies the trace condition of `RelF.VV`.** -/
theorem trace_mu7F (s t : SpinF) (y : GenB7) :
    Matrix.trace (matB7 K y * ∑ g, mu7cF K s t g • matB7 K g)
      = ∑ r, spinF K y r s * omF K r t := by
  rw [trace_matB7_sum]
  have hl := mu7NF_B7 s t
  have h := sum_cfB7_smul (K := K) _ hl (fun g => Matrix.trace (matB7 K y * matB7 K g))
  simp only [smul_eq_mul] at h
  have e : ∀ g, mu7cF K s t g * Matrix.trace (matB7 K y * matB7 K g)
      = 4⁻¹ * (((cfF (mu7NF (idxSF s) (idxSF t)) (posNB7 g) : ℤ) : K) *
          Matrix.trace (matB7 K y * matB7 K g)) := by
    intro g
    unfold mu7cF
    ring
  rw [Finset.sum_congr rfl fun g _ => e g, ← Finset.mul_sum, h]
  have e2 : ((mu7NF (idxSF s) (idxSF t)).map fun p =>
        ((p.2 : ℤ) : K) * Matrix.trace (matB7 K y * matB7 K (genB7AtF p.1)))
      = (mu7NF (idxSF s) (idxSF t)).map fun p => ((p.2 * gramZF (posNB7 y) p.1 : ℤ) : K) * 1 :=
    List.map_congr_left fun p hp => by
      rw [trace_matB7, (of_isGNF (hl p hp)).2.1]
      push_cast
      ring
  rw [e2, sum_map_castF]
  have c := chk_traceF
  simp only [List.all_eq_true, beq_iff_eq] at c
  rw [c _ (posNB7_mem_gposLF y) _ (List.mem_range.mpr (idxSF_lt s)) _
    (List.mem_range.mpr (idxSF_lt t))]
  simp only [spinF_eq, omF_eq]
  rw [sum_SpinF (fun R => (spZF (posNB7 y) R (idxSF s) : K) / 2 * (omZF R (idxSF t) : K))]
  simp only [sum8F]
  push_cast
  ring

end Matrices

/-! ### The right-hand sides of the relations -/

section Relations

variable {K : Type u} [Field K] [CharZero K] {A : Type v} [Ring A] [Algebra K A]
  (φ : FreeAlgebra K GenF →ₐ[K] A)

theorem rhsF_zero (x y : GenF) (h : brNF (posNF x) (posNF y) = []) :
    (0 : A) = ∑ z, (bcF x y z : K) • φ (ιF K z) := by
  rw [sum_bcF_smul, h]
  simp

theorem rhsF_single (x y : GenF) {n : ℕ} {c : ℤ} (h : brNF (posNF x) (posNF y) = [(n, c)]) :
    ∑ z, (bcF x y z : K) • φ (ιF K z) = ((c : K) / 2) • φ (ιF K (genAtF n)) := by
  rw [sum_bcF_smul, h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_smul]
  congr 1
  ring

/-- `RelF.b7`: the coefficients are those of the table, by linear independence. -/
theorem rhsF_b7 (x y : GenB7) (c : GenB7 →₀ K)
    (hc : matB7 K x * matB7 K y - matB7 K y * matB7 K x
      = Finsupp.linearCombination K (matB7 K) c) :
    φ (Finsupp.linearCombination K (fun z => ιF K (.G z)) c)
      = ∑ z, (bcF (.G x) (.G y) z : K) • φ (ιF K z) := by
  have hu := coeff_unique_B7 (a := fun g => c g)
    (b := fun g => (bcF (.G x) (.G y) (.G g) : K)) (by rw [← lc_fintypeF, ← hc, comm_matB7])
  rw [lc_fintypeF, map_sum]
  simp only [map_smul]
  simp only [hu]
  exact sum_bcF_B7_smul (.G x) (.G y) (brNF_B7 x y) (fun z => φ (ιF K z))

theorem rhsF_b7sl2 (x : GenB7) (B : GenF) (hB : B = .E ∨ B = .F ∨ B = .H) :
    (0 : A) = ∑ z, (bcF (.G x) B z : K) • φ (ιF K z) := by
  have h := chk_GslF
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h _ (posNB7_mem_gposLF x)
  rcases hB with rfl | rfl | rfl
  · exact rhsF_zero φ _ _ h1
  · exact rhsF_zero φ _ _ h2
  · exact rhsF_zero φ _ _ h3

theorem rhsF_hE : φ ((2 : K) • ιF K .E) = ∑ z, (bcF .H .E z : K) • φ (ιF K z) := by
  rw [rhsF_single φ .H .E chk_slF.1, map_smul]
  norm_num
  rfl

theorem rhsF_hF : φ ((-2 : K) • ιF K .F) = ∑ z, (bcF .H .F z : K) • φ (ιF K z) := by
  rw [rhsF_single φ .H .F chk_slF.2.1, map_smul]
  norm_num
  rfl

theorem rhsF_eF : φ (ιF K .H) = ∑ z, (bcF .E .F z : K) • φ (ιF K z) := by
  rw [rhsF_single φ .E .F chk_slF.2.2.1]
  norm_num
  rfl

/-- `RelF.b7V`: the action of `so(7)` on the odd part, by the spin matrices. -/
theorem rhsF_b7V (x : GenB7) (s : SpinF) (d : Bool) :
    φ (∑ t, spinF K x t s • ιF K (.V t d)) = ∑ z, (bcF (.G x) (.V s d) z : K) • φ (ιF K z) := by
  have h := chk_GVF
  simp only [List.all_eq_true] at h
  have h1 := h _ (posNB7_mem_gposLF x) _ (List.mem_range.mpr (idxSF_lt s)) d (by cases d <;> simp)
  have hv := chk_vposF
  simp only [List.all_eq_true, decide_eq_true_eq] at hv
  rw [sum_bcF_smul_eq (.G x) (.V s d) _ h1 (fun t ht => by
    simp only [gvLF, List.mem_map, List.mem_range] at ht
    obtain ⟨T, hT, rfl⟩ := ht
    exact hv T (List.mem_range.mpr hT) d (by cases d <;> simp))]
  rw [map_sum]
  simp only [map_smul, spinF_eq]
  have e : ∀ t : SpinF, ((spZF (posNB7 x) (idxSF t) (idxSF s) : K) / 2) • φ (ιF K (.V t d))
      = (fun T => ((spZF (posNB7 x) T (idxSF s) : K) / 2) • φ (ιF K (genAtF (vposNF T d))))
          (idxSF t) := by
    intro t
    simp only [genAtF_vposNF]
  rw [Finset.sum_congr rfl fun t _ => e t,
    sum_SpinF (fun T => ((spZF (posNB7 x) T (idxSF s) : K) / 2) • φ (ιF K (genAtF (vposNF T d))))]
  simp only [gvLF, List.map_map, Function.comp_def]
  rw [sum8F_range]
  simp only [sum8F, smul_add, smul_smul, div_eq_inv_mul]

/-- `RelF.sl2V`: the action of `sl(2)` on the odd part. -/
theorem rhsF_sl2V (B : GenF) (hB : B = .E ∨ B = .F ∨ B = .H) (s : SpinF) (d : Bool) :
    φ (sl2VF K B d s) = ∑ z, (bcF B (.V s d) z : K) • φ (ιF K z) := by
  have h := chk_slVF
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨c1, c2⟩, c3⟩ := h _ (List.mem_range.mpr (idxSF_lt s)) d (by cases d <;> simp)
  rcases hB with rfl | rfl | rfl <;> cases d <;> simp only [Bool.false_eq_true, ite_false,
    ite_true] at c1 c2 c3
  · rw [← rhsF_zero φ .E (.V s false) c1]
    simp [sl2VF]
  · rw [rhsF_single φ .E (.V s true) c1, genAtF_vposNF]
    simp [sl2VF]
  · rw [rhsF_single φ .F (.V s false) c2, genAtF_vposNF]
    simp [sl2VF]
  · rw [← rhsF_zero φ .F (.V s true) c2]
    simp [sl2VF]
  · rw [rhsF_single φ .H (.V s false) c3, genAtF_vposNF]
    simp [sl2VF, sgnF]
  · rw [rhsF_single φ .H (.V s true) c3, genAtF_vposNF]
    simp [sl2VF, sgnF]

/-- `RelF.VV`: the coefficients of `μ₇` are those of the table, since the trace form of `so(7)`
is non-degenerate. -/
theorem rhsF_VV (s t : SpinF) (d d' : Bool) (c : GenB7 →₀ K)
    (hc : ∀ y : GenB7, Matrix.trace (matB7 K y * Finsupp.linearCombination K (matB7 K) c)
      = ∑ r, spinF K y r s * omF K r t) :
    φ ((4 * psiF K d d') • Finsupp.linearCombination K (fun z => ιF K (.G z)) c
        - (3 * omF K s t) • momF K d d')
      = ∑ z, (bcF (.V s d) (.V t d') z : K) • φ (ιF K z) := by
  have hu : ∀ g, c g = mu7cF K s t g :=
    coeff_unique_VVF (fun y => by rw [← lc_fintypeF, hc y, trace_mu7F])
  have hl := mu7NF_B7 s t
  have hS : ∑ g, mu7cF K s t g • φ (ιF K (.G g))
      = (4 : K)⁻¹ • ((mu7NF (idxSF s) (idxSF t)).map fun p =>
          ((p.2 : ℤ) : K) • φ (ιF K (genAtF p.1))).sum := by
    rw [← List.map_congr_left (fun p hp => by rw [(of_isGNF (hl p hp)).2.2]),
      ← sum_cfB7_smul (K := K) _ hl (fun g => φ (ιF K (.G g))), Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mu7cF, smul_smul, div_eq_inv_mul]
  have h := chk_VVF
  simp only [List.all_eq_true] at h
  have hv := h _ (List.mem_range.mpr (idxSF_lt s)) _ (List.mem_range.mpr (idxSF_lt t)) d
    (by cases d <;> simp) d' (by cases d' <;> simp)
  rw [sum_bcF_smul_eq (.V s d) (.V t d') _ hv (fun p hp => by
    simp only [vvLF, List.mem_append, scaleF, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with ⟨p', hp', rfl⟩ | rfl | rfl | rfl
    · exact (of_isGNF (hl p' hp')).1
    all_goals norm_num)]
  rw [lc_fintypeF, map_sub, map_smul, map_smul, map_sum]
  simp only [map_smul, hu]
  rw [hS, psiF_eq, omF_eq]
  simp only [vvLF, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [sum_map_scaleF (K := K) (2 * psiZF d d') _ (fun n => φ (ιF K (genAtF n)))]
  have g0 : genAtF 0 = .E := rfl
  have g39 : genAtF 39 = .F := rfl
  have g21 : genAtF 21 = .H := rfl
  simp only [g0, g39, g21]
  cases d <;> cases d' <;> simp [momF, psiZF] <;> module

end Relations

/-! ### The relations -/

section Image

variable {K : Type u} [Field K] [CharZero K] {A : Type v} [Ring A] [Algebra K A]

/-- **Every defining relation of `UF4` is a bracket relation of the table**: for every algebra
homomorphism `φ` out of the free algebra. -/
theorem relF_image (φ : FreeAlgebra K GenF →ₐ[K] A) {a b : FreeAlgebra K GenF}
    (h : RelF K a b) :
    ∃ x y : GenF, φ a = φ (ιF K x) * φ (ιF K y) - sgF K x y • (φ (ιF K y) * φ (ιF K x)) ∧
      φ b = ∑ z, (bcF x y z : K) • φ (ιF K z) := by
  cases h with
  | b7 x y c hc => exact ⟨.G x, .G y, by simp [sgF, gparF], rhsF_b7 φ x y c hc⟩
  | b7sl2 x B hB =>
    refine ⟨.G x, B, ?_, by rw [map_zero]; exact rhsF_b7sl2 φ x B hB⟩
    rcases hB with rfl | rfl | rfl <;> simp [sgF, gparF]
  | hE => exact ⟨.H, .E, by simp [sgF, gparF], rhsF_hE φ⟩
  | hF => exact ⟨.H, .F, by simp [sgF, gparF], rhsF_hF φ⟩
  | eF => exact ⟨.E, .F, by simp [sgF, gparF], rhsF_eF φ⟩
  | b7V x s d => exact ⟨.G x, .V s d, by simp [sgF, gparF], rhsF_b7V φ x s d⟩
  | sl2V B hB s d =>
    refine ⟨B, .V s d, ?_, rhsF_sl2V φ B hB s d⟩
    rcases hB with rfl | rfl | rfl <;> simp [sgF, gparF]
  | VV s t d d' c hc =>
    exact ⟨.V s d, .V t d', by simp [sgF, gparF], rhsF_VV φ s t d d' c hc⟩

end Image

/-! ### The bracket in `UF4` -/

section Bracket

variable {K : Type u} [Field K] [CharZero K]

omit [CharZero K] in
theorem genF_mul_of_eq {x y : GenF}
    (h : genF K x * genF K y - sgF K x y • (genF K y * genF K x)
      = ∑ z, (bcF x y z : K) • genF K z) :
    genF K x * genF K y = sgF K x y • (genF K y * genF K x) + ∑ z, (bcF x y z : K) • genF K z := by
  rw [← h]
  abel

omit [CharZero K] in
theorem genF_mul_of_rel {a b : FreeAlgebra K GenF} (r : RelF K a b) {x y : GenF}
    (ha : RingQuot.mkAlgHom K (RelF K) a
      = genF K x * genF K y - sgF K x y • (genF K y * genF K x))
    (hb : RingQuot.mkAlgHom K (RelF K) b = ∑ z, (bcF x y z : K) • genF K z) :
    genF K x * genF K y = sgF K x y • (genF K y * genF K x) + ∑ z, (bcF x y z : K) • genF K z :=
  genF_mul_of_eq (by rw [← ha, ← hb]; exact RingQuot.mkAlgHom_rel K r)

/-- The bracket relation for the reversed pair, by super antisymmetry. -/
theorem genF_mul_rev {x y : GenF}
    (h : genF K x * genF K y
      = sgF K x y • (genF K y * genF K x) + ∑ z, (bcF x y z : K) • genF K z) :
    genF K y * genF K x = sgF K y x • (genF K x * genF K y) + ∑ z, (bcF y x z : K) • genF K z := by
  have e : ∑ z, (bcF y x z : K) • genF K z = -(sgF K x y • ∑ z, (bcF x y z : K) • genF K z) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [bcF_antisymm, smul_smul, neg_mul, neg_smul]
  rw [e, sgF_comm, h, smul_add, smul_smul, sgF_mul_self, one_smul]
  abel

theorem genF_mul_GG (x y : GenB7) :
    genF K (.G x) * genF K (.G y)
      = sgF K (.G x) (.G y) • (genF K (.G y) * genF K (.G x))
        + ∑ z, (bcF (.G x) (.G y) z : K) • genF K z := by
  let c : GenB7 →₀ K := Finsupp.equivFunOnFinite.symm fun g => (bcF (.G x) (.G y) (.G g) : K)
  have hc : matB7 K x * matB7 K y - matB7 K y * matB7 K x
      = Finsupp.linearCombination K (matB7 K) c := by
    rw [lc_fintypeF, comm_matB7]
    rfl
  exact genF_mul_of_rel (RelF.b7 x y c hc) (by simp [sgF, gparF]; rfl)
    (rhsF_b7 (RingQuot.mkAlgHom K (RelF K)) x y c hc)

theorem genF_mul_Gsl (x : GenB7) (B : GenF) (hB : B = .E ∨ B = .F ∨ B = .H) :
    genF K (.G x) * genF K B
      = sgF K (.G x) B • (genF K B * genF K (.G x)) + ∑ z, (bcF (.G x) B z : K) • genF K z := by
  refine genF_mul_of_rel (RelF.b7sl2 x B hB) ?_ (by
    rw [map_zero]; exact rhsF_b7sl2 (RingQuot.mkAlgHom K (RelF K)) x B hB)
  rcases hB with rfl | rfl | rfl <;> simp [sgF, gparF] <;> rfl

theorem genF_mul_HE :
    genF K .H * genF K .E = sgF K .H .E • (genF K .E * genF K .H)
      + ∑ z, (bcF .H .E z : K) • genF K z :=
  genF_mul_of_rel RelF.hE (by simp [sgF, gparF]; rfl) (rhsF_hE (RingQuot.mkAlgHom K (RelF K)))

theorem genF_mul_HF :
    genF K .H * genF K .F = sgF K .H .F • (genF K .F * genF K .H)
      + ∑ z, (bcF .H .F z : K) • genF K z :=
  genF_mul_of_rel RelF.hF (by simp [sgF, gparF]; rfl) (rhsF_hF (RingQuot.mkAlgHom K (RelF K)))

theorem genF_mul_EF :
    genF K .E * genF K .F = sgF K .E .F • (genF K .F * genF K .E)
      + ∑ z, (bcF .E .F z : K) • genF K z :=
  genF_mul_of_rel RelF.eF (by simp [sgF, gparF]; rfl) (rhsF_eF (RingQuot.mkAlgHom K (RelF K)))

theorem genF_mul_GV (x : GenB7) (s : SpinF) (d : Bool) :
    genF K (.G x) * genF K (.V s d) = sgF K (.G x) (.V s d) • (genF K (.V s d) * genF K (.G x))
      + ∑ z, (bcF (.G x) (.V s d) z : K) • genF K z :=
  genF_mul_of_rel (RelF.b7V x s d) (by simp [sgF, gparF]; rfl)
    (rhsF_b7V (RingQuot.mkAlgHom K (RelF K)) x s d)

theorem genF_mul_slV (B : GenF) (hB : B = .E ∨ B = .F ∨ B = .H) (s : SpinF) (d : Bool) :
    genF K B * genF K (.V s d) = sgF K B (.V s d) • (genF K (.V s d) * genF K B)
      + ∑ z, (bcF B (.V s d) z : K) • genF K z := by
  refine genF_mul_of_rel (RelF.sl2V B hB s d) ?_
    (rhsF_sl2V (RingQuot.mkAlgHom K (RelF K)) B hB s d)
  rcases hB with rfl | rfl | rfl <;> simp [sgF, gparF] <;> rfl

theorem genF_mul_VV (s t : SpinF) (d d' : Bool) :
    genF K (.V s d) * genF K (.V t d')
      = sgF K (.V s d) (.V t d') • (genF K (.V t d') * genF K (.V s d))
        + ∑ z, (bcF (.V s d) (.V t d') z : K) • genF K z := by
  let c : GenB7 →₀ K := Finsupp.equivFunOnFinite.symm (mu7cF K s t)
  have hc : ∀ y : GenB7, Matrix.trace (matB7 K y * Finsupp.linearCombination K (matB7 K) c)
      = ∑ r, spinF K y r s * omF K r t := fun y => by
    rw [lc_fintypeF]
    exact trace_mu7F s t y
  exact genF_mul_of_rel (RelF.VV s t d d' c hc) (by simp [sgF, gparF]; rfl)
    (rhsF_VV (RingQuot.mkAlgHom K (RelF K)) s t d d' c hc)

theorem genF_mul_self {x : GenF} (hx : gparF x = false) (h : brNF (posNF x) (posNF x) = []) :
    genF K x * genF K x = sgF K x x • (genF K x * genF K x) + ∑ z, (bcF x x z : K) • genF K z := by
  have e : (0 : UF4 K) = ∑ z, (bcF x x z : K) • genF K z :=
    rhsF_zero (RingQuot.mkAlgHom K (RelF K)) x x h
  rw [← e]
  simp [sgF, hx]

/-- **The bracket in `UF4`**: `x y = (-1)^{|x||y|} y x + [x, y]` for basis elements, with the
structure constants of the table. -/
theorem genF_mul (x y : GenF) :
    genF K x * genF K y = sgF K x y • (genF K y * genF K x) + ∑ z, (bcF x y z : K) • genF K z := by
  rcases x with g | _ | _ | _ | ⟨s, d⟩ <;> rcases y with g' | _ | _ | _ | ⟨t, d'⟩
  · exact genF_mul_GG g g'
  · exact genF_mul_Gsl g .E (Or.inl rfl)
  · exact genF_mul_Gsl g .F (Or.inr (Or.inl rfl))
  · exact genF_mul_Gsl g .H (Or.inr (Or.inr rfl))
  · exact genF_mul_GV g t d'
  · exact genF_mul_rev (genF_mul_Gsl g' .E (Or.inl rfl))
  · exact genF_mul_self rfl chk_slF.2.2.2.1
  · exact genF_mul_EF
  · exact genF_mul_rev genF_mul_HE
  · exact genF_mul_slV .E (Or.inl rfl) t d'
  · exact genF_mul_rev (genF_mul_Gsl g' .F (Or.inr (Or.inl rfl)))
  · exact genF_mul_rev genF_mul_EF
  · exact genF_mul_self rfl chk_slF.2.2.2.2.1
  · exact genF_mul_rev genF_mul_HF
  · exact genF_mul_slV .F (Or.inr (Or.inl rfl)) t d'
  · exact genF_mul_rev (genF_mul_Gsl g' .H (Or.inr (Or.inr rfl)))
  · exact genF_mul_HE
  · exact genF_mul_HF
  · exact genF_mul_self rfl chk_slF.2.2.2.2.2
  · exact genF_mul_slV .H (Or.inr (Or.inr rfl)) t d'
  · exact genF_mul_rev (genF_mul_GV g' s d)
  · exact genF_mul_rev (genF_mul_slV .E (Or.inl rfl) s d)
  · exact genF_mul_rev (genF_mul_slV .F (Or.inr (Or.inl rfl)) s d)
  · exact genF_mul_rev (genF_mul_slV .H (Or.inr (Or.inr rfl)) s d)
  · exact genF_mul_VV s t d d'

end Bracket

end OddSingularVector
