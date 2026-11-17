/-
Weights of the ordered monomials, and the monomials of the weight `λ - β`.

* `hasWeight_mon`: the ordered monomial along a list `l` applied to a vector of weight `λ` has
  weight `λ + wtZ l`, where `wtZ l` is the sum of the `ε_a - ε_b` over the pairs `(a, b)` of `l`.
* `mem_span_of_weight` (characteristic zero): a vector of weight `λ + g` in the span of the ordered
  monomials is a combination of the ordered monomials of weight `g`. This uses the independence of
  the simultaneous eigenspaces of the commuting operators `E_{i,i}`.
* `chn_of_wtZ`: an ordered list of weight `ε_x - ε_p` is a chain
  `(x, r₁), (r₁, r₂), …, (r_k, p)` with `x > r₁ > ⋯ > r_k > p`.

Together (`chnV_of_hasWeight`): a vector of weight `λ + ε_x - ε_p` in `U w` is a combination of
the chains from `x` to `p` applied to `w`.
-/
import OddSingularVector.Span
import OddSingularVector.Singular
import Mathlib.LinearAlgebra.Eigenspace.Pi

namespace OddSingularVector

universe u v

variable {K : Type u} [Field K] {m n : ℕ}

/-- The weight of a list of pairs: the sum of the `ε_a - ε_b`, as an integer vector. -/
def wtZ : List (Idx m n × Idx m n) → Idx m n → ℤ
  | [], _ => 0
  | ab :: l, i => ((if i = ab.1 then 1 else 0) - (if i = ab.2 then 1 else 0)) + wtZ l i

theorem wtZ_nil (i : Idx m n) : wtZ ([] : List (Idx m n × Idx m n)) i = 0 := rfl

theorem wtZ_cons (ab : Idx m n × Idx m n) (l : List (Idx m n × Idx m n)) (i : Idx m n) :
    wtZ (ab :: l) i = ((if i = ab.1 then 1 else 0) - (if i = ab.2 then 1 else 0)) + wtZ l i := rfl

section Module

variable {M : Type v} [AddCommGroup M] [Module (U K m n) M] [Module K M]
  [IsScalarTower K (U K m n) M] {lam : Idx m n → K}

/-- An ordered monomial applied to a vector of weight `λ` is a weight vector. -/
theorem hasWeight_mon {w : M} (hwt : HasWeight K lam w) :
    ∀ l : List (Idx m n × Idx m n), (∀ x ∈ l, x.2 < x.1) →
      HasWeight K (fun i => lam i + (wtZ l i : K)) (mon K l • w) := by
  intro l
  induction l with
  | nil =>
    intro _
    rw [mon_nil, one_smul]
    exact hwt.congr (fun i => by rw [wtZ_nil, Int.cast_zero, add_zero])
  | cons ab l ih =>
    intro hl
    have h1 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hne : ab.1 ≠ ab.2 := ne_of_gt (hl ab List.mem_cons_self)
    rw [mon_cons, mul_smul]
    refine (h1.E_smul ab.1 ab.2 hne).congr (fun i => ?_)
    rw [wtZ_cons]
    push_cast
    ring

/-! ### Separating the weights -/

variable (M) in
/-- The action of an element of `U` as a `K`-linear endomorphism. -/
def actEnd (x : U K m n) : Module.End K M where
  toFun z := x • z
  map_add' := smul_add x
  map_smul' c z := smul_comm' c x z

theorem actEnd_apply (x : U K m n) (z : M) : actEnd M x z = x • z := rfl

theorem actEnd_diag_commute (i j : Idx m n) :
    Commute (actEnd M (E K i i)) (actEnd M (E K j j)) := by
  refine LinearMap.ext fun z => ?_
  show E K i i • E K j j • z = E K j j • E K i i • z
  by_cases h : i = j
  · rw [h]
  · have hs : sgn K i i j j = 1 := by
      unfold sgn
      simp
    rw [E_smul_E_smul, hs, ite_neg' h, ite_neg' (fun e => h e.symm)]
    simp

theorem HasWeight.mem_iInf {mu : Idx m n → K} {z : M} (h : HasWeight K mu z) :
    z ∈ ⨅ i, (actEnd M (E K i i)).maxGenEigenspace (mu i) := by
  rw [hasWeight_iff] at h
  rw [Submodule.mem_iInf]
  intro i
  exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr (h i))

/-- A vector of weight `λ + g` in the span of the ordered monomials is a combination of the ordered
monomials of weight `g`. -/
theorem mem_span_of_weight [CharZero K] {w : M} (hwt : HasWeight K lam w) (g : Idx m n → ℤ)
    {u : M} (hu : u ∈ Lsp K m n w (m + n)) (hug : HasWeight K (fun i => lam i + (g i : K)) u) :
    u ∈ Submodule.span K
      {z | ∃ l : List (Idx m n × Idx m n), OrdL (m + n) l ∧ wtZ l = g ∧ z = mon K l • w} := by
  classical
  set A : Set M :=
    {z | ∃ l : List (Idx m n × Idx m n), OrdL (m + n) l ∧ wtZ l = g ∧ z = mon K l • w} with hA
  set B : Set M :=
    {z | ∃ l : List (Idx m n × Idx m n), OrdL (m + n) l ∧ wtZ l ≠ g ∧ z = mon K l • w} with hB
  have hAB : Lsp K m n w (m + n) ≤ Submodule.span K A ⊔ Submodule.span K B := by
    rw [← Submodule.span_union]
    refine Submodule.span_mono ?_
    rintro z ⟨l, hl, rfl⟩
    by_cases h : wtZ l = g
    · exact Or.inl ⟨l, hl, h, rfl⟩
    · exact Or.inr ⟨l, hl, h, rfl⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hAB hu)
  let f : Idx m n → Module.End K M := fun i => actEnd M (E K i i)
  let W : (Idx m n → K) → Submodule K M := fun χ => ⨅ i, (f i).maxGenEigenspace (χ i)
  have hind : iSupIndep W :=
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (actEnd_diag_commute j i) φ)
  let μ : Idx m n → K := fun i => lam i + (g i : K)
  have haW : a ∈ W μ := by
    refine (Submodule.span_le.mpr ?_ : Submodule.span K A ≤ W μ) ha
    rintro z ⟨l, hl, hlg, rfl⟩
    have h := hasWeight_mon hwt l (fun x hx => (hl.1 x hx).1)
    rw [hlg] at h
    exact h.mem_iInf
  have hbW : b ∈ ⨆ (χ) (_ : χ ≠ μ), W χ := by
    refine (Submodule.span_le.mpr ?_ : Submodule.span K B ≤ ⨆ (χ) (_ : χ ≠ μ), W χ) hb
    rintro z ⟨l, hl, hlg, rfl⟩
    have hχ : (fun i => lam i + (wtZ l i : K)) ≠ μ := by
      intro e
      apply hlg
      funext i
      have h := add_left_cancel (congrFun e i)
      exact_mod_cast h
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hχ
      (hasWeight_mon hwt l (fun x hx => (hl.1 x hx).1)).mem_iInf)
  have hbμ : b ∈ W μ := by
    have e : b = u - a := by rw [← hab]; abel
    rw [e]
    exact Submodule.sub_mem _ hug.mem_iInf haW
  have hb0 : b = 0 := Submodule.disjoint_def.mp (hind μ) b hbμ hbW
  rw [← hab, hb0, add_zero]
  exact ha

/-! ### Chains -/

end Module

/-- `ChnV K w p x z`: `z` is a combination of the chains from `x` down to `p` applied to `w`, i.e.
of the vectors `E_{x,r₁} E_{r₁,r₂} ⋯ E_{r_k,p} w` with `x > r₁ > ⋯ > r_k > p`. For `x = p` these
are the multiples of `w`. -/
inductive ChnV (K : Type u) [Field K] {m n : ℕ} {M : Type v} [AddCommGroup M]
    [Module (U K m n) M] [Module K M] (w : M) (p : Idx m n) : Idx m n → M → Prop
  | base : ChnV K w p p w
  | zero (x : Idx m n) : ChnV K w p x 0
  | add {x : Idx m n} {z z' : M} : ChnV K w p x z → ChnV K w p x z' → ChnV K w p x (z + z')
  | smul {x : Idx m n} (c : K) {z : M} : ChnV K w p x z → ChnV K w p x (c • z)
  | cons {x r : Idx m n} {z : M} (hr : p ≤ r) (hx : r < x) :
      ChnV K w p r z → ChnV K w p x (E K x r • z)

theorem wtZ_nonneg (a : Idx m n) : ∀ l : List (Idx m n × Idx m n),
    (∀ y ∈ l, y.2 < y.1 ∧ y.1 ≤ a) → 0 ≤ wtZ l a := by
  intro l
  induction l with
  | nil =>
    intro _
    rw [wtZ_nil]
  | cons ab l ih =>
    intro h
    have h1 := h ab List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have h3 : ¬ a = ab.2 := fun e => by
      have h4 := lt_of_lt_of_le h1.1 h1.2
      rw [e] at h4
      exact lt_irrefl _ h4
    rw [wtZ_cons, ite_neg' h3]
    split_ifs <;> omega

/-- In an ordered list the weight at the first row is at least one. -/
theorem wtZ_head {κ : ℕ} {ab : Idx m n × Idx m n} {l : List (Idx m n × Idx m n)}
    (h : OrdL κ (ab :: l)) : wtZ (ab :: l) ab.1 = 1 + wtZ l ab.1 ∧ 0 ≤ wtZ l ab.1 := by
  have h0 := wtZ_nonneg ab.1 l (fun y hy =>
    ⟨(h.1 y (List.mem_cons_of_mem _ hy)).1, (List.pairwise_cons.mp h.2).1 y hy⟩)
  refine ⟨?_, h0⟩
  rw [wtZ_cons, ite_pos' rfl, ite_neg' (ne_of_gt h.head.1)]
  ring

section Module

variable {M : Type v} [AddCommGroup M] [Module (U K m n) M] [Module K M]
  [IsScalarTower K (U K m n) M] {lam : Idx m n → K}

omit [IsScalarTower K (U K m n) M] in
/-- An ordered list of weight `ε_x - ε_p` is a chain from `x` down to `p`. -/
theorem chnV_of_wtZ (w : M) (p : Idx m n) {κ : ℕ} :
    ∀ (l : List (Idx m n × Idx m n)) (x : Idx m n), OrdL κ l →
      (∀ i, wtZ l i = (if i = x then 1 else 0) - (if i = p then 1 else 0)) →
      p ≤ x ∧ ChnV K w p x (mon K l • w) := by
  intro l
  induction l with
  | nil =>
    intro x _ hwt
    have h := hwt x
    rw [wtZ_nil, ite_pos' rfl] at h
    have hxp : x = p := by
      by_contra hne
      rw [ite_neg' hne] at h
      omega
    rw [hxp, mon_nil, one_smul]
    exact ⟨le_rfl, ChnV.base⟩
  | cons ab l ih =>
    intro x hl hwt
    obtain ⟨h1, h0⟩ := wtZ_head hl
    have h := hwt ab.1
    rw [h1] at h
    have hax : ab.1 = x := by
      by_contra hne
      rw [ite_neg' hne] at h
      split_ifs at h <;> omega
    have hwt' : ∀ i, wtZ l i = (if i = ab.2 then 1 else 0) - (if i = p then 1 else 0) := by
      intro i
      have hi := hwt i
      rw [wtZ_cons, hax] at hi
      linarith
    obtain ⟨hp, hc⟩ := ih ab.2 hl.tail hwt'
    have hbx : ab.2 < x := hax ▸ hl.head.1
    rw [mon_cons, mul_smul, hax]
    exact ⟨le_trans hp (le_of_lt hbx), ChnV.cons hp hbx hc⟩

/-- **The weight space of `λ + ε_x - ε_p`.** A vector of this weight in the span of the ordered
monomials is a combination of chains from `x` down to `p`. -/
theorem chnV_of_hasWeight [CharZero K] {w : M} (hwt : HasWeight K lam w) {p x : Idx m n} {u : M}
    (hu : u ∈ Lsp K m n w (m + n)) (hus : HasWeight K (shift lam p x) u) : ChnV K w p x u := by
  let g : Idx m n → ℤ := fun i => (if i = x then 1 else 0) - (if i = p then 1 else 0)
  have h1 : HasWeight K (fun i => lam i + (g i : K)) u :=
    hus.congr (fun i => by simp only [shift, g]; push_cast; ring)
  have h2 := mem_span_of_weight hwt g hu h1
  refine Submodule.span_induction (p := fun z _ => ChnV K w p x z) ?_ (ChnV.zero x)
    (fun _ _ _ _ h h' => ChnV.add h h') (fun c _ _ h => ChnV.smul c h) h2
  rintro z ⟨l, hl, hlg, rfl⟩
  exact (chnV_of_wtZ w p l x hl (fun i => congrFun hlg i)).2

omit [IsScalarTower K (U K m n) M] in
/-- A chain from `p` to `p` is a multiple of `w`. -/
theorem ChnV.bottom {w : M} {p x : Idx m n} {z : M} (h : ChnV K w p x z) :
    x = p → ∃ c : K, z = c • w := by
  induction h with
  | base => intro _; exact ⟨1, (one_smul _ _).symm⟩
  | zero x => intro _; exact ⟨0, (zero_smul _ _).symm⟩
  | add _ _ ih1 ih2 =>
    intro hx
    obtain ⟨c1, e1⟩ := ih1 hx
    obtain ⟨c2, e2⟩ := ih2 hx
    exact ⟨c1 + c2, by rw [e1, e2, add_smul]⟩
  | smul a _ ih =>
    intro hx
    obtain ⟨c, e⟩ := ih hx
    exact ⟨a * c, by rw [e, smul_smul]⟩
  | cons hr hx _ _ =>
    intro e
    rw [e] at hx
    exact absurd (lt_of_lt_of_le hx hr) (lt_irrefl _)

/-- The decomposition of a chain along its first step. -/
theorem ChnV.decomp {w : M} {p x : Idx m n} {z : M} (h : ChnV K w p x z) : p < x →
    ∃ zr : Idx m n → M, (∀ r, p ≤ r → r < x → ChnV K w p r (zr r)) ∧
      z = ∑ r ∈ Finset.Ico p x, E K x r • zr r := by
  induction h with
  | base => intro h; exact absurd h (lt_irrefl _)
  | zero x => intro _; exact ⟨fun _ => 0, fun r _ _ => ChnV.zero r, by simp⟩
  | add _ _ ih1 ih2 =>
    intro hx
    obtain ⟨z1, h1, e1⟩ := ih1 hx
    obtain ⟨z2, h2, e2⟩ := ih2 hx
    refine ⟨fun r => z1 r + z2 r, fun r hr hrx => ChnV.add (h1 r hr hrx) (h2 r hr hrx), ?_⟩
    rw [e1, e2, ← Finset.sum_add_distrib]
    simp only [smul_add]
  | smul c _ ih =>
    intro hx
    obtain ⟨z1, h1, e1⟩ := ih hx
    refine ⟨fun r => c • z1 r, fun r hr hrx => ChnV.smul c (h1 r hr hrx), ?_⟩
    rw [e1, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [smul_comm']
  | @cons x r z hr hx hz _ =>
    intro _
    classical
    refine ⟨fun r' => if r' = r then z else 0, fun r' _ _ => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      · rw [e]
        exact hz
      · exact ChnV.zero r'
    · beta_reduce
      rw [Finset.sum_eq_single r]
      · rw [ite_pos' rfl]
      · intro b _ hb
        rw [ite_neg' hb, smul_zero]
      · intro hr'
        exact absurd (Finset.mem_Ico.mpr ⟨hr, hx⟩) hr'

end Module

end OddSingularVector
