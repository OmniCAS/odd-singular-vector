/-
The vectors annihilated by the positive part of `g_0`: construction with the Casimir operators.

`Cas Sd` and `Cas Se` are the Casimir operators of `gl(N)` and `so`. On a vector
`u · ThF i j vac` they act by the scalars `cgl j`, `cso i` modulo vectors of the same kind with a
later column, resp. an earlier row (`chain_gl`, `chain_so`). Hence the products
`Pgl n = ∏_{posV j > n} (X - cgl j)` and `Pso n = ∏_{posV i < n} (X - cso i)`, evaluated at the
Casimir operators, annihilate the spans of the later columns and of the earlier rows
(`kill_gl`, `kill_so`).
-/
import OddSingularVector.OSP.Chain

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The Casimir operators commute with `g_0` -/

theorem Cas_Sd_comm (lam : Idx N M → K) {X : Matrix (IdxO N M) (IdxO N M) K}
    (hq : ∀ i j, X i j ≠ 0 → pvV i j = false) (hs : starM K X = -X) (hd : DegM 0 X) :
    Theta lam X * Cas lam Sd = Cas lam Sd * Theta lam X := by
  refine Cas_comm lam Sd false X hq hs ?_
  intro i j hne
  have := hd i j hne
  rw [mem_Sd, mem_Sd]
  constructor <;> intro h <;> omega

theorem Cas_Se_comm (odd : Bool) (lam : Idx N M → K) {X : Matrix (IdxO N M) (IdxO N M) K}
    (hq : ∀ i j, X i j ≠ 0 → pvV i j = false) (hs : starM K X = -X) (hd : DegM 0 X)
    (hz : odd = false → ∀ i : IdxO N M, X none i = 0 ∧ X i none = 0) :
    Theta lam X * Cas lam (Se odd) = Cas lam (Se odd) * Theta lam X := by
  refine Cas_comm lam (Se odd) false X hq hs ?_
  intro i j hne
  have hdd := hd i j hne
  have hi : i ∈ Sall odd := (mem_Sall_iff odd i).mpr fun ho e => hne (by
    rw [e]
    exact (hz ho j).1)
  have hj : j ∈ Sall odd := (mem_Sall_iff odd j).mpr fun ho e => hne (by
    rw [e]
    exact (hz ho i).2)
  rw [mem_Se, mem_Se]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨hj, by omega⟩
  · rintro ⟨_, h⟩
    exact ⟨hi, by omega⟩

/-- The two sets of indices used below. -/
def IsBlock (odd : Bool) (S : Finset (IdxO N M)) : Prop := S = Sd ∨ S = Se odd

theorem Cas_comm_g0 (odd : Bool) (lam : Idx N M → K) {S : Finset (IdxO N M)} (hS : IsBlock odd S)
    {X : Matrix (IdxO N M) (IdxO N M) K} (hq : ∀ i j, X i j ≠ 0 → pvV i j = false)
    (hs : starM K X = -X) (hd : DegM 0 X)
    (hz : odd = false → ∀ i : IdxO N M, X none i = 0 ∧ X i none = 0) :
    Theta lam X * Cas lam S = Cas lam S * Theta lam X := by
  rcases hS with rfl | rfl
  · exact Cas_Sd_comm lam hq hs hd
  · exact Cas_Se_comm odd lam hq hs hd hz

theorem Cas_comm_LE (odd : Bool) (lam : Idx N M → K) {S : Finset (IdxO N M)} (hS : IsBlock odd S)
    {h : Gen N M} (hh : IsLE odd h) :
    Theta lam (mat K odd h) * Cas lam S = Cas lam S * Theta lam (mat K odd h) :=
  Cas_comm_g0 odd lam hS (fun i j hne => (mat_parity odd h i j hne).trans hh.par)
    (starM_mat odd h) (hh.deg (K := K)) (by rintro rfl i; exact mat_none h i)

theorem Cas_comm_word (odd : Bool) (lam : Idx N M → K) {S : Finset (IdxO N M)}
    (hS : IsBlock odd S) : ∀ L : List (Gen N M), (∀ g ∈ L, IsLE odd g) →
      repO odd lam (gprod K odd L) * Cas lam S = Cas lam S * repO odd lam (gprod K odd L)
  | [], _ => by rw [gprod_nil, map_one, one_mul, mul_one]
  | g :: L, hL => by
    have ih := Cas_comm_word odd lam hS L fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
    have hg := Cas_comm_LE odd lam hS (hL g List.mem_cons_self)
    rw [gprod_cons, map_mul, repO_gen, mul_assoc, ih, ← mul_assoc, hg, mul_assoc]

theorem Cas_comm_Wd (odd : Bool) (lam : Idx N M → K) {S : Finset (IdxO N M)} (hS : IsBlock odd S)
    {k : ℕ} {x : UO K odd N M} (hx : x ∈ Wd K odd {h | IsLE odd h} k) :
    repO odd lam x * Cas lam S = Cas lam S * repO odd lam x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, _, rfl⟩ := hx
    exact Cas_comm_word odd lam hS L hL
  | zero => rw [map_zero, zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  | smul a x _ hx => rw [map_smul, smul_mul_assoc, mul_smul_comm, hx]

theorem Cas_Qu_apply (odd : Bool) (lam : Idx N M → K) {S : Finset (IdxO N M)}
    (hS : IsBlock odd S) (p : MvPolynomial (LE odd N M) K) (u : Fock K (DV N M) 0) :
    Cas lam S (repO odd lam (Qu K odd p) u) = repO odd lam (Qu K odd p) (Cas lam S u) := by
  have h := congrArg (fun T : Op K (DV N M) 0 => T u) (Cas_comm_Wd odd lam hS (Qu_mem_Wd odd p))
  simp only [Module.End.mul_apply] at h
  exact h.symm

/-- The operators `ThF l k` of `δ`-degree `0` commute with the two Casimir operators. -/
theorem Cas_comm_ThF (odd : Bool) (lam : Idx N M → K) {S : Finset (IdxO N M)}
    (hS : IsBlock odd S) {l k : IdxO N M} (hd : dO l = dO k)
    (hz : odd = false → l ≠ none ∧ k ≠ none) :
    ThF lam l k * Cas lam S = Cas lam S * ThF lam l k := by
  refine Cas_comm_g0 odd lam hS ?_ (starM_FM _) ?_ (fun ho a => FM_single_none (hz ho).1 (hz ho).2 a)
  · intro a b hne
    rw [FM_single_parity l k a b hne]
    exact pvV_of_dO_eq hd
  · have := degM_FM_single (K := K) l k
    rwa [hd, sub_self] at this

/-! ### Polynomials in an operator -/

theorem commute_aeval {A : Type*} [Ring A] [Algebra K A] {T Ω : A} (h : T * Ω = Ω * T)
    (Q : Polynomial K) : T * Polynomial.aeval Ω Q = Polynomial.aeval Ω Q * T := by
  have hc : Commute T Ω := h
  have : Commute T (Polynomial.aeval Ω Q) := by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact hp.add_right hq
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact (Algebra.commute_algebraMap_right a T).mul_right (hc.pow_right n)
  exact this

theorem aeval_mem {V : Type*} [AddCommGroup V] [Module K V] (G : Submodule K V)
    {Ω : Module.End K V} (h : ∀ u ∈ G, Ω u ∈ G) (Q : Polynomial K) :
    ∀ u ∈ G, Polynomial.aeval Ω Q u ∈ G := by
  have hpow : ∀ (n : ℕ) (u : V), u ∈ G → (Ω ^ n) u ∈ G := by
    intro n
    induction n with
    | zero =>
      intro u hu
      rw [pow_zero, Module.End.one_apply]
      exact hu
    | succ n ih =>
      intro u hu
      rw [pow_succ, Module.End.mul_apply]
      exact ih _ (h u hu)
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    intro u hu
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (hp u hu) (hq u hu)
  | monomial n a =>
    intro u hu
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ _ (hpow n u hu)

/-! ### The spans are stable under the image of `Qu` and under the Casimir operators -/

theorem OLT_word [CharZero K] (odd : Bool) (lam : Idx N M → K)
    {T : IdxO N M → IdxO N M → Prop} : ∀ L : List (Gen N M), (∀ g ∈ L, IsLE odd g) →
      ∀ u ∈ OLT odd lam T, repO odd lam (gprod K odd L) u ∈ OLT odd lam T
  | [], _ => by
    intro u hu
    rw [gprod_nil, map_one, Module.End.one_apply]
    exact hu
  | g :: L, hL => by
    intro u hu
    rw [gprod_cons, map_mul, repO_gen, Module.End.mul_apply]
    exact OLT_LE odd lam (hL g List.mem_cons_self)
      (OLT_word odd lam L (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')) u hu)

theorem OLT_Wd [CharZero K] (odd : Bool) (lam : Idx N M → K)
    {T : IdxO N M → IdxO N M → Prop} {k : ℕ} {x : UO K odd N M}
    (hx : x ∈ Wd K odd {h | IsLE odd h} k) {u : Fock K (DV N M) 0} (hu : u ∈ OLT odd lam T) :
    repO odd lam x u ∈ OLT odd lam T := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, _, rfl⟩ := hx
    exact OLT_word odd lam L hL u hu
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ hx

theorem OLT_Qu [CharZero K] (odd : Bool) (lam : Idx N M → K)
    {T : IdxO N M → IdxO N M → Prop} (p : MvPolynomial (LE odd N M) K)
    {u : Fock K (DV N M) 0} (hu : u ∈ OLT odd lam T) :
    repO odd lam (Qu K odd p) u ∈ OLT odd lam T :=
  OLT_Wd odd lam (Qu_mem_Wd odd p) hu

/-! ### The scalars -/

/-- The scalar of `Cas Sd` on the column `j`. -/
def cgl (lam : Idx N M → K) (j : IdxO N M) : K :=
  Hval Sd (fun a => hatv lam a - (if a = j then 1 else 0))

/-- The scalar of `Cas Se` on the row `i`. -/
def cso (odd : Bool) (lam : Idx N M → K) (i : IdxO N M) : K :=
  Hval (Se odd)
    (fun a => hatv lam a + (if a = i then 1 else 0) - (if barO a = i then 1 else 0))

theorem Hval_congr_on (S : Finset (IdxO N M)) (v v' : IdxO N M → K)
    (h : ∀ a ∈ S, v a = v' a) : Hval S v = Hval S v' := by
  unfold Hval
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [h i hi]
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [h i hi, h j hj]

theorem Hval_Sd_vv (lam : Idx N M → K) {i j : IdxO N M} (hi : dO i = 0) (hj : dO j = 1) :
    Hval Sd (vv lam i j) = cgl lam j := by
  refine Hval_congr_on Sd _ _ fun a ha => ?_
  have had := mem_Sd.mp ha
  have hb := dO_bar a
  have c1 : ¬ a = i := fun e => by
    rw [e] at had
    omega
  have c2 : ¬ barO a = i := fun e => by
    rw [e] at hb
    omega
  have c3 : ¬ barO a = j := fun e => by
    rw [e] at hb
    omega
  unfold vv
  rw [ite_neg' c1, ite_neg' c2, ite_neg' c3]
  ring

theorem Hval_Se_vv (odd : Bool) (lam : Idx N M → K) {i j : IdxO N M} (hj : dO j = 1) :
    Hval (Se odd) (vv lam i j) = cso odd lam i := by
  refine Hval_congr_on (Se odd) _ _ fun a ha => ?_
  have had := (mem_Se.mp ha).2
  have hb := dO_bar a
  have c1 : ¬ a = j := fun e => by
    rw [e] at had
    omega
  have c2 : ¬ barO a = j := fun e => by
    rw [e] at hb
    omega
  unfold vv
  rw [ite_neg' c1, ite_neg' c2]
  ring

/-! ### The Casimir operators on the spans -/

theorem chain_gl' [CharZero K] (odd : Bool) (lam : Idx N M → K) {i j : IdxO N M}
    (hi : i ∈ Se odd) (hj : j ∈ (Sd : Finset (IdxO N M))) :
    Cas lam Sd (ThF lam i j vac) - cgl lam j • ThF lam i j vac
      ∈ OLT odd lam (fun i' j' => i' = i ∧ (posV j : Idx (DV N M) 0) < posV j') := by
  rw [← Hval_Sd_vv lam (mem_Se.mp hi).2 (mem_Sd.mp hj)]
  exact chain_gl odd lam hi hj

theorem chain_so' [CharZero K] (odd : Bool) (lam : Idx N M → K) {i j : IdxO N M}
    (hj : j ∈ (Sd : Finset (IdxO N M))) :
    Cas lam (Se odd) (ThF lam i j vac) - cso odd lam i • ThF lam i j vac
      ∈ OLT odd lam (fun i' j' => (posV i' : Idx (DV N M) 0) < posV i ∧ j' = j) := by
  rw [← Hval_Se_vv odd lam (i := i) (mem_Sd.mp hj)]
  exact chain_so odd lam hj

/-- `Cas Sd - cgl j` on a generator of a span. -/
theorem Cas_Sd_gen [CharZero K] (odd : Bool) (lam : Idx N M → K) {i j : IdxO N M}
    (hi : i ∈ Se odd) (hj : j ∈ (Sd : Finset (IdxO N M))) (p : MvPolynomial (LE odd N M) K) :
    Cas lam Sd (repO odd lam (Qu K odd p) (ThF lam i j vac))
        - cgl lam j • repO odd lam (Qu K odd p) (ThF lam i j vac)
      ∈ OLT odd lam (fun i' j' => i' = i ∧ (posV j : Idx (DV N M) 0) < posV j') := by
  rw [Cas_Qu_apply odd lam (Or.inl rfl), ← map_smul, ← map_sub]
  exact OLT_Qu odd lam p (chain_gl' odd lam hi hj)

/-- `Cas Se - cso i` on a generator of a span. -/
theorem Cas_Se_gen [CharZero K] (odd : Bool) (lam : Idx N M → K) {i j : IdxO N M}
    (hj : j ∈ (Sd : Finset (IdxO N M))) (p : MvPolynomial (LE odd N M) K) :
    Cas lam (Se odd) (repO odd lam (Qu K odd p) (ThF lam i j vac))
        - cso odd lam i • repO odd lam (Qu K odd p) (ThF lam i j vac)
      ∈ OLT odd lam (fun i' j' => (posV i' : Idx (DV N M) 0) < posV i ∧ j' = j) := by
  rw [Cas_Qu_apply odd lam (Or.inr rfl), ← map_smul, ← map_sub]
  exact OLT_Qu odd lam p (chain_so' odd lam hj)

/-- `Cas Sd` preserves a span whose condition is stable under moving the column forward. -/
theorem OLT_Cas_Sd [CharZero K] (odd : Bool) (lam : Idx N M → K)
    {T : IdxO N M → IdxO N M → Prop}
    (hT : ∀ i j j', T i j → (posV j : Idx (DV N M) 0) < posV j' → T i j')
    {u : Fock K (DV N M) 0} (hu : u ∈ OLT odd lam T) : Cas lam Sd u ∈ OLT odd lam T := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, j, p, hi, hj, hTij, rfl⟩ := hu
    have h1 := OLT_mono odd lam (T' := T) (fun i' j' h => by
      rw [h.1]
      exact hT i j j' hTij h.2) (Cas_Sd_gen odd lam hi hj p)
    have h2 : cgl lam j • repO odd lam (Qu K odd p) (ThF lam i j vac) ∈ OLT odd lam T :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j, p, hi, hj, hTij, rfl⟩)
    have := Submodule.add_mem _ h1 h2
    rwa [sub_add_cancel] at this
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

/-- `Cas Se` preserves a span whose condition is stable under moving the row backward. -/
theorem OLT_Cas_Se [CharZero K] (odd : Bool) (lam : Idx N M → K)
    {T : IdxO N M → IdxO N M → Prop}
    (hT : ∀ i i' j, T i j → (posV i' : Idx (DV N M) 0) < posV i → T i' j)
    {u : Fock K (DV N M) 0} (hu : u ∈ OLT odd lam T) : Cas lam (Se odd) u ∈ OLT odd lam T := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, j, p, hi, hj, hTij, rfl⟩ := hu
    have h1 := OLT_mono odd lam (T' := T) (fun i' j' h => by
      rw [h.2]
      exact hT i i' j hTij h.1) (Cas_Se_gen odd lam (i := i) hj p)
    have h2 : cso odd lam i • repO odd lam (Qu K odd p) (ThF lam i j vac) ∈ OLT odd lam T :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j, p, hi, hj, hTij, rfl⟩)
    have := Submodule.add_mem _ h1 h2
    rwa [sub_add_cancel] at this
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

/-! ### The products of Casimir factors -/

/-- The product of the factors `X - cgl j` over the columns after the position `n`. -/
noncomputable def Pgl (lam : Idx N M → K) (n : ℕ) : Polynomial K :=
  ∏ j ∈ (Sd : Finset (IdxO N M)).filter (fun j => n < ((posV j : Idx (DV N M) 0) : ℕ)),
    (Polynomial.X - Polynomial.C (cgl lam j))

/-- The product of the factors `X - cso i` over the rows before the position `n`. -/
noncomputable def Pso (odd : Bool) (lam : Idx N M → K) (n : ℕ) : Polynomial K :=
  ∏ i ∈ (Se odd).filter (fun i => ((posV i : Idx (DV N M) 0) : ℕ) < n),
    (Polynomial.X - Polynomial.C (cso odd lam i))

theorem aeval_factor {V : Type*} [AddCommGroup V] [Module K V] (Ω : Module.End K V) (c : K)
    (Q R : Polynomial K) (u : V) :
    Polynomial.aeval Ω (R * ((Polynomial.X - Polynomial.C c) * Q)) u
      = Polynomial.aeval Ω R (Polynomial.aeval Ω Q (Ω u - c • u)) := by
  rw [Polynomial.aeval_mul, Module.End.mul_apply, mul_comm (Polynomial.X - Polynomial.C c),
    Polynomial.aeval_mul, Module.End.mul_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    LinearMap.sub_apply, Module.algebraMap_end_apply]

/-- **The product over the later columns annihilates their span.** -/
theorem kill_gl [CharZero K] (odd : Bool) (lam : Idx N M → K) :
    ∀ (d n : ℕ), 2 * (N + M) + 1 - n = d →
      ∀ u ∈ OLT odd lam (fun _ j' => n < ((posV j' : Idx (DV N M) 0) : ℕ)),
        Polynomial.aeval (Cas lam Sd) (Pgl lam n) u = 0 := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro n hn u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, j, p, hi, hj, hT, rfl⟩ := hu
      set m : ℕ := ((posV j : Idx (DV N M) 0) : ℕ) with hm
      have hmlt : m < 2 * (N + M) + 1 := by
        have := (posV j : Idx (DV N M) 0).isLt
        simp only [DV] at this
        omega
      -- the factorisation of the product
      have hsub : insert j ((Sd : Finset (IdxO N M)).filter
            (fun j' => m < ((posV j' : Idx (DV N M) 0) : ℕ)))
          ⊆ (Sd : Finset (IdxO N M)).filter (fun j' => n < ((posV j' : Idx (DV N M) 0) : ℕ)) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_filter.mpr ⟨hj, hT⟩
        · have := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨this.1, lt_trans hT this.2⟩
      have hnot : j ∉ (Sd : Finset (IdxO N M)).filter
          (fun j' => m < ((posV j' : Idx (DV N M) 0) : ℕ)) := by
        intro h
        exact lt_irrefl _ (Finset.mem_filter.mp h).2
      have hfact : Pgl lam n
          = (∏ x ∈ ((Sd : Finset (IdxO N M)).filter
                (fun j' => n < ((posV j' : Idx (DV N M) 0) : ℕ)))
              \ insert j ((Sd : Finset (IdxO N M)).filter
                (fun j' => m < ((posV j' : Idx (DV N M) 0) : ℕ))),
              (Polynomial.X - Polynomial.C (cgl lam x)))
            * ((Polynomial.X - Polynomial.C (cgl lam j)) * Pgl lam m) := by
        unfold Pgl
        have h1 := Finset.prod_insert (f := fun x : IdxO N M =>
          (Polynomial.X - Polynomial.C (cgl lam x) : Polynomial K)) hnot
        have h2 := Finset.prod_sdiff (f := fun x : IdxO N M =>
          (Polynomial.X - Polynomial.C (cgl lam x) : Polynomial K)) hsub
        rw [h1] at h2
        exact h2.symm
      rw [hfact, aeval_factor]
      have hmem : Cas lam Sd (repO odd lam (Qu K odd p) (ThF lam i j vac))
            - cgl lam j • repO odd lam (Qu K odd p) (ThF lam i j vac)
          ∈ OLT odd lam (fun _ j' => m < ((posV j' : Idx (DV N M) 0) : ℕ)) :=
        OLT_mono odd lam (fun i' j' h => Fin.lt_def.mp h.2) (Cas_Sd_gen odd lam hi hj p)
      rw [ih (2 * (N + M) + 1 - m) (by omega) m rfl _ hmem, map_zero]
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]

/-- **The product over the earlier rows annihilates their span.** -/
theorem kill_so [CharZero K] (odd : Bool) (lam : Idx N M → K) :
    ∀ (n : ℕ), ∀ u ∈ OLT odd lam (fun i' _ => ((posV i' : Idx (DV N M) 0) : ℕ) < n),
      Polynomial.aeval (Cas lam (Se odd)) (Pso odd lam n) u = 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, j, p, hi, hj, hT, rfl⟩ := hu
      set m : ℕ := ((posV i : Idx (DV N M) 0) : ℕ) with hm
      have hsub : insert i ((Se odd).filter
            (fun i' => ((posV i' : Idx (DV N M) 0) : ℕ) < m))
          ⊆ (Se odd).filter (fun i' => ((posV i' : Idx (DV N M) 0) : ℕ) < n) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_filter.mpr ⟨hi, hT⟩
        · have := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨this.1, lt_trans this.2 hT⟩
      have hnot : i ∉ (Se odd).filter
          (fun i' => ((posV i' : Idx (DV N M) 0) : ℕ) < m) := by
        intro h
        exact lt_irrefl _ (Finset.mem_filter.mp h).2
      have hfact : Pso odd lam n
          = (∏ x ∈ ((Se odd).filter (fun i' => ((posV i' : Idx (DV N M) 0) : ℕ) < n))
              \ insert i ((Se odd).filter (fun i' => ((posV i' : Idx (DV N M) 0) : ℕ) < m)),
              (Polynomial.X - Polynomial.C (cso odd lam x)))
            * ((Polynomial.X - Polynomial.C (cso odd lam i)) * Pso odd lam m) := by
        unfold Pso
        have h1 := Finset.prod_insert (f := fun x : IdxO N M =>
          (Polynomial.X - Polynomial.C (cso odd lam x) : Polynomial K)) hnot
        have h2 := Finset.prod_sdiff (f := fun x : IdxO N M =>
          (Polynomial.X - Polynomial.C (cso odd lam x) : Polynomial K)) hsub
        rw [h1] at h2
        exact h2.symm
      rw [hfact, aeval_factor]
      have hmem : Cas lam (Se odd) (repO odd lam (Qu K odd p) (ThF lam i j vac))
            - cso odd lam i • repO odd lam (Qu K odd p) (ThF lam i j vac)
          ∈ OLT odd lam (fun i' _ => ((posV i' : Idx (DV N M) 0) : ℕ) < m) :=
        OLT_mono odd lam (fun i' j' h => Fin.lt_def.mp h.1) (Cas_Se_gen odd lam (i := i) hj p)
      rw [ih m hT _ hmem, map_zero]
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]

/-! ### The vector -/

/-- The candidate: the two products of Casimir factors applied to `ThF i₀ j₀ vac`. -/
noncomputable def wCas (odd : Bool) (lam : Idx N M → K) (i₀ j₀ : IdxO N M) :
    Fock K (DV N M) 0 :=
  Polynomial.aeval (Cas lam Sd) (Pgl lam ((posV j₀ : Idx (DV N M) 0) : ℕ))
    (Polynomial.aeval (Cas lam (Se odd)) (Pso odd lam ((posV i₀ : Idx (DV N M) 0) : ℕ))
      (ThF lam i₀ j₀ vac))

/-- The two blocks of positions of `g_0`. -/
def InBlock (odd : Bool) (l k : IdxO N M) : Prop :=
  (l ∈ (Sd : Finset (IdxO N M)) ∧ k ∈ (Sd : Finset (IdxO N M))) ∨ (l ∈ Se odd ∧ k ∈ Se odd)

theorem InBlock.dO_eq {odd : Bool} {l k : IdxO N M} (h : InBlock odd l k) : dO l = dO k := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [mem_Sd.mp h1, mem_Sd.mp h2]
  · rw [(mem_Se.mp h1).2, (mem_Se.mp h2).2]

theorem InBlock.ne_none {odd : Bool} {l k : IdxO N M} (h : InBlock odd l k) :
    odd = false → l ≠ none ∧ k ≠ none := by
  intro ho
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Sd_ne_none h1, Sd_ne_none h2⟩
  · exact ⟨Se_ne_none h1 ho, Se_ne_none h2 ho⟩

/-- An operator `ThF l k` of a block commutes with the two products of Casimir factors. -/
theorem ThF_wCas (odd : Bool) (lam : Idx N M → K) {l k : IdxO N M} (h : InBlock odd l k)
    (i₀ j₀ : IdxO N M) :
    ThF lam l k (wCas odd lam i₀ j₀)
      = Polynomial.aeval (Cas lam Sd) (Pgl lam ((posV j₀ : Idx (DV N M) 0) : ℕ))
          (Polynomial.aeval (Cas lam (Se odd)) (Pso odd lam ((posV i₀ : Idx (DV N M) 0) : ℕ))
            (ThF lam l k (ThF lam i₀ j₀ vac))) := by
  have h1 := commute_aeval (Cas_comm_ThF odd lam (Or.inl rfl) h.dO_eq h.ne_none)
    (Pgl lam ((posV j₀ : Idx (DV N M) 0) : ℕ))
  have h2 := commute_aeval (Cas_comm_ThF odd lam (Or.inr rfl) h.dO_eq h.ne_none)
    (Pso odd lam ((posV i₀ : Idx (DV N M) 0) : ℕ))
  unfold wCas
  have e1 := congrArg (fun T : Op K (DV N M) 0 =>
    T (Polynomial.aeval (Cas lam (Se odd)) (Pso odd lam ((posV i₀ : Idx (DV N M) 0) : ℕ))
      (ThF lam i₀ j₀ vac))) h1
  have e2 := congrArg (fun T : Op K (DV N M) 0 => T (ThF lam i₀ j₀ vac)) h2
  simp only [Module.End.mul_apply] at e1 e2
  rw [e1, e2]

/-- A raising operator of a block maps `ThF i₀ j₀ vac` into the sum of the span of the earlier
rows and the span of the later columns. -/
theorem raise_mem [CharZero K] (odd : Bool) (lam : Idx N M → K) {l k : IdxO N M}
    (h : InBlock odd l k) (hlt : (posV l : Idx (DV N M) 0) < posV k) {i₀ j₀ : IdxO N M}
    (hi : i₀ ∈ Se odd) (hj : j₀ ∈ (Sd : Finset (IdxO N M))) :
    ∃ a b : Fock K (DV N M) 0,
      a ∈ OLT odd lam (fun i' _ => ((posV i' : Idx (DV N M) 0) : ℕ) < (posV i₀ : Idx (DV N M) 0))
      ∧ b ∈ OLT odd lam (fun _ j' => ((posV j₀ : Idx (DV N M) 0) : ℕ) < (posV j' : Idx (DV N M) 0))
      ∧ ThF lam l k (ThF lam i₀ j₀ vac) = a + b := by
  have hi0 := (mem_Se.mp hi).2
  have hj0 := mem_Sd.mp hj
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- the block of `gl(N)`
    have hl := mem_Sd.mp h1
    have hk := mem_Sd.mp h2
    have hbl := dO_bar l
    have hbk := dO_bar k
    have c1 : ¬ k = i₀ := fun e => by
      rw [e] at hk
      omega
    have c2 : ¬ barO l = i₀ := fun e => by
      rw [e] at hbl
      omega
    have c4 : ¬ barO k = j₀ := fun e => by
      rw [e] at hbk
      omega
    have e : ThF lam l k (ThF lam i₀ j₀ vac)
        = -(sg K (pvV l k) (pvV i₀ j₀) • (if l = j₀ then ThF lam i₀ k vac else 0)) := by
      rw [ThF_raise_vac lam hlt i₀ j₀, ite_neg' c1, ite_neg' c2, ite_neg' c4]
      module
    rw [e]
    refine ⟨0, _, Submodule.zero_mem _, ?_, (zero_add _).symm⟩
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
    by_cases c3 : l = j₀
    · rw [ite_pos' c3]
      refine ThF_vac_mem_OLT odd lam hi h2 ?_
      rw [← c3]
      exact Fin.lt_def.mp hlt
    · rw [ite_neg' c3]
      exact Submodule.zero_mem _
  · -- the block of `so`
    have hl := (mem_Se.mp h1).2
    have hk := (mem_Se.mp h2).2
    have hbk := dO_bar k
    have c3 : ¬ l = j₀ := fun e => by
      rw [e] at hl
      omega
    have c4 : ¬ barO k = j₀ := fun e => by
      rw [e] at hbk
      omega
    have e : ThF lam l k (ThF lam i₀ j₀ vac)
        = (if k = i₀ then ThF lam l j₀ vac else 0)
          + (if barO l = i₀ then
              (-thO K (barO k) (barO l)) • ThF lam (barO k) j₀ vac else 0) := by
      rw [ThF_raise_vac lam hlt i₀ j₀, ite_neg' c3, ite_neg' c4]
      module
    rw [e]
    refine ⟨_, 0, ?_, Submodule.zero_mem _, (add_zero _).symm⟩
    refine Submodule.add_mem _ ?_ ?_
    · by_cases c1 : k = i₀
      · rw [ite_pos' c1]
        refine ThF_vac_mem_OLT odd lam h1 hj ?_
        rw [← c1]
        exact Fin.lt_def.mp hlt
      · rw [ite_neg' c1]
        exact Submodule.zero_mem _
    · by_cases c2 : barO l = i₀
      · rw [ite_pos' c2]
        refine Submodule.smul_mem _ _ (ThF_vac_mem_OLT odd lam (barO_mem_Se h2) hj ?_)
        rw [← c2]
        exact Fin.lt_def.mp ((posV_bar_lt k l).mpr hlt)
      · rw [ite_neg' c2]
        exact Submodule.zero_mem _

/-- **The candidate is annihilated by the raising operators of the two blocks.** -/
theorem wCas_raise [CharZero K] (odd : Bool) (lam : Idx N M → K) {l k : IdxO N M}
    (h : InBlock odd l k) (hlt : (posV l : Idx (DV N M) 0) < posV k) {i₀ j₀ : IdxO N M}
    (hi : i₀ ∈ Se odd) (hj : j₀ ∈ (Sd : Finset (IdxO N M))) :
    ThF lam l k (wCas odd lam i₀ j₀) = 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := raise_mem odd lam h hlt hi hj
  rw [ThF_wCas odd lam h, hab, map_add, kill_so odd lam _ a ha, zero_add]
  have hb' : Polynomial.aeval (Cas lam (Se odd))
        (Pso odd lam ((posV i₀ : Idx (DV N M) 0) : ℕ)) b
      ∈ OLT odd lam
        (fun _ j' => ((posV j₀ : Idx (DV N M) 0) : ℕ) < (posV j' : Idx (DV N M) 0)) :=
    aeval_mem _ (fun u hu => OLT_Cas_Se odd lam (fun _ _ _ hT _ => hT) hu) _ b hb
  exact kill_gl odd lam _ _ rfl _ hb'

/-- The diagonal operators act on the candidate by the scalars `vv`. -/
theorem wCas_diag (odd : Bool) (lam : Idx N M → K) (i₀ j₀ a : IdxO N M)
    (ha : a ∈ Sall odd) (hda : dO a = 1 ∨ dO a = 0) :
    ThF lam a a (wCas odd lam i₀ j₀) = vv lam i₀ j₀ a • wCas odd lam i₀ j₀ := by
  have hb : InBlock odd a a := by
    rcases hda with h | h
    · exact Or.inl ⟨mem_Sd.mpr h, mem_Sd.mpr h⟩
    · exact Or.inr ⟨mem_Se.mpr ⟨ha, h⟩, mem_Se.mpr ⟨ha, h⟩⟩
  rw [ThF_wCas odd lam hb, ThF_diag_vac, map_smul, map_smul]
  rfl

/-! ### The candidate modulo the two spans -/

theorem aeval_factor' {V : Type*} [AddCommGroup V] [Module K V] (Ω : Module.End K V) (c : K)
    (Q : Polynomial K) (u : V) :
    Polynomial.aeval Ω ((Polynomial.X - Polynomial.C c) * Q) u
      = Polynomial.aeval Ω Q (Ω u - c • u) := by
  have := aeval_factor Ω c Q 1 u
  rwa [one_mul, map_one, Module.End.one_apply] at this

/-- If `(Ω - c) x` lies in a subspace stable under `Ω`, then `Q(Ω) x ≡ Q(c) x` modulo it. -/
theorem aeval_congr_mod {V : Type*} [AddCommGroup V] [Module K V] (G : Submodule K V)
    {Ω : Module.End K V} (hG : ∀ u ∈ G, Ω u ∈ G) (c : K) {x : V} (hx : Ω x - c • x ∈ G)
    (Q : Polynomial K) : Polynomial.aeval Ω Q x - Q.eval c • x ∈ G := by
  obtain ⟨R, hR⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := c) (p := Q)
  have e : Polynomial.aeval Ω Q x - Q.eval c • x
      = Polynomial.aeval Ω (Q - Polynomial.C (Q.eval c)) x := by
    rw [map_sub, LinearMap.sub_apply, Polynomial.aeval_C, Module.algebraMap_end_apply]
  rw [e, hR, aeval_factor']
  exact aeval_mem G hG R _ hx

/-- The scalar by which the candidate is a multiple of `ThF i₀ j₀ vac` modulo the spans. -/
noncomputable def kap (odd : Bool) (lam : Idx N M → K) (i₀ j₀ : IdxO N M) : K :=
  (Pgl lam ((posV j₀ : Idx (DV N M) 0) : ℕ)).eval (cgl lam j₀)
    * (Pso odd lam ((posV i₀ : Idx (DV N M) 0) : ℕ)).eval (cso odd lam i₀)

/-- **The candidate is `kap · ThF i₀ j₀ vac` modulo the earlier rows and the later columns.** -/
theorem wCas_congr [CharZero K] (odd : Bool) (lam : Idx N M → K) {i₀ j₀ : IdxO N M}
    (hi : i₀ ∈ Se odd) (hj : j₀ ∈ (Sd : Finset (IdxO N M))) :
    wCas odd lam i₀ j₀ - kap odd lam i₀ j₀ • ThF lam i₀ j₀ vac
      ∈ OLT odd lam (fun i' j' =>
          ((posV i' : Idx (DV N M) 0) : ℕ) < (posV i₀ : Idx (DV N M) 0)
            ∨ ((posV j₀ : Idx (DV N M) 0) : ℕ) < (posV j' : Idx (DV N M) 0)) := by
  set G2 := OLT odd lam
    (fun i' _ => ((posV i' : Idx (DV N M) 0) : ℕ) < (posV i₀ : Idx (DV N M) 0)) with hG2
  set G1 := OLT odd lam
    (fun _ j' => ((posV j₀ : Idx (DV N M) 0) : ℕ) < (posV j' : Idx (DV N M) 0)) with hG1
  have st2 : ∀ u ∈ G2, Cas lam (Se odd) u ∈ G2 := fun u hu =>
    OLT_Cas_Se odd lam (fun i i' _ hT hlt => lt_trans (Fin.lt_def.mp hlt) hT) hu
  have st1 : ∀ u ∈ G1, Cas lam Sd u ∈ G1 := fun u hu =>
    OLT_Cas_Sd odd lam (fun _ j j' hT hlt => lt_trans hT (Fin.lt_def.mp hlt)) hu
  have st21 : ∀ u ∈ G2, Cas lam Sd u ∈ G2 := fun u hu =>
    OLT_Cas_Sd odd lam (fun _ _ _ hT _ => hT) hu
  have h2 := aeval_congr_mod G2 st2 (cso odd lam i₀)
    (OLT_mono odd lam (fun i' j' h => Fin.lt_def.mp h.1) (chain_so' odd lam (i := i₀) hj))
    (Pso odd lam ((posV i₀ : Idx (DV N M) 0) : ℕ))
  have h1 := aeval_congr_mod G1 st1 (cgl lam j₀)
    (OLT_mono odd lam (fun i' j' h => Fin.lt_def.mp h.2) (chain_gl' odd lam hi hj))
    (Pgl lam ((posV j₀ : Idx (DV N M) 0) : ℕ))
  have h3 := aeval_mem G2 st21 (Pgl lam ((posV j₀ : Idx (DV N M) 0) : ℕ)) _ h2
  have e : wCas odd lam i₀ j₀ - kap odd lam i₀ j₀ • ThF lam i₀ j₀ vac
      = Polynomial.aeval (Cas lam Sd) (Pgl lam ((posV j₀ : Idx (DV N M) 0) : ℕ))
          (Polynomial.aeval (Cas lam (Se odd)) (Pso odd lam ((posV i₀ : Idx (DV N M) 0) : ℕ))
              (ThF lam i₀ j₀ vac)
            - (Pso odd lam ((posV i₀ : Idx (DV N M) 0) : ℕ)).eval (cso odd lam i₀)
              • ThF lam i₀ j₀ vac)
        + (Pso odd lam ((posV i₀ : Idx (DV N M) 0) : ℕ)).eval (cso odd lam i₀)
          • (Polynomial.aeval (Cas lam Sd) (Pgl lam ((posV j₀ : Idx (DV N M) 0) : ℕ))
              (ThF lam i₀ j₀ vac)
            - (Pgl lam ((posV j₀ : Idx (DV N M) 0) : ℕ)).eval (cgl lam j₀)
              • ThF lam i₀ j₀ vac) := by
    unfold wCas kap
    rw [map_sub, map_smul, smul_sub, smul_smul, mul_comm]
    abel
  rw [e]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
  · exact OLT_mono odd lam (fun i' j' h => Or.inl h) h3
  · exact OLT_mono odd lam (fun i' j' h => Or.inr h) h1

/-! ### The vector `ThF i₀ j₀ vac` is not in the span of the other positions -/

theorem OLof_add (odd : Bool) (lam : Idx N M → K)
    (p q : LO odd N M → MvPolynomial (LE odd N M) K) :
    OLof odd lam (fun c => p c + q c) = OLof odd lam p + OLof odd lam q := by
  unfold OLof
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_add, map_add, LinearMap.add_apply]

theorem OLof_smul (odd : Bool) (lam : Idx N M → K) (a : K)
    (p : LO odd N M → MvPolynomial (LE odd N M) K) :
    OLof odd lam (fun c => a • p c) = a • OLof odd lam p := by
  unfold OLof
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply]

theorem OLof_zero (odd : Bool) (lam : Idx N M → K) :
    OLof odd lam (fun _ => (0 : MvPolynomial (LE odd N M) K)) = 0 := by
  unfold OLof
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [map_zero, map_zero, LinearMap.zero_apply]

/-- An odd lowering position of the block `Se × Sd`, as a combination of the odd lowering
generators. -/
theorem ThF_odd_expand [CharZero K] (odd : Bool) (lam : Idx N M → K) {i j : IdxO N M}
    (hi : i ∈ Se odd) (hj : j ∈ (Sd : Finset (IdxO N M))) :
    ThF lam i j = ∑ c : LO odd N M,
      FM K (Matrix.single i j (1 : K)) (leadI c.1).1 (leadI c.1).2
        • Theta lam (mat K odd c.1) := by
  have hdeg : dO i - dO j = -1 := by
    rw [(mem_Se.mp hi).2, mem_Sd.mp hj]
    norm_num
  have hD : DegM (-1) (FM K (Matrix.single i j (1 : K))) := by
    have := degM_FM_single (K := K) i j
    rwa [hdeg] at this
  have e := expand_LO odd (FM K (Matrix.single i j (1 : K))) (starM_FM _)
    (lowM_of_degM_neg_one hD) hD
    (fun ho k => FM_single_none (Se_ne_none hi ho) (Sd_ne_none hj) k)
  unfold ThF
  conv_lhs => rw [e]
  rw [map_sum]
  exact Finset.sum_congr rfl fun c _ => map_smul _ _ _

theorem gen_vac_eq_OLof [CharZero K] (odd : Bool) (lam : Idx N M → K) {i j : IdxO N M}
    (hi : i ∈ Se odd) (hj : j ∈ (Sd : Finset (IdxO N M))) (p : MvPolynomial (LE odd N M) K) :
    repO odd lam (Qu K odd p) (ThF lam i j vac)
      = OLof odd lam (fun c =>
          FM K (Matrix.single i j (1 : K)) (leadI c.1).1 (leadI c.1).2 • p) := by
  unfold OLof
  rw [ThF_odd_expand odd lam hi hj, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearMap.smul_apply, map_smul, map_smul, map_smul, LinearMap.smul_apply]

/-- An element of a span, with the odd letters at the end. -/
theorem OLT_form [CharZero K] (odd : Bool) (lam : Idx N M → K)
    (T : IdxO N M → IdxO N M → Prop) {u : Fock K (DV N M) 0} (hu : u ∈ OLT odd lam T) :
    ∃ R : LO odd N M → MvPolynomial (LE odd N M) K, u = OLof odd lam R ∧
      ∀ c : LO odd N M, (∀ i j, i ∈ Se odd → j ∈ (Sd : Finset (IdxO N M)) → T i j →
        FM K (Matrix.single i j (1 : K)) (leadI c.1).1 (leadI c.1).2 = 0) → R c = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, j, p, hi, hj, hT, rfl⟩ := hu
    refine ⟨_, gen_vac_eq_OLof odd lam hi hj p, fun c hc => ?_⟩
    show FM K (Matrix.single i j (1 : K)) (leadI c.1).1 (leadI c.1).2 • p = 0
    rw [hc i j hi hj hT, zero_smul]
  | zero => exact ⟨fun _ => 0, (OLof_zero odd lam).symm, fun _ _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨R, rfl, hR⟩ := hx
    obtain ⟨R', rfl, hR'⟩ := hy
    refine ⟨fun c => R c + R' c, (OLof_add odd lam R R').symm, fun c hc => ?_⟩
    show R c + R' c = 0
    rw [hR c hc, hR' c hc, add_zero]
  | smul a x _ hx =>
    obtain ⟨R, rfl, hR⟩ := hx
    refine ⟨fun c => a • R c, (OLof_smul odd lam a R).symm, fun c hc => ?_⟩
    show a • R c = 0
    rw [hR c hc, smul_zero]

theorem exists_lead_ne_zero [CharZero K] (odd : Bool) {i j : IdxO N M} (hi : i ∈ Se odd)
    (hj : j ∈ (Sd : Finset (IdxO N M))) :
    ∃ c : LO odd N M, FM K (Matrix.single i j (1 : K)) (leadI c.1).1 (leadI c.1).2 ≠ 0 := by
  have hdeg : dO i - dO j = -1 := by
    rw [(mem_Se.mp hi).2, mem_Sd.mp hj]
    norm_num
  have hD : DegM (-1) (FM K (Matrix.single i j (1 : K))) := by
    have := degM_FM_single (K := K) i j
    rwa [hdeg] at this
  have e := expand_LO odd (FM K (Matrix.single i j (1 : K))) (starM_FM _)
    (lowM_of_degM_neg_one hD) hD
    (fun ho k => FM_single_none (Se_ne_none hi ho) (Sd_ne_none hj) k)
  have hpar : pO i ≠ pO j := pO_ne_of_dO (Or.inl hdeg)
  have hn1 : barO j ≠ i := fun e => hpar (by rw [← e, pO_barO])
  have hne : FM K (Matrix.single i j (1 : K)) ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 i) j
    rw [FM_single_apply, ite_pos' ⟨rfl, rfl⟩, ite_neg' (fun e => hn1 e.1), mul_zero, add_zero,
      Matrix.zero_apply] at this
    exact one_ne_zero this
  by_contra hall
  apply hne
  rw [e]
  refine Finset.sum_eq_zero fun c _ => ?_
  have : FM K (Matrix.single i j (1 : K)) (leadI c.1).1 (leadI c.1).2 = 0 := by
    by_contra h
    exact hall ⟨c, h⟩
  rw [this, zero_smul]

/-- **`ThF i₀ j₀ vac` is not in the span of the other positions.** -/
theorem OLT_not_mem [CharZero K] (odd : Bool) (lam : Idx N M → K)
    {T : IdxO N M → IdxO N M → Prop} {i₀ j₀ : IdxO N M} (hi : i₀ ∈ Se odd)
    (hj : j₀ ∈ (Sd : Finset (IdxO N M))) (hT : ¬ T i₀ j₀) {a : K}
    (h : a • ThF lam i₀ j₀ vac ∈ OLT odd lam T) : a = 0 := by
  obtain ⟨R, hR, hsupp⟩ := OLT_form odd lam T h
  have hx := gen_vac_eq_OLof odd lam hi hj (1 : MvPolynomial (LE odd N M) K)
  rw [Qu_one, map_one, Module.End.one_apply] at hx
  set F : LO odd N M → MvPolynomial (LE odd N M) K := fun c =>
    a • (FM K (Matrix.single i₀ j₀ (1 : K)) (leadI c.1).1 (leadI c.1).2
      • (1 : MvPolynomial (LE odd N M) K)) + (-1 : K) • R c with hF
  have h0 : OLof odd lam F = 0 := by
    rw [hF, OLof_add, OLof_smul, OLof_smul, ← hx, ← hR]
    module
  have hz := OLof_injective odd lam (dgF odd F) F (le_dgF odd F) h0
  obtain ⟨c₀, hc₀⟩ := exists_lead_ne_zero (K := K) odd hi hj
  have hi0 := (mem_Se.mp hi).2
  have hj0 := mem_Sd.mp hj
  have hRc : R c₀ = 0 := by
    refine hsupp c₀ fun i j hi' hj' hTij => ?_
    by_contra hne
    have hi1 := (mem_Se.mp hi').2
    have hj1 := mem_Sd.mp hj'
    rw [FM_single_apply] at hc₀ hne
    -- the leading position of `c₀` is `(i₀, j₀)` or its mirror, and `(i, j)` or its mirror
    have A : (i₀ = (leadI c₀.1).1 ∧ j₀ = (leadI c₀.1).2)
        ∨ (barO j₀ = (leadI c₀.1).1 ∧ barO i₀ = (leadI c₀.1).2) := by
      by_contra hcon
      rw [not_or] at hcon
      rw [ite_neg' hcon.1, ite_neg' hcon.2, mul_zero, add_zero] at hc₀
      exact hc₀ rfl
    have B : (i = (leadI c₀.1).1 ∧ j = (leadI c₀.1).2)
        ∨ (barO j = (leadI c₀.1).1 ∧ barO i = (leadI c₀.1).2) := by
      by_contra hcon
      rw [not_or] at hcon
      rw [ite_neg' hcon.1, ite_neg' hcon.2, mul_zero, add_zero] at hne
      exact hne rfl
    have hbi := dO_bar i
    have hbj := dO_bar j
    have hbi0 := dO_bar i₀
    have hbj0 := dO_bar j₀
    rcases A with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases B with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · apply hT
      rw [a1, a2, ← b1, ← b2]
      exact hTij
    · have : dO i₀ = dO (barO j) := by rw [a1, ← b1]
      omega
    · have : dO i = dO (barO j₀) := by rw [b1, ← a1]
      omega
    · apply hT
      have e1 : j₀ = j := barO_injective (a1.trans b1.symm)
      have e2 : i₀ = i := barO_injective (a2.trans b2.symm)
      rw [e1, e2]
      exact hTij
  have h1 := hz c₀
  rw [hF] at h1
  have h1' : a • (FM K (Matrix.single i₀ j₀ (1 : K)) (leadI c₀.1).1 (leadI c₀.1).2
      • (1 : MvPolynomial (LE odd N M) K)) + (-1 : K) • R c₀ = 0 := h1
  rw [hRc, smul_zero, add_zero, smul_smul] at h1'
  rcases smul_eq_zero.mp h1' with h2 | h2
  · exact (mul_eq_zero.mp h2).resolve_right hc₀
  · exact absurd h2 one_ne_zero

end OddSingularVector
