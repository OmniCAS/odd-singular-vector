/-
Words in the lowering generators of `F(4)` for the Borel subalgebra of row (ii), and the highest weight
vector of `M(λ)`: preparation for the Poincaré–Birkhoff–Witt statements of `F4ii/PBWSpan.lean` and
`F4ii/PBWIndep.lean`. This follows `F4/PBWWord.lean`, whose results that do not depend on the positive
system (`wordF`, `genF_cart_mul`, `hasWeightF_genF`, `hasWeightF_pow`, `wtLF`, `hasWeightF_wordF`,
`mem_span_weightF`, …) are reused.

The grading is by twice the coefficient of `ε_1`, the coordinate `λ(T 0 0)` (`wZF 0` is twice it).

* `yFii`: the five lowering generators of degree `0` (the negative root vectors of `so(5)` and `F`), by
  height: `ε₃ - ε₂`, `-ε₃`, `-δ`, `-ε₂`, `-ε₂ - ε₃`; `QuFii K n = y_0^{n_0} ⋯ y_4^{n_4}`; their weights
  `wtYFii k`, `wtNFii n = ∑ n_k wtYFii k`, in the coordinates `(λ(T 0 0), λ(T 1 1), λ(T 2 2), λ(H))`.
* `vLowFii b d = V ![false, b.1, b.2] d`: the eight odd lowering generators (degree `-1`), of weight
  `-β` for the odd positive root `β = rootFii ![true, !b.1, !b.2] (!d)` (`wt2VFii_eq_rootFii`);
  `wt2VFii b d` is twice that weight.
* `isLowFii_cases`: a lowering generator is a `yFii k`, a `vLowFii b d`, or has degree `-2`
  (`T 1 0`, `T 2 0`, `Rm 0`, `Q 0 1`, `Q 0 2`).
* `pbwFii_smul_hwv_mk`, `pbwFii_isPrimitive_hwv`, `pbwFii_hasWeight_hwv`: the highest weight vector.
* `SpanWFii`, `mem_SpanWFii`: `M(λ)` is spanned by the words in the lowering generators of row (ii)
  applied to `v_λ`.
-/
import OddSingularVector.F4ii.Struct
import OddSingularVector.F4.PBWWord

namespace OddSingularVector

open Finset

universe u v

/-! ### The lowering letters -/

/-- The degree-0 lowering letters of row (ii), by height. -/
def yFii : Fin 5 → GenF := ![.G (.T 2 1), .G (.Rm 2), .F, .G (.Rm 1), .G (.Q 1 2 (by decide))]

/-- The weights of the `yFii k`, in the coordinates `(λ(T 0 0), λ(T 1 1), λ(T 2 2), λ(H))`:
`ε₃ - ε₂`, `-ε₃`, `-δ`, `-ε₂`, `-ε₂ - ε₃`. -/
def wtYFii : Fin 5 → Fin 4 → ℤ :=
  ![![0, -1, 1, 0], ![0, 0, -1, 0], ![0, 0, 0, -2], ![0, -1, 0, 0], ![0, -1, -1, 0]]

/-- The weight `∑ n_k wt(yFii k)` of `y_0^{n_0} ⋯ y_4^{n_4}`. -/
def wtNFii (n : Fin 5 → ℕ) (i : Fin 4) : ℤ := ∑ k, (n k : ℤ) * wtYFii k i

/-- The odd lowering generators of row (ii). -/
def vLowFii (b : Bool × Bool) (d : Bool) : GenF := .V ![false, b.1, b.2] d

/-- Twice the weight of `vLowFii b d`. -/
def wt2VFii (b : Bool × Bool) (d : Bool) : Fin 4 → ℤ :=
  ![-1, if b.1 then 1 else -1, if b.2 then 1 else -1, if d then -2 else 2]

/-- The weight of `vLowFii b d` is `-β` for the odd positive root `β` of `V ![true, !b.1, !b.2] (!d)`. -/
theorem wt2VFii_eq_rootFii {K : Type u} [Field K] [CharZero K] (b : Bool × Bool) (d : Bool)
    (i : Fin 4) : (wt2VFii b d i : K) / 2 = -rootFii K ![true, !b.1, !b.2] (!d) i := by
  obtain ⟨b1, b2⟩ := b
  fin_cases i <;> cases b1 <;> cases b2 <;> cases d <;> norm_num [wt2VFii, rootFii]

theorem posNF_yFii (k : Fin 5) : posNF (yFii k) = ![23, 24, 39, 27, 29] k := by
  fin_cases k <;> rfl

theorem yFii_injective : Function.Injective yFii := by
  intro a b h
  have e := congrArg posNF h
  rw [posNF_yFii, posNF_yFii] at e
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd e (by decide)

theorem gparF_yFii (k : Fin 5) : gparF (yFii k) = false := by
  fin_cases k <;> rfl

theorem gparF_vLowFii (b : Bool × Bool) (d : Bool) : gparF (vLowFii b d) = true := rfl

theorem isLowFii_yFii (k : Fin 5) : IsLowFii (yFii k) := by
  rw [isLowFii_iff]
  fin_cases k <;> decide

theorem isLowFii_vLowFii (b : Bool × Bool) (d : Bool) : IsLowFii (vLowFii b d) := rfl

theorem vLowFii_injective {b b' : Bool × Bool} {d d' : Bool} (h : vLowFii b d = vLowFii b' d') :
    b = b' ∧ d = d' := by
  obtain ⟨hs, hd⟩ := GenF.V.inj h
  have h1 := congrFun hs 1
  have h2 := congrFun hs 2
  simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h1 h2
  exact ⟨Prod.ext h1 h2, hd⟩

/-- A `V s d` with `s 0 = false` is a `vLowFii`. -/
theorem V_eq_vLowFii {s : SpinF} (hs : s 0 = false) (d : Bool) :
    GenF.V s d = vLowFii (s 1, s 2) d := by
  have e : s = ![false, s 1, s 2] := by
    rw [← hs]
    exact spinF_eta s
  show GenF.V s d = GenF.V ![false, s 1, s 2] d
  rw [← e]

theorem wZF_yFii (k : Fin 5) (i : Fin 4) : wZF i.val (posNF (yFii k)) = 2 * wtYFii k i := by
  fin_cases k <;> fin_cases i <;> rfl

theorem wZF_vLowFii (b : Bool × Bool) (d : Bool) (i : Fin 4) :
    wZF i.val (posNF (vLowFii b d)) = wt2VFii b d i := by
  obtain ⟨b1, b2⟩ := b
  cases b1 <;> cases b2 <;> cases d <;> fin_cases i <;> rfl

theorem wZF_zero_yFii (k : Fin 5) : wZF 0 (posNF (yFii k)) = 0 := by
  fin_cases k <;> rfl

theorem wZF_zero_vLowFii (b : Bool × Bool) (d : Bool) : wZF 0 (posNF (vLowFii b d)) = -1 :=
  wZF_vLowFii b d 0

theorem wtStF_yFii {K : Type u} [Field K] [CharZero K] (k : Fin 5) (i : Fin 4) :
    wtStF K i (yFii k) = (wtYFii k i : K) := by
  rw [wtStF, wZF_yFii]
  push_cast
  field_simp

theorem wtStF_vLowFii {K : Type u} [Field K] (b : Bool × Bool) (d : Bool) (i : Fin 4) :
    wtStF K i (vLowFii b d) = (wt2VFii b d i : K) / 2 := by
  rw [wtStF, wZF_vLowFii]

/-- **A lowering generator of row (ii)** is one of the `yFii k`, a `vLowFii b d`, or one of `T 1 0`,
`T 2 0`, `Rm 0`, `Q 0 1`, `Q 0 2`, of degree `-2` (`wZF 0` is twice the coordinate `λ(T 0 0)`). -/
theorem isLowFii_cases {x : GenF} (hx : IsLowFii x) :
    (∃ k, x = yFii k) ∨ (∃ b d, x = vLowFii b d) ∨ wZF 0 (posNF x) = -2 := by
  rcases x with (⟨a, b⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | a | a) | _ | _ | _ | ⟨s, d⟩
  · simp only [IsLowFii] at hx
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd hx (by decide)
        | exact Or.inl ⟨0, rfl⟩
        | exact Or.inr (Or.inr rfl)
  · exact hx.elim
  · fin_cases a <;> fin_cases b <;>
      first
        | exact absurd h (by decide)
        | exact Or.inl ⟨4, rfl⟩
        | exact Or.inr (Or.inr rfl)
  · exact hx.elim
  · fin_cases a
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨3, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
  · exact hx.elim
  · exact Or.inl ⟨2, rfl⟩
  · exact hx.elim
  · simp only [IsLowFii] at hx
    exact Or.inr (Or.inl ⟨(s 1, s 2), d, V_eq_vLowFii hx d⟩)

/-- Every basis element is positive or lowering for row (ii), or one of the `cartF i`. -/
theorem genF_trichotomyFii (z : GenF) : IsPosFii z ∨ IsLowFii z ∨ ∃ i, z = cartF i := by
  rw [isPosFii_iff, isLowFii_iff]
  by_cases h1 : posNFii z < 18
  · exact Or.inl h1
  by_cases h2 : 22 ≤ posNFii z
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ⟨⟨posNFii z - 18, by omega⟩, posNFii_injective ?_⟩)
  rw [posNFii_cartF]
  show posNFii z = 18 + (posNFii z - 18)
  omega

/-! ### Ordered monomials -/

section Alg

variable {K : Type u} [Field K]

variable (K) in
/-- **The ordered monomial** `y_0^{n_0} ⋯ y_4^{n_4}` in the degree-0 lowering letters of row (ii). -/
def QuFii (n : Fin 5 → ℕ) : UF4 K :=
  genF K (yFii 0) ^ n 0 * genF K (yFii 1) ^ n 1 * genF K (yFii 2) ^ n 2 * genF K (yFii 3) ^ n 3
    * genF K (yFii 4) ^ n 4

theorem QuFii_zero : QuFii K (fun _ => 0) = 1 := by
  simp [QuFii]

theorem sgF_yFii_left (k : Fin 5) (x : GenF) : sgF K (yFii k) x = 1 := by
  unfold sgF
  rw [gparF_yFii]
  simp

end Alg

section Module

variable {K : Type u} [Field K]
variable {M : Type v} [AddCommGroup M] [Module (UF4 K) M] [Module K M] [IsScalarTower K (UF4 K) M]

/-- **The weight of an ordered monomial** applied to a weight vector. -/
theorem hasWeightF_QuFii_smul [CharZero K] {mu : Fin 4 → K} {X : M} (hX : HasWeightF mu X)
    (n : Fin 5 → ℕ) : HasWeightF (fun i => mu i + (wtNFii n i : K)) (QuFii K n • X) := by
  have h := hasWeightF_pow (hasWeightF_pow (hasWeightF_pow (hasWeightF_pow (hasWeightF_pow hX
    (yFii 4) (n 4)) (yFii 3) (n 3)) (yFii 2) (n 2)) (yFii 1) (n 1)) (yFii 0) (n 0)
  simp only [QuFii, mul_smul]
  refine h.congrF ?_
  funext i
  simp only [wtStF_yFii, wtNFii, Fin.sum_univ_five]
  push_cast
  ring

end Module

/-! ### The highest weight vector -/

section Verma

variable {K : Type u} [Field K] (lam : Fin 4 → K)

theorem pbwFii_smul_hwv_mk (x : UF4 K) : x • hwvFii lam = Submodule.Quotient.mk x := by
  unfold hwvFii
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

theorem pbwFii_isPrimitive_hwv : IsPrimitiveFii K (hwvFii lam) := by
  intro g hg
  rw [pbwFii_smul_hwv_mk, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨g, hg, rfl⟩)

theorem pbwFii_hasWeight_hwv : HasWeightF lam (hwvFii lam) := by
  intro i
  rw [pbwFii_smul_hwv_mk, pbwFii_smul_hwv_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)

/-! ### The Verma module is spanned by the words in the lowering generators -/

/-- The span of the words in the lowering generators of row (ii) applied to `v_λ`. -/
def SpanWFii : Submodule K (VermaFii lam) :=
  Submodule.span K
    (Set.range fun l : {l : List GenF // ∀ x ∈ l, IsLowFii x} => wordF K l.1 • hwvFii lam)

theorem word_mem_SpanWFii {l : List GenF} (hl : ∀ x ∈ l, IsLowFii x) :
    wordF K l • hwvFii lam ∈ SpanWFii lam :=
  Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩

theorem hwvFii_mem_SpanWFii : hwvFii lam ∈ SpanWFii lam := by
  have := word_mem_SpanWFii lam (l := []) (by simp)
  rwa [wordF_nil, one_smul] at this

theorem low_smul_SpanWFii {y : GenF} (hy : IsLowFii y) {X : VermaFii lam} (hX : X ∈ SpanWFii lam) :
    genF K y • X ∈ SpanWFii lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨⟨l, hl⟩, rfl⟩ := hX
    rw [smul_smul, ← wordF_cons]
    refine word_mem_SpanWFii lam (l := y :: l) ?_
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact hl x hx
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genF_smul_comm_KF]; exact Submodule.smul_mem _ _ hX

theorem gen_smul_wordFii [CharZero K] : ∀ (l : List GenF), (∀ x ∈ l, IsLowFii x) → ∀ z : GenF,
    genF K z • wordF K l • hwvFii lam ∈ SpanWFii lam
  | [], _, z => by
    rw [wordF_nil, one_smul]
    rcases genF_trichotomyFii z with hz | hz | ⟨i, rfl⟩
    · rw [pbwFii_isPrimitive_hwv lam z hz]
      exact Submodule.zero_mem _
    · have := word_mem_SpanWFii lam (l := [z]) (by simpa using hz)
      rwa [wordF_cons, wordF_nil, mul_one] at this
    · rw [hasWeightF_apply (pbwFii_hasWeight_hwv lam) i]
      exact Submodule.smul_mem _ _ (hwvFii_mem_SpanWFii lam)
  | y :: l, hl, z => by
    have hy : IsLowFii y := hl y List.mem_cons_self
    have ih := gen_smul_wordFii l (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    rw [wordF_cons, mul_smul, smul_smul, genF_mul, add_smul, smul_assoc, mul_smul,
      Finset.sum_smul]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (low_smul_SpanWFii lam hy (ih z))) ?_
    refine Submodule.sum_mem _ fun w _ => ?_
    rw [smul_assoc]
    exact Submodule.smul_mem _ _ (ih w)

theorem smul_SpanWFii [CharZero K] (u : UF4 K) {X : VermaFii lam} (hX : X ∈ SpanWFii lam) :
    u • X ∈ SpanWFii lam := by
  obtain ⟨f, rfl⟩ := mkUF4_surjective u
  induction f using FreeAlgebra.induction generalizing X with
  | grade0 c =>
    rw [AlgHom.commutes, algebraMap_smul]
    exact Submodule.smul_mem _ _ hX
  | grade1 z =>
    rw [mkUF4_ι]
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨⟨l, hl⟩, rfl⟩ := hX
      exact gen_smul_wordFii lam l hl z
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
    | smul c X _ hX => rw [genF_smul_comm_KF]; exact Submodule.smul_mem _ _ hX
  | mul a b ha hb => rw [map_mul, mul_smul]; exact ha (hb hX)
  | add a b ha hb => rw [map_add, add_smul]; exact Submodule.add_mem _ (ha hX) (hb hX)

/-- **The Verma module of row (ii) is spanned by the words in the lowering generators.** -/
theorem mem_SpanWFii [CharZero K] (X : VermaFii lam) : X ∈ SpanWFii lam := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ X
  rw [← pbwFii_smul_hwv_mk]
  exact smul_SpanWFii lam u (hwvFii_mem_SpanWFii lam)

end Verma

end OddSingularVector
