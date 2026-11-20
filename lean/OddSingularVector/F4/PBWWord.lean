/-
Words in the lowering generators of `F(4)` and the separation of the weights: preparation for the
Poincaré–Birkhoff–Witt statements in the degrees `0` and `-1` (`F4/PBWSpan.lean`,
`F4/PBWIndep.lean`). This follows `G3/PBWWord.lean`.

* `yF4`: the nine negative root vectors of `so(7)`, ordered by height (`ε₂ - ε₁`, `ε₃ - ε₂`, `-ε₃`,
  `ε₃ - ε₁`, `-ε₂`, `-ε₁`, `-ε₂ - ε₃`, `-ε₁ - ε₃`, `-ε₁ - ε₂`), and
  `QuF K n = y_0^{n_0} ⋯ y_8^{n_8}`; the weights `wtYF k` of `yF4 k`, `wtNF n = ∑ n_k wtYF k`,
  and `wt2VF s`, twice the weight of `V s true` (`wt(s) - ½δ`), in the coordinates
  `(λ(T 0 0), λ(T 1 1), λ(T 2 2), λ(H))`, with their values in the table (`wZF_yF4`, `wZF_V`;
  `wZF` is twice the weight).
* `isLowF_cases`: a lowering generator is a `yF4 k`, a `V s true` or `F`.
* `smul_hwvF_mk`, `pbw_isPrimitiveF_hwvF`, `pbw_hasWeightF_hwvF`: the highest weight vector.
* `genF_cart_mul`: `[cartF i, x] = wt_i(x) x`; so a generator shifts the weight
  (`hasWeightF_genF`, `hasWeightF_wordF`).
* `wordF`, `SpanWF`, `mem_SpanWF`: `M(λ)` is spanned by the words in the lowering generators applied
  to `v_λ`.
* `mem_span_weightF`: a vector of weight `μ` in the span of a family of weight vectors is in the
  span of the members of weight `μ` (independence of the simultaneous generalised eigenspaces of
  the `cartF i`).
* `wt2VF_eq_rootF`: `wt(V s true) = β - δ` for the odd root `β = rootF K s` of `V s false`.
-/
import OddSingularVector.F4.Rel
import Mathlib.LinearAlgebra.Eigenspace.Pi

namespace OddSingularVector

open Finset

universe u v

/-! ### The negative root vectors of `so(7)` -/

/-- The nine negative root vectors of `so(7)`, ordered by height: `ε₂ - ε₁`, `ε₃ - ε₂`, `-ε₃`,
`ε₃ - ε₁`, `-ε₂`, `-ε₁`, `-ε₂ - ε₃`, `-ε₁ - ε₃`, `-ε₁ - ε₂`. -/
def yF4 : Fin 9 → GenF := ![.G (.T 1 0), .G (.T 2 1), .G (.Rm 2), .G (.T 2 0), .G (.Rm 1),
  .G (.Rm 0), .G (.Q 1 2 (by decide)), .G (.Q 0 2 (by decide)), .G (.Q 0 1 (by decide))]

/-- The weights of the `yF4 k`, in the coordinates `(λ(T 0 0), λ(T 1 1), λ(T 2 2), λ(H))`. -/
def wtYF : Fin 9 → Fin 4 → ℤ := ![![-1, 1, 0, 0], ![0, -1, 1, 0], ![0, 0, -1, 0], ![-1, 0, 1, 0],
  ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, -1, -1, 0], ![-1, 0, -1, 0], ![-1, -1, 0, 0]]

/-- The weight `∑ n_k wt(yF4 k)` of `y_0^{n_0} ⋯ y_8^{n_8}`. -/
def wtNF (n : Fin 9 → ℕ) (i : Fin 4) : ℤ := ∑ k, (n k : ℤ) * wtYF k i

/-- Twice the weight `wt(s) - ½δ` of the odd lowering generator `V s true`: `(±1, ±1, ±1, -2)`,
with `+1` in the coordinate `a` iff `s a = true`. -/
def wt2VF (s : SpinF) (i : Fin 4) : ℤ :=
  match i with
  | 0 => if s 0 then 1 else -1
  | 1 => if s 1 then 1 else -1
  | 2 => if s 2 then 1 else -1
  | 3 => -2

/-- The weight of `V s true` is `β - δ`, for the odd positive root `β = rootF K s` of
`V s false`. -/
theorem wt2VF_eq_rootF {K : Type u} [Field K] [CharZero K] (s : SpinF) (i : Fin 4) :
    (wt2VF s i : K) / 2 = rootF K s i - ![0, 0, 0, 2] i := by
  fin_cases i <;> norm_num [wt2VF, rootF]

/-- A sum over `Fin 9` as nine terms. -/
theorem sum_univ_nineF {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- A product over `Fin 9` as nine factors. -/
theorem prod_univ_nineF {M : Type*} [CommMonoid M] (f : Fin 9 → M) :
    ∏ k, f k = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_eight]
  rfl

theorem posNF_yF4 (k : Fin 9) : posNF (yF4 k) = ![22, 23, 24, 26, 27, 30, 29, 32, 35] k := by
  fin_cases k <;> rfl

theorem yF4_injective : Function.Injective yF4 := by
  intro a b h
  have e := congrArg posNF h
  rw [posNF_yF4, posNF_yF4] at e
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd e (by decide)

theorem gparF_yF4 (k : Fin 9) : gparF (yF4 k) = false := by
  fin_cases k <;> rfl

theorem gparF_cartF (i : Fin 4) : gparF (cartF i) = false := by
  fin_cases i <;> rfl

theorem isLowF_yF4 (k : Fin 9) : IsLowF (yF4 k) := by
  rw [isLowF_iff, posNF_yF4]
  fin_cases k <;> decide

theorem isLowF_V (s : SpinF) : IsLowF (.V s true) := rfl

theorem wZF_yF4 (k : Fin 9) (i : Fin 4) : wZF i.val (posNF (yF4 k)) = 2 * wtYF k i := by
  fin_cases k <;> fin_cases i <;> rfl

theorem wZF_V (s : SpinF) (i : Fin 4) : wZF i.val (posNF (.V s true)) = wt2VF s i := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : Bool, s = ![a, b, c] := ⟨s 0, s 1, s 2, spinF_eta s⟩
  cases a <;> cases b <;> cases c <;> fin_cases i <;> rfl

theorem wZF_three_yF4 (k : Fin 9) : wZF 3 (posNF (yF4 k)) = 0 := by
  fin_cases k <;> rfl

theorem wZF_three_V (s : SpinF) : wZF 3 (posNF (.V s true)) = -2 :=
  wZF_V s 3

theorem wZF_three_F : wZF 3 (posNF .F) = -4 := rfl

theorem wtStF_yF4 {K : Type u} [Field K] [CharZero K] (k : Fin 9) (i : Fin 4) :
    wtStF K i (yF4 k) = (wtYF k i : K) := by
  rw [wtStF, wZF_yF4]
  push_cast
  field_simp

theorem wtStF_V {K : Type u} [Field K] (s : SpinF) (i : Fin 4) :
    wtStF K i (.V s true) = (wt2VF s i : K) / 2 := by
  rw [wtStF, wZF_V]

/-- **A lowering generator** is one of the `yF4 k`, a `V s true`, or `F`. -/
theorem isLowF_cases {x : GenF} (hx : IsLowF x) :
    (∃ k, x = yF4 k) ∨ (∃ s, x = .V s true) ∨ x = .F := by
  rcases x with (⟨a, b⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | a | a) | _ | _ | _ | ⟨s, d⟩
  · simp only [IsLowF] at hx
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd hx (by decide)
        | exact Or.inl ⟨0, rfl⟩
        | exact Or.inl ⟨1, rfl⟩
        | exact Or.inl ⟨3, rfl⟩
  · exact hx.elim
  · fin_cases a <;> fin_cases b <;>
      first
        | exact absurd h (by decide)
        | exact Or.inl ⟨6, rfl⟩
        | exact Or.inl ⟨7, rfl⟩
        | exact Or.inl ⟨8, rfl⟩
  · exact hx.elim
  · fin_cases a
    · exact Or.inl ⟨5, rfl⟩
    · exact Or.inl ⟨4, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
  · exact hx.elim
  · exact Or.inr (Or.inr rfl)
  · exact hx.elim
  · simp only [IsLowF] at hx
    subst hx
    exact Or.inr (Or.inl ⟨s, rfl⟩)

/-- Every basis element is positive, lowering, or one of the `cartF i`. -/
theorem genF_trichotomy (z : GenF) : IsPosF z ∨ IsLowF z ∨ ∃ i, z = cartF i := by
  rw [isPosF_iff, isLowF_iff]
  by_cases h1 : posNF z < 18
  · exact Or.inl h1
  by_cases h2 : 22 ≤ posNF z
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ⟨⟨posNF z - 18, by omega⟩, posNF_injective ?_⟩)
  rw [posNF_cartF]
  show posNF z = 18 + (posNF z - 18)
  omega

/-! ### Words and ordered monomials -/

section Alg

variable {K : Type u} [Field K]

variable (K) in
/-- **The ordered monomial** `y_0^{n_0} y_1^{n_1} ⋯ y_8^{n_8}` in the negative root vectors of
`so(7)`. -/
def QuF (n : Fin 9 → ℕ) : UF4 K :=
  genF K (yF4 0) ^ n 0 * genF K (yF4 1) ^ n 1 * genF K (yF4 2) ^ n 2 *
    genF K (yF4 3) ^ n 3 * genF K (yF4 4) ^ n 4 * genF K (yF4 5) ^ n 5 *
    genF K (yF4 6) ^ n 6 * genF K (yF4 7) ^ n 7 * genF K (yF4 8) ^ n 8

theorem QuF_zero : QuF K (fun _ => 0) = 1 := by
  simp [QuF]

variable (K) in
/-- The quotient map onto `UF4 K`. -/
noncomputable def mkUF4 : FreeAlgebra K GenF →ₐ[K] UF4 K := RingQuot.mkAlgHom K (RelF K)

theorem mkUF4_surjective : Function.Surjective (mkUF4 K) :=
  RingQuot.mkAlgHom_surjective K (RelF K)

theorem mkUF4_ι (x : GenF) : mkUF4 K (FreeAlgebra.ι K x) = genF K x := rfl

variable (K) in
/-- The product of the generators along a list. -/
def wordF (l : List GenF) : UF4 K := (l.map (genF K)).prod

theorem wordF_nil : wordF K [] = 1 := rfl

theorem wordF_cons (x : GenF) (l : List GenF) : wordF K (x :: l) = genF K x * wordF K l := by
  simp only [wordF, List.map_cons, List.prod_cons]

theorem sgF_cart_left (i : Fin 4) (x : GenF) : sgF K (cartF i) x = 1 := by
  unfold sgF
  rw [gparF_cartF]
  simp

theorem sgF_yF4_left (k : Fin 9) (x : GenF) : sgF K (yF4 k) x = 1 := by
  unfold sgF
  rw [gparF_yF4]
  simp

/-- `[cartF i, x] = wt_i(x) x`. -/
theorem genF_cart_mul [CharZero K] (i : Fin 4) (x : GenF) :
    genF K (cartF i) * genF K x = genF K x * genF K (cartF i) + wtStF K i x • genF K x := by
  rw [genF_mul, sgF_cart_left, one_smul]
  congr 1
  simp only [bcF_cart, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem commute_cartF [CharZero K] (i j : Fin 4) :
    Commute (genF K (cartF i)) (genF K (cartF j)) := by
  have h := genF_cart_mul (K := K) i (cartF j)
  have hw : wZF i.val (posNF (cartF j)) = 0 := by
    fin_cases i <;> fin_cases j <;> rfl
  have hw' : wtStF K i (cartF j) = 0 := by
    simp only [wtStF, hw, Int.cast_zero, zero_div]
  rw [hw', zero_smul, add_zero] at h
  exact h

end Alg

/-! ### Weights in a module -/

section Module

variable {K : Type u} [Field K]
variable {M : Type v} [AddCommGroup M] [Module (UF4 K) M] [Module K M] [IsScalarTower K (UF4 K) M]

theorem genF_smul_comm_KF (x : UF4 K) (c : K) (w : M) : x • c • w = c • x • w :=
  smul_algebra_smul_comm c x w

theorem hasWeightF_apply {mu : Fin 4 → K} {w : M} (h : HasWeightF mu w) (i : Fin 4) :
    genF K (cartF i) • w = mu i • w := by
  rw [h i, algebraMap_smul]

omit [Module K M] [IsScalarTower K (UF4 K) M] in
theorem HasWeightF.congrF {mu nu : Fin 4 → K} {X : M} (h : HasWeightF mu X) (e : mu = nu) :
    HasWeightF nu X :=
  e ▸ h

/-- A generator shifts the weight by its weight. -/
theorem hasWeightF_genF [CharZero K] {mu : Fin 4 → K} {X : M} (hX : HasWeightF mu X)
    (x : GenF) : HasWeightF (fun i => mu i + wtStF K i x) (genF K x • X) := by
  intro i
  rw [algebraMap_smul, smul_smul, genF_cart_mul, add_smul, mul_smul, hasWeightF_apply hX i,
    genF_smul_comm_KF, smul_assoc, add_smul]

theorem hasWeightF_pow [CharZero K] {mu : Fin 4 → K} {X : M} (hX : HasWeightF mu X)
    (x : GenF) : ∀ m : ℕ, HasWeightF (fun i => mu i + (m : K) * wtStF K i x) (genF K x ^ m • X)
  | 0 => by simpa using hX
  | m + 1 => by
    rw [pow_succ', mul_smul]
    refine (hasWeightF_genF (hasWeightF_pow hX x m) x).congrF ?_
    funext i
    push_cast
    ring

/-- Twice the weight of a word (an integer). -/
def wtLF (l : List GenF) (i : Fin 4) : ℤ := (l.map fun x => wZF i.val (posNF x)).sum

theorem wtLF_cons (x : GenF) (l : List GenF) (i : Fin 4) :
    wtLF (x :: l) i = wZF i.val (posNF x) + wtLF l i := by
  simp only [wtLF, List.map_cons, List.sum_cons]

theorem hasWeightF_wordF [CharZero K] {mu : Fin 4 → K} {X : M} (hX : HasWeightF mu X) :
    ∀ l : List GenF, HasWeightF (fun i => mu i + (wtLF l i : K) / 2) (wordF K l • X)
  | [] => by simpa [wtLF, wordF] using hX
  | x :: l => by
    rw [wordF_cons, mul_smul]
    refine (hasWeightF_genF (hasWeightF_wordF hX l) x).congrF ?_
    funext i
    simp only [wtLF_cons, Int.cast_add, wtStF]
    ring

/-- **The weight of an ordered monomial** applied to a weight vector. -/
theorem hasWeightF_QuF_smul [CharZero K] {mu : Fin 4 → K} {X : M} (hX : HasWeightF mu X)
    (n : Fin 9 → ℕ) : HasWeightF (fun i => mu i + (wtNF n i : K)) (QuF K n • X) := by
  have h := hasWeightF_pow (hasWeightF_pow (hasWeightF_pow (hasWeightF_pow (hasWeightF_pow
    (hasWeightF_pow (hasWeightF_pow (hasWeightF_pow (hasWeightF_pow hX (yF4 8) (n 8))
    (yF4 7) (n 7)) (yF4 6) (n 6)) (yF4 5) (n 5)) (yF4 4) (n 4)) (yF4 3) (n 3)) (yF4 2) (n 2))
    (yF4 1) (n 1)) (yF4 0) (n 0)
  simp only [QuF, mul_smul]
  refine h.congrF ?_
  funext i
  simp only [wtStF_yF4, wtNF, sum_univ_nineF]
  push_cast
  ring

end Module

/-! ### The highest weight vector -/

section Verma

variable {K : Type u} [Field K] (lam : Fin 4 → K)

theorem smul_hwvF_mk (x : UF4 K) : x • hwvF lam = Submodule.Quotient.mk x := by
  unfold hwvF
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

theorem pbw_isPrimitiveF_hwvF : IsPrimitiveF K (hwvF lam) := by
  intro g hg
  rw [smul_hwvF_mk, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨g, hg, rfl⟩)

theorem pbw_hasWeightF_hwvF : HasWeightF lam (hwvF lam) := by
  intro i
  rw [smul_hwvF_mk, smul_hwvF_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)

/-! ### The Verma module is spanned by the words in the lowering generators -/

/-- The span of the words in the lowering generators applied to `v_λ`. -/
def SpanWF : Submodule K (VermaF lam) :=
  Submodule.span K
    (Set.range fun l : {l : List GenF // ∀ x ∈ l, IsLowF x} => wordF K l.1 • hwvF lam)

theorem word_mem_SpanWF {l : List GenF} (hl : ∀ x ∈ l, IsLowF x) :
    wordF K l • hwvF lam ∈ SpanWF lam :=
  Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩

theorem hwvF_mem_SpanWF : hwvF lam ∈ SpanWF lam := by
  have := word_mem_SpanWF lam (l := []) (by simp)
  rwa [wordF_nil, one_smul] at this

theorem low_smul_SpanWF {y : GenF} (hy : IsLowF y) {X : VermaF lam} (hX : X ∈ SpanWF lam) :
    genF K y • X ∈ SpanWF lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨⟨l, hl⟩, rfl⟩ := hX
    rw [smul_smul, ← wordF_cons]
    refine word_mem_SpanWF lam (l := y :: l) ?_
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact hl x hx
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genF_smul_comm_KF]; exact Submodule.smul_mem _ _ hX

theorem gen_smul_wordF [CharZero K] : ∀ (l : List GenF), (∀ x ∈ l, IsLowF x) → ∀ z : GenF,
    genF K z • wordF K l • hwvF lam ∈ SpanWF lam
  | [], _, z => by
    rw [wordF_nil, one_smul]
    rcases genF_trichotomy z with hz | hz | ⟨i, rfl⟩
    · rw [pbw_isPrimitiveF_hwvF lam z hz]
      exact Submodule.zero_mem _
    · have := word_mem_SpanWF lam (l := [z]) (by simpa using hz)
      rwa [wordF_cons, wordF_nil, mul_one] at this
    · rw [hasWeightF_apply (pbw_hasWeightF_hwvF lam) i]
      exact Submodule.smul_mem _ _ (hwvF_mem_SpanWF lam)
  | y :: l, hl, z => by
    have hy : IsLowF y := hl y List.mem_cons_self
    have ih := gen_smul_wordF l (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    rw [wordF_cons, mul_smul, smul_smul, genF_mul, add_smul, smul_assoc, mul_smul,
      Finset.sum_smul]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (low_smul_SpanWF lam hy (ih z))) ?_
    refine Submodule.sum_mem _ fun w _ => ?_
    rw [smul_assoc]
    exact Submodule.smul_mem _ _ (ih w)

theorem smul_SpanWF [CharZero K] (u : UF4 K) {X : VermaF lam} (hX : X ∈ SpanWF lam) :
    u • X ∈ SpanWF lam := by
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
      exact gen_smul_wordF lam l hl z
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
    | smul c X _ hX => rw [genF_smul_comm_KF]; exact Submodule.smul_mem _ _ hX
  | mul a b ha hb => rw [map_mul, mul_smul]; exact ha (hb hX)
  | add a b ha hb => rw [map_add, add_smul]; exact Submodule.add_mem _ (ha hX) (hb hX)

/-- **The Verma module is spanned by the words in the lowering generators.** -/
theorem mem_SpanWF [CharZero K] (X : VermaF lam) : X ∈ SpanWF lam := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ X
  rw [← smul_hwvF_mk]
  exact smul_SpanWF lam u (hwvF_mem_SpanWF lam)

end Verma

/-! ### Separating the weights -/

section Separate

variable {K : Type u} [Field K]
variable {M : Type v} [AddCommGroup M] [Module (UF4 K) M] [Module K M] [IsScalarTower K (UF4 K) M]

variable (M) in
/-- The action of an element of `UF4 K` as a `K`-linear endomorphism. -/
def actEndF (x : UF4 K) : Module.End K M where
  toFun z := x • z
  map_add' := smul_add x
  map_smul' c z := genF_smul_comm_KF x c z

theorem actEndF_commute [CharZero K] (i j : Fin 4) :
    Commute (actEndF M (genF K (cartF i))) (actEndF M (genF K (cartF j))) := by
  refine LinearMap.ext fun z => ?_
  show genF K (cartF i) • genF K (cartF j) • z = genF K (cartF j) • genF K (cartF i) • z
  rw [smul_smul, smul_smul, (commute_cartF i j).eq]

theorem HasWeightF.mem_iInf {mu : Fin 4 → K} {z : M} (h : HasWeightF mu z) :
    z ∈ ⨅ i, (actEndF M (genF K (cartF i))).maxGenEigenspace (mu i) := by
  rw [Submodule.mem_iInf]
  intro i
  refine Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr ?_)
  show genF K (cartF i) • z = mu i • z
  exact hasWeightF_apply h i

/-- **Separation of the weights.** A vector of weight `μ` in the span of a family of weight vectors
is in the span of the members of weight `μ`. -/
theorem mem_span_weightF [CharZero K] {ι : Type*} (f : ι → M) (γ : ι → Fin 4 → K)
    (hf : ∀ i, HasWeightF (γ i) (f i)) {X : M} (hX : X ∈ Submodule.span K (Set.range f))
    {mu : Fin 4 → K} (hXmu : HasWeightF mu X) :
    X ∈ Submodule.span K (f '' {i | γ i = mu}) := by
  classical
  have hAB : Submodule.span K (Set.range f) ≤
      Submodule.span K (f '' {i | γ i = mu}) ⊔ Submodule.span K (f '' {i | γ i ≠ mu}) := by
    rw [← Submodule.span_union]
    refine Submodule.span_mono ?_
    rintro z ⟨i, rfl⟩
    by_cases h : γ i = mu
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr ⟨i, h, rfl⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hAB hX)
  let F : Fin 4 → Module.End K M := fun i => actEndF M (genF K (cartF i))
  let W : (Fin 4 → K) → Submodule K M := fun χ => ⨅ i, (F i).maxGenEigenspace (χ i)
  have hind : iSupIndep W :=
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo F
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (actEndF_commute j i) φ)
  have haW : a ∈ W mu := by
    refine (Submodule.span_le.mpr ?_ : Submodule.span K (f '' {i | γ i = mu}) ≤ W mu) ha
    rintro z ⟨i, hi, rfl⟩
    have h := HasWeightF.mem_iInf (hf i)
    rw [show γ i = mu from hi] at h
    exact h
  have hbW : b ∈ ⨆ (χ) (_ : χ ≠ mu), W χ := by
    refine (Submodule.span_le.mpr ?_ :
      Submodule.span K (f '' {i | γ i ≠ mu}) ≤ ⨆ (χ) (_ : χ ≠ mu), W χ) hb
    rintro z ⟨i, hi, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hi (HasWeightF.mem_iInf (hf i)))
  have hbmu : b ∈ W mu := by
    have e : b = X - a := by rw [← hab]; abel
    rw [e]
    exact Submodule.sub_mem _ (HasWeightF.mem_iInf hXmu) haW
  have hb0 : b = 0 := Submodule.disjoint_def.mp (hind mu) b hbmu hbW
  rw [← hab, hb0, add_zero]
  exact ha

end Separate

end OddSingularVector
