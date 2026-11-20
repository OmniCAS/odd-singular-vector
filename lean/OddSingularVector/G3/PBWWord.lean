/-
Words in the lowering generators of `G(3)` and the separation of the weights: preparation for the
Poincaré–Birkhoff–Witt statements in the degrees `0` and `-1` (`G3/PBWSpan.lean`,
`G3/PBWIndep.lean`). This follows `D21/Span.lean`.

* `yG`: the six negative root vectors of `G_2`, ordered by height (`-ε₁`, `ε₁ - ε₂`, `-ε₂`, `ε₃`,
  `ε₃ - ε₁`, `ε₃ - ε₂`), and `QuG K n = y_0^{n_0} ⋯ y_5^{n_5}`; the weights `wtYG k` of `yG k`,
  `wtNG n = ∑ n_k wtYG k`, and `wtVG q` (that of `V q true`, `-δ + wt(e_q)`), in the coordinates
  `(λ(K 0), λ(K 1), λ(H))`, with their values in the table (`wZG_yG`, `wZG_V`).
* `isLowG_cases`: a lowering generator is a `yG k`, a `V q true` or `F`.
* `smul_hwvG_mk`, `pbw_isPrimitiveG_hwvG`, `pbw_hasWeightG_hwvG`: the highest weight vector.
* `genG_cart_mul`: `[cartG i, x] = wt_i(x) x`; so a generator shifts the weight
  (`hasWeightG_genG`, `hasWeightG_wordG`).
* `wordG`, `SpanWG`, `mem_SpanWG`: `M(λ)` is spanned by the words in the lowering generators applied
  to `v_λ`.
* `mem_span_weightG`: a vector of weight `μ` in the span of a family of weight vectors is in the
  span of the members of weight `μ` (independence of the simultaneous generalised eigenspaces of
  the `cartG i`).
* `wtVG_eq_rootG`: `wt(V q true) = β - 2δ` for the odd root `β = rootG K q`.
-/
import OddSingularVector.G3.Rel
import Mathlib.LinearAlgebra.Eigenspace.Pi

namespace OddSingularVector

open Finset

universe u v

/-! ### The negative root vectors of `G_2` -/

/-- The six negative root vectors of `G_2`, ordered by height: `-ε₁`, `ε₁ - ε₂`, `-ε₂`, `ε₃`,
`ε₃ - ε₁`, `ε₃ - ε₂`. -/
def yG : Fin 6 → GenG := ![.G (.S true 0), .G (.L 0 1 (by decide)), .G (.S true 1),
  .G (.S false 2), .G (.L 2 0 (by decide)), .G (.L 2 1 (by decide))]

/-- The weights of the `yG k`, in the coordinates `(λ(K 0), λ(K 1), λ(H))`. -/
def wtYG : Fin 6 → Fin 3 → ℤ :=
  ![![-2, 1, 0], ![3, -2, 0], ![1, -1, 0], ![-1, 0, 0], ![-3, 1, 0], ![0, -1, 0]]

/-- The weight `∑ n_k wt(yG k)` of `y_0^{n_0} ⋯ y_5^{n_5}`. -/
def wtNG (n : Fin 6 → ℕ) (i : Fin 3) : ℤ := ∑ k, (n k : ℤ) * wtYG k i

/-- The weight `-δ + wt(e_q)` of the odd lowering generator `V q true`. -/
def wtVG : W7 → Fin 3 → ℤ
  | some (false, a) => ![![2, -1, -1], ![-1, 1, -1], ![-1, 0, -1]] a
  | some (true, a) => ![![-2, 1, -1], ![1, -1, -1], ![1, 0, -1]] a
  | none => ![0, 0, -1]

/-- The weight of `V q true` is `β - 2δ`, for the odd positive root `β = rootG K q` of
`V q false`. -/
theorem wtVG_eq_rootG {K : Type u} [Field K] (q : W7) (i : Fin 3) :
    (wtVG q i : K) = rootG K q i - ![0, 0, 2] i := by
  rcases q with _ | ⟨_ | _, a⟩
  · fin_cases i <;> norm_num [wtVG, rootG]
  · fin_cases a <;> fin_cases i <;> simp [wtVG, rootG, epsG] <;> norm_num
  · fin_cases a <;> fin_cases i <;> simp [wtVG, rootG, epsG] <;> norm_num

theorem posNG_yG (k : Fin 6) : posNG (yG k) = ![18, 17, 20, 22, 24, 26] k := by
  fin_cases k <;> rfl

theorem yG_injective : Function.Injective yG := by decide

theorem gparG_yG (k : Fin 6) : gparG (yG k) = false := by
  fin_cases k <;> rfl

theorem gparG_cartG (i : Fin 3) : gparG (cartG i) = false := by
  fin_cases i <;> rfl

theorem isLowG_yG (k : Fin 6) : IsLowG (yG k) := by
  rw [isLowG_iff, posNG_yG]
  fin_cases k <;> decide

theorem isLowG_V (q : W7) : IsLowG (.V q true) := rfl

theorem wZG_yG (k : Fin 6) (i : Fin 3) : wZG i.val (posNG (yG k)) = wtYG k i := by
  fin_cases k <;> fin_cases i <;> rfl

theorem wZG_V (q : W7) (i : Fin 3) : wZG i.val (posNG (.V q true)) = wtVG q i := by
  rcases q with _ | ⟨_ | _, a⟩
  · fin_cases i <;> rfl
  · fin_cases a <;> fin_cases i <;> rfl
  · fin_cases a <;> fin_cases i <;> rfl

theorem wZG_two_yG (k : Fin 6) : wZG 2 (posNG (yG k)) = 0 := by
  fin_cases k <;> rfl

theorem wZG_two_V (q : W7) : wZG 2 (posNG (.V q true)) = -1 := by
  rcases q with _ | ⟨_ | _, a⟩
  · rfl
  · fin_cases a <;> rfl
  · fin_cases a <;> rfl

theorem wZG_two_F : wZG 2 (posNG .F) = -2 := rfl

/-- **A lowering generator** is one of the `yG k`, a `V q true`, or `F`. -/
theorem isLowG_cases {x : GenG} (hx : IsLowG x) :
    (∃ k, x = yG k) ∨ (∃ q, x = .V q true) ∨ x = .F := by
  rcases x with (⟨a, b, h⟩ | ⟨b, a⟩ | j) | _ | _ | _ | ⟨p, d⟩
  · simp only [IsLowG] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨4, rfl⟩
    · exact Or.inl ⟨5, rfl⟩
  · simp only [IsLowG] at hx
    rcases hx with ⟨rfl, ha⟩ | ⟨rfl, rfl⟩
    · fin_cases a
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
      · exact absurd rfl ha
    · exact Or.inl ⟨3, rfl⟩
  · exact hx.elim
  · exact hx.elim
  · exact Or.inr (Or.inr rfl)
  · exact hx.elim
  · simp only [IsLowG] at hx
    subst hx
    exact Or.inr (Or.inl ⟨p, rfl⟩)

/-- Every basis element is positive, lowering, or one of the `cartG i`. -/
theorem genG_trichotomy (z : GenG) : IsPosG z ∨ IsLowG z ∨ ∃ i, z = cartG i := by
  rw [isPosG_iff, isLowG_iff]
  by_cases h1 : posNG z < 14
  · exact Or.inl h1
  by_cases h2 : 17 ≤ posNG z
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ⟨⟨posNG z - 14, by omega⟩, posNG_injective ?_⟩)
  rw [posNG_cartG]
  show posNG z = 14 + (posNG z - 14)
  omega

/-! ### Words and ordered monomials -/

section Alg

variable {K : Type u} [Field K]

variable (K) in
/-- **The ordered monomial** `y_0^{n_0} y_1^{n_1} ⋯ y_5^{n_5}` in the negative root vectors of
`G_2`. -/
def QuG (n : Fin 6 → ℕ) : UG K :=
  genG K (yG 0) ^ n 0 * genG K (yG 1) ^ n 1 * genG K (yG 2) ^ n 2 *
    genG K (yG 3) ^ n 3 * genG K (yG 4) ^ n 4 * genG K (yG 5) ^ n 5

theorem QuG_zero : QuG K (fun _ => 0) = 1 := by
  simp [QuG]

variable (K) in
/-- The quotient map onto `UG K`. -/
noncomputable def mkUG : FreeAlgebra K GenG →ₐ[K] UG K := RingQuot.mkAlgHom K (RelG K)

theorem mkUG_surjective : Function.Surjective (mkUG K) := RingQuot.mkAlgHom_surjective K (RelG K)

theorem mkUG_ι (x : GenG) : mkUG K (FreeAlgebra.ι K x) = genG K x := rfl

variable (K) in
/-- The product of the generators along a list. -/
def wordG (l : List GenG) : UG K := (l.map (genG K)).prod

theorem wordG_nil : wordG K [] = 1 := rfl

theorem wordG_cons (x : GenG) (l : List GenG) : wordG K (x :: l) = genG K x * wordG K l := by
  simp only [wordG, List.map_cons, List.prod_cons]

theorem sgG_cart_left (i : Fin 3) (x : GenG) : sgG K (cartG i) x = 1 := by
  unfold sgG
  rw [gparG_cartG]
  simp

theorem sgG_yG_left (k : Fin 6) (x : GenG) : sgG K (yG k) x = 1 := by
  unfold sgG
  rw [gparG_yG]
  simp

/-- `[cartG i, x] = wt_i(x) x`. -/
theorem genG_cart_mul [CharZero K] (i : Fin 3) (x : GenG) :
    genG K (cartG i) * genG K x = genG K x * genG K (cartG i) + wtStG K i x • genG K x := by
  rw [genG_mul, sgG_cart_left, one_smul]
  congr 1
  simp only [bcG_cart, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem commute_cartG [CharZero K] (i j : Fin 3) :
    Commute (genG K (cartG i)) (genG K (cartG j)) := by
  have h := genG_cart_mul (K := K) i (cartG j)
  have hw : wZG i.val (posNG (cartG j)) = 0 := by
    fin_cases i <;> fin_cases j <;> rfl
  have hw' : wtStG K i (cartG j) = 0 := by
    simp only [wtStG, hw, Int.cast_zero]
  rw [hw', zero_smul, add_zero] at h
  exact h

end Alg

/-! ### Weights in a module -/

section Module

variable {K : Type u} [Field K]
variable {M : Type v} [AddCommGroup M] [Module (UG K) M] [Module K M] [IsScalarTower K (UG K) M]

theorem genG_smul_comm_KG (x : UG K) (c : K) (w : M) : x • c • w = c • x • w :=
  smul_algebra_smul_comm c x w

theorem hasWeightG_apply {mu : Fin 3 → K} {w : M} (h : HasWeightG mu w) (i : Fin 3) :
    genG K (cartG i) • w = mu i • w := by
  rw [h i, algebraMap_smul]

omit [Module K M] [IsScalarTower K (UG K) M] in
theorem HasWeightG.congrG {mu nu : Fin 3 → K} {X : M} (h : HasWeightG mu X) (e : mu = nu) :
    HasWeightG nu X :=
  e ▸ h

/-- A generator shifts the weight by its weight. -/
theorem hasWeightG_genG [CharZero K] {mu : Fin 3 → K} {X : M} (hX : HasWeightG mu X)
    (x : GenG) : HasWeightG (fun i => mu i + wtStG K i x) (genG K x • X) := by
  intro i
  rw [algebraMap_smul, smul_smul, genG_cart_mul, add_smul, mul_smul, hasWeightG_apply hX i,
    genG_smul_comm_KG, smul_assoc, add_smul]

theorem hasWeightG_pow [CharZero K] {mu : Fin 3 → K} {X : M} (hX : HasWeightG mu X)
    (x : GenG) : ∀ m : ℕ, HasWeightG (fun i => mu i + (m : K) * wtStG K i x) (genG K x ^ m • X)
  | 0 => by simpa using hX
  | m + 1 => by
    rw [pow_succ', mul_smul]
    refine (hasWeightG_genG (hasWeightG_pow hX x m) x).congrG ?_
    funext i
    push_cast
    ring

/-- The integer weight of a word. -/
def wtLG (l : List GenG) (i : Fin 3) : ℤ := (l.map fun x => wZG i.val (posNG x)).sum

theorem wtLG_cons (x : GenG) (l : List GenG) (i : Fin 3) :
    wtLG (x :: l) i = wZG i.val (posNG x) + wtLG l i := by
  simp only [wtLG, List.map_cons, List.sum_cons]

theorem hasWeightG_wordG [CharZero K] {mu : Fin 3 → K} {X : M} (hX : HasWeightG mu X) :
    ∀ l : List GenG, HasWeightG (fun i => mu i + (wtLG l i : K)) (wordG K l • X)
  | [] => by simpa [wtLG, wordG] using hX
  | x :: l => by
    rw [wordG_cons, mul_smul]
    refine (hasWeightG_genG (hasWeightG_wordG hX l) x).congrG ?_
    funext i
    simp only [wtLG_cons, Int.cast_add, wtStG]
    ring

/-- **The weight of an ordered monomial** applied to a weight vector. -/
theorem hasWeightG_QuG_smul [CharZero K] {mu : Fin 3 → K} {X : M} (hX : HasWeightG mu X)
    (n : Fin 6 → ℕ) : HasWeightG (fun i => mu i + (wtNG n i : K)) (QuG K n • X) := by
  have h := hasWeightG_pow (hasWeightG_pow (hasWeightG_pow (hasWeightG_pow (hasWeightG_pow
    (hasWeightG_pow hX (yG 5) (n 5)) (yG 4) (n 4)) (yG 3) (n 3)) (yG 2) (n 2)) (yG 1) (n 1))
    (yG 0) (n 0)
  simp only [QuG, mul_smul]
  refine h.congrG ?_
  funext i
  simp only [wtStG, wZG_yG, wtNG, Fin.sum_univ_six]
  push_cast
  ring

end Module

/-! ### The highest weight vector -/

section Verma

variable {K : Type u} [Field K] (lam : Fin 3 → K)

theorem smul_hwvG_mk (x : UG K) : x • hwvG lam = Submodule.Quotient.mk x := by
  unfold hwvG
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

theorem pbw_isPrimitiveG_hwvG : IsPrimitiveG K (hwvG lam) := by
  intro g hg
  rw [smul_hwvG_mk, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨g, hg, rfl⟩)

theorem pbw_hasWeightG_hwvG : HasWeightG lam (hwvG lam) := by
  intro i
  rw [smul_hwvG_mk, smul_hwvG_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)

/-! ### The Verma module is spanned by the words in the lowering generators -/

/-- The span of the words in the lowering generators applied to `v_λ`. -/
def SpanWG : Submodule K (VermaG lam) :=
  Submodule.span K
    (Set.range fun l : {l : List GenG // ∀ x ∈ l, IsLowG x} => wordG K l.1 • hwvG lam)

theorem word_mem_SpanWG {l : List GenG} (hl : ∀ x ∈ l, IsLowG x) :
    wordG K l • hwvG lam ∈ SpanWG lam :=
  Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩

theorem hwvG_mem_SpanWG : hwvG lam ∈ SpanWG lam := by
  have := word_mem_SpanWG lam (l := []) (by simp)
  rwa [wordG_nil, one_smul] at this

theorem low_smul_SpanWG {y : GenG} (hy : IsLowG y) {X : VermaG lam} (hX : X ∈ SpanWG lam) :
    genG K y • X ∈ SpanWG lam := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨⟨l, hl⟩, rfl⟩ := hX
    rw [smul_smul, ← wordG_cons]
    refine word_mem_SpanWG lam (l := y :: l) ?_
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact hl x hx
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [genG_smul_comm_KG]; exact Submodule.smul_mem _ _ hX

theorem gen_smul_wordG [CharZero K] : ∀ (l : List GenG), (∀ x ∈ l, IsLowG x) → ∀ z : GenG,
    genG K z • wordG K l • hwvG lam ∈ SpanWG lam
  | [], _, z => by
    rw [wordG_nil, one_smul]
    rcases genG_trichotomy z with hz | hz | ⟨i, rfl⟩
    · rw [pbw_isPrimitiveG_hwvG lam z hz]
      exact Submodule.zero_mem _
    · have := word_mem_SpanWG lam (l := [z]) (by simpa using hz)
      rwa [wordG_cons, wordG_nil, mul_one] at this
    · rw [hasWeightG_apply (pbw_hasWeightG_hwvG lam) i]
      exact Submodule.smul_mem _ _ (hwvG_mem_SpanWG lam)
  | y :: l, hl, z => by
    have hy : IsLowG y := hl y List.mem_cons_self
    have ih := gen_smul_wordG l (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    rw [wordG_cons, mul_smul, smul_smul, genG_mul, add_smul, smul_assoc, mul_smul,
      Finset.sum_smul]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (low_smul_SpanWG lam hy (ih z))) ?_
    refine Submodule.sum_mem _ fun w _ => ?_
    rw [smul_assoc]
    exact Submodule.smul_mem _ _ (ih w)

theorem smul_SpanWG [CharZero K] (u : UG K) {X : VermaG lam} (hX : X ∈ SpanWG lam) :
    u • X ∈ SpanWG lam := by
  obtain ⟨f, rfl⟩ := mkUG_surjective u
  induction f using FreeAlgebra.induction generalizing X with
  | grade0 c =>
    rw [AlgHom.commutes, algebraMap_smul]
    exact Submodule.smul_mem _ _ hX
  | grade1 z =>
    rw [mkUG_ι]
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨⟨l, hl⟩, rfl⟩ := hX
      exact gen_smul_wordG lam l hl z
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add X Y _ _ hX hY => rw [smul_add]; exact Submodule.add_mem _ hX hY
    | smul c X _ hX => rw [genG_smul_comm_KG]; exact Submodule.smul_mem _ _ hX
  | mul a b ha hb => rw [map_mul, mul_smul]; exact ha (hb hX)
  | add a b ha hb => rw [map_add, add_smul]; exact Submodule.add_mem _ (ha hX) (hb hX)

/-- **The Verma module is spanned by the words in the lowering generators.** -/
theorem mem_SpanWG [CharZero K] (X : VermaG lam) : X ∈ SpanWG lam := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ X
  rw [← smul_hwvG_mk]
  exact smul_SpanWG lam u (hwvG_mem_SpanWG lam)

end Verma

/-! ### Separating the weights -/

section Separate

variable {K : Type u} [Field K]
variable {M : Type v} [AddCommGroup M] [Module (UG K) M] [Module K M] [IsScalarTower K (UG K) M]

variable (M) in
/-- The action of an element of `UG K` as a `K`-linear endomorphism. -/
def actEndG (x : UG K) : Module.End K M where
  toFun z := x • z
  map_add' := smul_add x
  map_smul' c z := genG_smul_comm_KG x c z

theorem actEndG_commute [CharZero K] (i j : Fin 3) :
    Commute (actEndG M (genG K (cartG i))) (actEndG M (genG K (cartG j))) := by
  refine LinearMap.ext fun z => ?_
  show genG K (cartG i) • genG K (cartG j) • z = genG K (cartG j) • genG K (cartG i) • z
  rw [smul_smul, smul_smul, (commute_cartG i j).eq]

theorem HasWeightG.mem_iInf {mu : Fin 3 → K} {z : M} (h : HasWeightG mu z) :
    z ∈ ⨅ i, (actEndG M (genG K (cartG i))).maxGenEigenspace (mu i) := by
  rw [Submodule.mem_iInf]
  intro i
  refine Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr ?_)
  show genG K (cartG i) • z = mu i • z
  exact hasWeightG_apply h i

/-- **Separation of the weights.** A vector of weight `μ` in the span of a family of weight vectors
is in the span of the members of weight `μ`. -/
theorem mem_span_weightG [CharZero K] {ι : Type*} (f : ι → M) (γ : ι → Fin 3 → K)
    (hf : ∀ i, HasWeightG (γ i) (f i)) {X : M} (hX : X ∈ Submodule.span K (Set.range f))
    {mu : Fin 3 → K} (hXmu : HasWeightG mu X) :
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
  let F : Fin 3 → Module.End K M := fun i => actEndG M (genG K (cartG i))
  let W : (Fin 3 → K) → Submodule K M := fun χ => ⨅ i, (F i).maxGenEigenspace (χ i)
  have hind : iSupIndep W :=
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo F
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (actEndG_commute j i) φ)
  have haW : a ∈ W mu := by
    refine (Submodule.span_le.mpr ?_ : Submodule.span K (f '' {i | γ i = mu}) ≤ W mu) ha
    rintro z ⟨i, hi, rfl⟩
    have h := HasWeightG.mem_iInf (hf i)
    rw [show γ i = mu from hi] at h
    exact h
  have hbW : b ∈ ⨆ (χ) (_ : χ ≠ mu), W χ := by
    refine (Submodule.span_le.mpr ?_ :
      Submodule.span K (f '' {i | γ i ≠ mu}) ≤ ⨆ (χ) (_ : χ ≠ mu), W χ) hb
    rintro z ⟨i, hi, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hi (HasWeightG.mem_iInf (hf i)))
  have hbmu : b ∈ W mu := by
    have e : b = X - a := by rw [← hab]; abel
    rw [e]
    exact Submodule.sub_mem _ (HasWeightG.mem_iInf hXmu) haW
  have hb0 : b = 0 := Submodule.disjoint_def.mp (hind mu) b hbmu hbW
  rw [← hab, hb0, add_zero]
  exact ha

end Separate

end OddSingularVector
