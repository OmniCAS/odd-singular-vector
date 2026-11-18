/-
Proposition 9, uniqueness: in the Verma module of `osp`, every vector of weight `λ - β`
(`β = δ_s - ε_t`) annihilated by `n⁺` is a scalar multiple of `S_{-β} v`.

Three steps.

* **Spanning** (`smul_mem_Wsp`). `U(osp) v` is spanned by the vectors
  `x₁ ⋯ x_k u v` with `u ∈ U(gl(N|M))` and the `x_i` among the negative root vectors outside
  `gl(N|M)`, i.e. the generators `Q a b` and `Rm a`. This is a straightening argument that uses the
  brackets of `OSP/Basic.lean`.
* **The sum of the Cartan generators** `C = ∑ T a a` (`Lev.eig`). It acts on `u v` by `∑ λ_a`
  (it is the image of a central element of `U(gl(N|M))`), and each factor `Q a b` or `Rm a` lowers
  its eigenvalue by `2` or `1`. A vector of weight `λ - β` has the eigenvalue `∑ λ_a`, so in
  characteristic zero it lies in `U(gl(N|M)) v` (`mem_gl_of_Cel`).
* **Reduction to `gl(N|M)`**. The Verma module of `osp`, as a module over `U(gl(N|M))`, maps to
  the model of `gl(N|M)` (`PhiL ∘ vermaOToModel`), and the uniqueness statement of
  `Model/Unique.lean`, which is proved for any such module, applies.
-/
import OddSingularVector.OSP.Existence

namespace OddSingularVector

universe u v

variable {K : Type u} [Field K] {N M : ℕ}

attribute [local instance] stdParity

/-! ### Restriction of homomorphisms -/

section ResMap

variable {V : Type v} [AddCommGroup V] [Module K V] {W : Type v} [AddCommGroup W] [Module K W]
  (odd : Bool) [Module (UO K odd N M) V] [Module (UO K odd N M) W]

/-- A homomorphism of `U(osp)`-modules, as a homomorphism of `U(gl(N|M))`-modules. -/
noncomputable def resMap (f : V →ₗ[UO K odd N M] W) : ResO odd V →ₗ[U K N M] ResO odd W where
  toFun x := toRes K odd (f ((toRes K odd).symm x))
  map_add' a b := by rw [map_add, map_add, map_add]
  map_smul' x a := by
    obtain ⟨w, rfl⟩ := (toRes K odd).surjective a
    rw [RingHom.id_apply, smul_toRes, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      map_smul, smul_toRes]

theorem resMap_apply (f : V →ₗ[UO K odd N M] W) (w : V) :
    resMap odd f (toRes K odd w) = toRes K odd (f w) := by
  show toRes K odd (f ((toRes K odd).symm (toRes K odd w))) = _
  rw [LinearEquiv.symm_apply_apply]

end ResMap

/-! ### Spanning -/

/-- `Lev K odd N M v j w`: the vector `w` is obtained from a vector of `U(gl(N|M)) v` by applying
generators `Q a b` (each counted `2`) and `Rm a` (each counted `1`), `j` in total. -/
inductive Lev (K : Type u) [Field K] (odd : Bool) (N M : ℕ) {V : Type v} [AddCommGroup V]
    [Module (UO K odd N M) V] (v : V) : ℕ → V → Prop
  | base (x : U K N M) : Lev K odd N M v 0 (glToOsp odd x • v)
  | stepQ (a b : Idx N M) {j : ℕ} {w : V} :
      Lev K odd N M v j w → Lev K odd N M v (j + 2) (gen K odd (.Q a b) • w)
  | stepR (a : Idx N M) {j : ℕ} {w : V} :
      Lev K odd N M v j w → Lev K odd N M v (j + 1) (gen K odd (.Rm a) • w)

section Span

variable {V : Type v} [AddCommGroup V] [Module K V] (odd : Bool) [Module (UO K odd N M) V]
  [IsScalarTower K (UO K odd N M) V]

variable (K N M) in
/-- The span of the vectors `x₁ ⋯ x_k u v`. -/
def Wsp (v : V) : Submodule K V := Submodule.span K {w | ∃ j, Lev K odd N M v j w}

variable {odd} {v : V}

omit [IsScalarTower K (UO K odd N M) V] in
theorem Lev.mem {j : ℕ} {w : V} (h : Lev K odd N M v j w) : w ∈ Wsp K N M odd v :=
  Submodule.subset_span ⟨j, h⟩

omit [IsScalarTower K (UO K odd N M) V] in
theorem Wsp_induction {P : V → Prop} (hmem : ∀ j w, Lev K odd N M v j w → P w) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : K) x, P x → P (c • x)) {w : V}
    (hw : w ∈ Wsp K N M odd v) : P w := by
  refine Submodule.span_induction (p := fun x _ => P x) ?_ h0 (fun x y _ _ => hadd x y)
    (fun c x _ => hsmul c x) hw
  rintro x ⟨j, hj⟩
  exact hmem j x hj

/-- Stability under any element once the generating vectors are handled. -/
theorem Wsp_of_gen (x : UO K odd N M)
    (h : ∀ j w, Lev K odd N M v j w → x • w ∈ Wsp K N M odd v) {w : V}
    (hw : w ∈ Wsp K N M odd v) : x • w ∈ Wsp K N M odd v := by
  refine Wsp_induction (P := fun w => x • w ∈ Wsp K N M odd v) h ?_ ?_ ?_ hw
  · rw [smul_zero]
    exact Submodule.zero_mem _
  · intro a b ha hb
    rw [smul_add]
    exact Submodule.add_mem _ ha hb
  · intro c a ha
    rw [smul_alg_comm]
    exact Submodule.smul_mem _ c ha

theorem Wsp_Q (a b : Idx N M) {w : V} (hw : w ∈ Wsp K N M odd v) :
    gen K odd (.Q a b) • w ∈ Wsp K N M odd v :=
  Wsp_of_gen _ (fun _ _ h => (Lev.stepQ a b h).mem) hw

theorem Wsp_Rm (a : Idx N M) {w : V} (hw : w ∈ Wsp K N M odd v) :
    gen K odd (.Rm a) • w ∈ Wsp K N M odd v :=
  Wsp_of_gen _ (fun _ _ h => (Lev.stepR a h).mem) hw

/-- A term `(if p then c • x else 0) • w` with `x • w` in the span. -/
theorem ite_smul_mem {p : Prop} [Decidable p] {c : K} {x : UO K odd N M} {w : V}
    (h : x • w ∈ Wsp K N M odd v) : (if p then c • x else 0) • w ∈ Wsp K N M odd v := by
  split_ifs
  · rw [smul_assoc]
    exact Submodule.smul_mem _ c h
  · rw [zero_smul]
    exact Submodule.zero_mem _

/-- Moving `x` past `y` with a bracket relation. -/
theorem smul_of_bracket {x y r : UO K odd N M} {s : K} (h : x * y - s • (y * x) = r) (w : V) :
    x • y • w = r • w + s • y • x • w := by
  rw [← mul_smul, sub_eq_iff_eq_add.mp h, add_smul, smul_assoc, mul_smul]

theorem Wsp_T (a b : Idx N M) {w : V} (hw : w ∈ Wsp K N M odd v) :
    gen K odd (.T a b) • w ∈ Wsp K N M odd v := by
  have key : ∀ j w, Lev K odd N M v j w → ∀ a b : Idx N M,
      gen K odd (.T a b) • w ∈ Wsp K N M odd v := by
    intro j w h
    induction h with
    | base x =>
      intro a b
      rw [← glToOsp_E, ← mul_smul, ← map_mul]
      exact (Lev.base _).mem
    | @stepQ c d j w h ih =>
      intro a b
      rw [smul_of_bracket (gen_T_Q (K := K) odd a b c d) w, add_smul]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact ite_smul_mem (Lev.stepQ b d h).mem
      · exact ite_smul_mem (Lev.stepQ b c h).mem
      · exact Submodule.smul_mem _ _ (Wsp_Q c d (ih a b))
    | @stepR c j w h ih =>
      intro a b
      rw [smul_of_bracket (gen_T_Rm (K := K) odd a b c) w]
      refine Submodule.add_mem _ ?_ ?_
      · exact ite_smul_mem (Lev.stepR b h).mem
      · exact Submodule.smul_mem _ _ (Wsp_Rm c (ih a b))
  exact Wsp_of_gen _ (fun j w h => key j w h a b) hw

omit [IsScalarTower K (UO K odd N M) V] in
/-- A term `(if p then x else 0) • w`. -/
theorem ite_smul_mem' {p : Prop} [Decidable p] {x : UO K odd N M} {w : V}
    (h : x • w ∈ Wsp K N M odd v) : (if p then x else 0) • w ∈ Wsp K N M odd v := by
  split_ifs
  · exact h
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem Wsp_PR (hP : ∀ c d : Idx N M, gen K odd (.P c d) • v = 0)
    (hR : ∀ c : Idx N M, gen K odd (.Rp c) • v = 0) :
    ∀ j w, Lev K odd N M v j w →
      (∀ a b : Idx N M, gen K odd (.P a b) • w ∈ Wsp K N M odd v) ∧
        (∀ a : Idx N M, gen K odd (.Rp a) • w ∈ Wsp K N M odd v) := by
  intro j w h
  induction h with
  | base x =>
    obtain ⟨h1, h2⟩ := pos_kill odd x v hP hR
    exact ⟨fun a b => by rw [h1 a b]; exact Submodule.zero_mem _,
      fun a => by rw [h2 a]; exact Submodule.zero_mem _⟩
  | @stepQ c d j w h ih =>
    constructor
    · intro a b
      rw [smul_of_bracket (gen_P_Q (K := K) odd a b c d) w, add_smul, add_smul, add_smul]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_
      · exact ite_smul_mem' (Wsp_T a d h.mem)
      · exact ite_smul_mem (Wsp_T a c h.mem)
      · exact ite_smul_mem (Wsp_T b d h.mem)
      · exact ite_smul_mem (Wsp_T b c h.mem)
      · exact Submodule.smul_mem _ _ (Wsp_Q c d (ih.1 a b))
    · intro e
      rw [smul_of_bracket (gen_Rp_Q (K := K) odd e c d) w, add_smul]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact ite_smul_mem (Lev.stepR d h).mem
      · exact ite_smul_mem (Lev.stepR c h).mem
      · exact Submodule.smul_mem _ _ (Wsp_Q c d (ih.2 e))
  | @stepR c j w h ih =>
    constructor
    · intro a b
      rw [smul_of_bracket (gen_P_Rm (K := K) odd a b c) w, add_smul]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact ite_smul_mem' (ih.2 a)
      · exact ite_smul_mem (ih.2 b)
      · exact Submodule.smul_mem _ _ (Wsp_Rm c (ih.1 a b))
    · intro e
      rw [smul_of_bracket (gen_Rp_Rm (K := K) odd e c) w]
      refine Submodule.add_mem _ ?_ ?_
      · exact ite_smul_mem (Wsp_T e c h.mem)
      · exact Submodule.smul_mem _ _ (Wsp_Rm c (ih.2 e))

/-- **Spanning.** If the positive root vectors outside `gl(N|M)` annihilate `v`, the span of the
vectors `x₁ ⋯ x_k u v` is stable under `U(osp)`. -/
theorem smul_mem_Wsp (hP : ∀ c d : Idx N M, gen K odd (.P c d) • v = 0)
    (hR : ∀ c : Idx N M, gen K odd (.Rp c) • v = 0) (x : UO K odd N M) :
    ∀ w ∈ Wsp K N M odd v, x • w ∈ Wsp K N M odd v := by
  induction x using UO_induction with
  | h0 c =>
    intro w hw
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ c hw
  | h1 g =>
    intro w hw
    cases g with
    | T a b => exact Wsp_T a b hw
    | P a b => exact Wsp_of_gen _ (fun j w h => (Wsp_PR hP hR j w h).1 a b) hw
    | Q a b => exact Wsp_Q a b hw
    | Rp a => exact Wsp_of_gen _ (fun j w h => (Wsp_PR hP hR j w h).2 a) hw
    | Rm a => exact Wsp_Rm a hw
  | hmul x y hx hy =>
    intro w hw
    rw [mul_smul]
    exact hx _ (hy w hw)
  | hadd x y hx hy =>
    intro w hw
    rw [add_smul]
    exact Submodule.add_mem _ (hx w hw) (hy w hw)

omit [IsScalarTower K (UO K odd N M) V] in
theorem mem_Wsp_self : v ∈ Wsp K N M odd v := by
  have h := (Lev.base (K := K) (odd := odd) (v := v) (1 : U K N M)).mem
  rwa [map_one, one_smul] at h

end Span

/-! ### The sum of the Cartan generators -/

variable (K N M) in
/-- The sum of the Cartan generators of `osp`. -/
def Cel (odd : Bool) : UO K odd N M := ∑ a : Idx N M, gen K odd (.T a a)

variable (K N M) in
/-- The sum of the diagonal generators of `gl(N|M)`. -/
def Cgl : U K N M := ∑ a : Idx N M, E K a a

theorem glToOsp_Cgl (odd : Bool) : glToOsp odd (Cgl K N M) = Cel K N M odd := by
  unfold Cgl Cel
  rw [map_sum]
  exact Finset.sum_congr rfl (fun a _ => glToOsp_E odd a a)

/-- `∑ E_{a,a}` is central in `U(gl(N|M))`. -/
theorem Cgl_comm (x : U K N M) : Cgl K N M * x = x * Cgl K N M := by
  induction x using U_induction with
  | h0 c => exact (Algebra.commutes c (Cgl K N M)).symm
  | h1 b c =>
    unfold Cgl
    rw [Finset.sum_mul, Finset.mul_sum]
    have e : ∀ a : Idx N M, E K a a * E K b c
        = E K b c * E K a a + ((if a = b then E K a c else 0) - (if c = a then E K b a else 0)) := by
      intro a
      rw [E_mul_E, sgn_diag_left, one_smul, one_smul]
      abel
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self, add_zero]
  | hmul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  | hadd x y hx hy => rw [mul_add, add_mul, hx, hy]

theorem sigT_self (c : Idx N M) : sigT K c c = -1 := by
  unfold sigT
  rw [ite_neg' (by omega)]

theorem Cel_mul_Q (odd : Bool) (a b : Idx N M) :
    Cel K N M odd * gen K odd (.Q a b)
      = gen K odd (.Q a b) * Cel K N M odd - (2 : K) • gen K odd (.Q a b) := by
  unfold Cel
  rw [Finset.sum_mul, Finset.mul_sum]
  simp only [gen_Tdiag_Q, Finset.sum_sub_distrib, ← Finset.sum_smul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

theorem Cel_mul_Rm (odd : Bool) (a : Idx N M) :
    Cel K N M odd * gen K odd (.Rm a)
      = gen K odd (.Rm a) * Cel K N M odd - gen K odd (.Rm a) := by
  unfold Cel
  rw [Finset.sum_mul, Finset.mul_sum]
  have e : ∀ c : Idx N M, gen K odd (.T c c) * gen K odd (.Rm a)
      = gen K odd (.Rm a) * gen K odd (.T c c) - (if c = a then gen K odd (.Rm a) else 0) := by
    intro c
    have h := gen_T_Rm (K := K) odd c c a
    rw [sgO_Tdiag, one_smul, sigT_self, sub_eq_iff_eq_add] at h
    rw [h]
    by_cases hca : c = a
    · subst hca
      simp
      abel
    · simp [hca]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

section Eigen

variable {V : Type v} [AddCommGroup V] [Module K V] {odd : Bool} [Module (UO K odd N M) V]
  [IsScalarTower K (UO K odd N M) V] {lam : Idx N M → K} {v : V}

theorem Cel_smul_of_weight {mu : Idx N M → K} {w : V} (h : HasWeightO K odd mu w) :
    Cel K N M odd • w = (∑ a, mu a) • w := by
  unfold Cel
  rw [Finset.sum_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [h a, algebraMap_smul]

theorem Cel_smul_base (hw : HasWeightO K odd lam v) (x : U K N M) :
    Cel K N M odd • glToOsp odd x • v = (∑ a, lam a) • glToOsp odd x • v := by
  rw [← glToOsp_Cgl, ← mul_smul, ← map_mul, Cgl_comm, map_mul, mul_smul, glToOsp_Cgl,
    Cel_smul_of_weight hw, smul_alg_comm]

/-- The eigenvalue of `C` on a vector of level `j`. -/
theorem Lev.eig (hw : HasWeightO K odd lam v) {j : ℕ} {w : V} (h : Lev K odd N M v j w) :
    Cel K N M odd • w = ((∑ a, lam a) - (j : K)) • w := by
  induction h with
  | base x => rw [Cel_smul_base hw, Nat.cast_zero, sub_zero]
  | @stepQ a b j w _ ih =>
    rw [← mul_smul, Cel_mul_Q, sub_smul, mul_smul, ih, smul_alg_comm, smul_assoc, ← sub_smul]
    congr 1
    push_cast
    ring
  | @stepR a j w _ ih =>
    rw [← mul_smul, Cel_mul_Rm, sub_smul, mul_smul, ih, smul_alg_comm]
    have e : (∑ a, lam a) - ((j + 1 : ℕ) : K) = (∑ a, lam a) - (j : K) - 1 := by
      push_cast
      ring
    rw [e, sub_smul _ (1 : K), one_smul]

end Eigen

/-! ### Vectors of the right eigenvalue lie in `U(gl(N|M)) v` -/

section Separate

variable {V : Type v} [AddCommGroup V] [Module K V] {odd : Bool} [Module (UO K odd N M) V]
  [IsScalarTower K (UO K odd N M) V] {lam : Idx N M → K} {v : V}

variable (V) in
/-- The action of an element of `U(osp)` as a `K`-linear endomorphism. -/
def actO (x : UO K odd N M) : Module.End K V where
  toFun z := x • z
  map_add' := smul_add x
  map_smul' c z := smul_alg_comm c x z

omit [Module K V] [IsScalarTower K (UO K odd N M) V] in
theorem Lev.zero_inv {w : V} (h : Lev K odd N M v 0 w) :
    ∃ x : U K N M, w = glToOsp odd x • v := by
  cases h with
  | base x => exact ⟨x, rfl⟩

/-- In characteristic zero, a vector of the span on which `C` acts by `∑ λ_a` lies in
`U(gl(N|M)) v`. -/
theorem mem_gl_of_Cel [CharZero K] (hw : HasWeightO K odd lam v) {w : V}
    (hw' : w ∈ Wsp K N M odd v) (hC : Cel K N M odd • w = (∑ a, lam a) • w) :
    ∃ x : U K N M, w = glToOsp odd x • v := by
  classical
  set A : Set V := {w | ∃ x : U K N M, w = glToOsp odd x • v} with hA
  set B : Set V := {w | ∃ j : ℕ, 0 < j ∧ Lev K odd N M v j w} with hB
  have hAB : Wsp K N M odd v ≤ Submodule.span K A ⊔ Submodule.span K B := by
    rw [← Submodule.span_union]
    refine Submodule.span_mono ?_
    rintro z ⟨j, hj⟩
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      exact Or.inl hj.zero_inv
    · exact Or.inr ⟨j, hpos, hj⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hAB hw')
  have hA' : ∀ z ∈ Submodule.span K A, ∃ x : U K N M, z = glToOsp odd x • v := by
    intro z hz
    refine Submodule.span_induction
      (p := fun z _ => ∃ x : U K N M, z = glToOsp odd x • v) ?_ ?_ ?_ ?_ hz
    · rintro z ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · exact ⟨0, by rw [map_zero, zero_smul]⟩
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, by rw [map_add, add_smul]⟩
    · rintro c _ _ ⟨x, rfl⟩
      exact ⟨c • x, by rw [map_smul, smul_assoc]⟩
  obtain ⟨x, hx⟩ := hA' a ha
  let f : Module.End K V := actO V (Cel K N M odd)
  have haE : a ∈ f.eigenspace (∑ a, lam a) := by
    rw [Module.End.mem_eigenspace_iff, hx]
    exact Cel_smul_base hw x
  have hbE' : b ∈ ⨆ (μ) (_ : μ ≠ ∑ a, lam a), f.eigenspace μ := by
    refine (Submodule.span_le.mpr ?_ :
      Submodule.span K B ≤ ⨆ (μ) (_ : μ ≠ ∑ a, lam a), f.eigenspace μ) hb
    rintro z ⟨j, hpos, hj⟩
    have hne : (∑ a, lam a) - (j : K) ≠ ∑ a, lam a := by
      intro e
      have e' : (j : K) = 0 := by linear_combination -e
      exact (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)) e'
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hne
      (Module.End.mem_eigenspace_iff.mpr (hj.eig hw)))
  have hbE : b ∈ f.eigenspace (∑ a, lam a) := by
    have e : b = w - a := by rw [← hab]; abel
    rw [e]
    exact Submodule.sub_mem _ (Module.End.mem_eigenspace_iff.mpr hC) haE
  have hb0 : b = 0 :=
    Submodule.disjoint_def.mp ((Module.End.eigenspaces_iSupIndep f) (∑ a, lam a)) b hbE hbE'
  exact ⟨x, by rw [← hab, hb0, add_zero, hx]⟩

end Separate

/-! ### Uniqueness -/

theorem sum_shift (lam : Idx N M → K) (p q : Idx N M) :
    ∑ a, shift lam p q a = ∑ a, lam a := by
  unfold shift
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- The Verma module of `osp` is spanned by the vectors `x₁ ⋯ x_k u v_λ⁺`. -/
theorem verma_mem_Wsp (odd : Bool) (lam : Idx N M → K) (w : VermaO odd lam) :
    w ∈ Wsp K N M odd (hwvO odd lam) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (vermaIdealO odd lam) w
  have e : (Submodule.Quotient.mk x : VermaO odd lam) = x • hwvO odd lam := by
    unfold hwvO
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [e]
  exact smul_mem_Wsp (fun c d => isPrimitiveO_hwvO odd lam (.P c d) trivial)
    (fun c => isPrimitiveO_hwvO odd lam (.Rp c) trivial) x _ mem_Wsp_self

/-- **Proposition 9, uniqueness** (characteristic zero). For `β = δ_s - ε_t` and a `β`-atypical
weight `λ`, every vector of the Verma module of `osp` of weight `λ - β` annihilated by `n⁺` is a
scalar multiple of `S_{-β} v_λ⁺`. -/
theorem unique_of_primitiveO [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) (hat : Atypical lam p q) {u : VermaO odd lam}
    (hu : IsPrimitiveO K odd N M u) (hw : HasWeightO K odd (shift lam p q) u) :
    ∃ c : K, u = c • (SO odd lam p q • hwvO odd lam) := by
  have hvP := isPrimitiveO_hwvO (K := K) odd lam
  have hvW := hasWeightO_hwvO (K := K) odd lam
  have hC : Cel K N M odd • u = (∑ a, lam a) • u := by
    rw [Cel_smul_of_weight hw, sum_shift lam p q]
  obtain ⟨x, hx⟩ := mem_gl_of_Cel hvW (verma_mem_Wsp odd lam u) hC
  have hv₀P : IsPrimitive K N M (toRes K odd (hwvO odd lam)) := isPrimitive_toRes odd hvP
  have hv₀W : HasWeight K lam (toRes K odd (hwvO odd lam)) := hasWeight_toRes odd hvW
  have hu₀ : toRes K odd u ∈ Lsp K N M (toRes K odd (hwvO odd lam)) (N + M) := by
    rw [hx, ← smul_toRes]
    exact smul_mem_Lsp hv₀P hv₀W x _ (mem_Lsp_self _ _)
  have cu : ChnV K (toRes K odd (hwvO odd lam)) p q (toRes K odd u) :=
    chnV_of_hasWeight hv₀W hu₀ (hasWeight_toRes odd hw)
  have cs : ChnV K (toRes K odd (hwvO odd lam)) p q
      (S lam p q • toRes K odd (hwvO odd lam)) :=
    chnV_of_hasWeight hv₀W (smul_mem_Lsp hv₀P hv₀W (S lam p q) _ (mem_Lsp_self _ _))
      (hasWeight_S_smul hp hq hv₀W)
  let φ : ResO odd (VermaO odd lam) →ₗ[U K N M] Model lam :=
    (PhiL odd lam).comp (resMap odd (vermaOToModel odd lam))
  have hφ : φ (toRes K odd (hwvO odd lam)) = toModel lam vac := by
    show PhiL odd lam (resMap odd (vermaOToModel odd lam) (toRes K odd (hwvO odd lam))) = _
    rw [resMap_apply, vermaOToModel_hwvO, PhiL_apply, Phi_vac]
  obtain ⟨c, hc⟩ :=
    unique_of_chain φ hφ hp hq hat hv₀P hv₀W (isPrimitive_toRes odd hu) cu cs
  refine ⟨c, (toRes K odd).injective ?_⟩
  rw [hc, smul_toRes, glToOsp_S, (toRes K odd).map_smul]

/-! ### Homomorphisms of Verma modules -/

/-- The homomorphism from the Verma module of `osp` determined by a vector of weight `μ`
annihilated by `n⁺`. -/
noncomputable def vermaLiftO {W : Type u} [AddCommGroup W] (odd : Bool)
    [Module (UO K odd N M) W] (mu : Idx N M → K) (v : W) (hv : IsPrimitiveO K odd N M v)
    (hw : HasWeightO K odd mu v) : VermaO odd mu →ₗ[UO K odd N M] W :=
  (vermaIdealO odd mu).liftQ (LinearMap.toSpanSingleton (UO K odd N M) W v) (by
    unfold vermaIdealO
    rw [Submodule.span_le]
    rintro x (⟨g, hg, rfl⟩ | ⟨a, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hv g hg
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
        sub_eq_zero]
      exact hw a)

theorem vermaLiftO_hwvO {W : Type u} [AddCommGroup W] (odd : Bool) [Module (UO K odd N M) W]
    (mu : Idx N M → K) (v : W) (hv : IsPrimitiveO K odd N M v) (hw : HasWeightO K odd mu v) :
    vermaLiftO odd mu v hv hw (hwvO odd mu) = v := by
  unfold vermaLiftO hwvO
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-- **Conjecture 8 holds for `osp` and the roots `δ_s - ε_t`** (characteristic zero):
`Hom_g(M(λ - β), M(λ))` is one-dimensional. -/
theorem hom_uniqueO [CharZero K] (odd : Bool) (lam : Idx N M → K) {p q : Idx N M}
    (hp : (p : ℕ) < N) (hq : N ≤ (q : ℕ)) (hat : Atypical lam p q) :
    ∃ f : VermaO odd (shift lam p q) →ₗ[UO K odd N M] VermaO odd lam, f ≠ 0 ∧
      ∀ g : VermaO odd (shift lam p q) →ₗ[UO K odd N M] VermaO odd lam,
        ∃ c : K, ∀ x, g x = c • f x := by
  have hsP : IsPrimitiveO K odd N M (SO odd lam p q • hwvO odd lam) :=
    isPrimitiveO_SO_smul odd hp hq hat (isPrimitiveO_hwvO odd lam) (hasWeightO_hwvO odd lam)
  have hsW : HasWeightO K odd (shift lam p q) (SO odd lam p q • hwvO odd lam) :=
    hasWeightO_SO_smul odd hp hq (hasWeightO_hwvO odd lam)
  refine ⟨vermaLiftO odd (shift lam p q) (SO odd lam p q • hwvO odd lam) hsP hsW, ?_, ?_⟩
  · intro h
    have e := vermaLiftO_hwvO odd (shift lam p q) (SO odd lam p q • hwvO odd lam) hsP hsW
    rw [h, LinearMap.zero_apply] at e
    exact SO_smul_hwvO_ne_zero' odd lam (lt_of_lt_of_le hp hq) e.symm
  · intro g
    have hgP : IsPrimitiveO K odd N M (g (hwvO odd (shift lam p q))) := by
      intro x hx
      rw [← map_smul, isPrimitiveO_hwvO odd _ x hx, map_zero]
    have hgW : HasWeightO K odd (shift lam p q) (g (hwvO odd (shift lam p q))) := by
      intro a
      rw [← map_smul, hasWeightO_hwvO odd _ a, map_smul]
    obtain ⟨c, hc⟩ := unique_of_primitiveO odd lam hp hq hat hgP hgW
    refine ⟨c, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have e : (Submodule.Quotient.mk a : VermaO odd (shift lam p q))
        = a • hwvO odd (shift lam p q) := by
      unfold hwvO
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, hc, vermaLiftO_hwvO]
    exact smul_alg_comm c a (SO odd lam p q • hwvO odd lam)

end OddSingularVector
