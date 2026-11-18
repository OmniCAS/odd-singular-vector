/-
Uniqueness of the singular vector of weight `λ - β` (the second half of Theorem 1).

Notation: `p < q` are the positions of `β`, a *chain* from `x` down to `p` is a product
`E_{x,r₁} E_{r₁,r₂} ⋯ E_{r_k,p}` with `x > r₁ > ⋯ > r_k > p`.

* By `Weight.lean` every vector of weight `λ - β` of the Verma module is a combination of chains
  from `q` down to `p` applied to `v_λ⁺` (`ChnV`).
* In the model a chain becomes a monomial `y_{x,r₁} y_{r₁,r₂} ⋯ y_{r_k,p} vac` (`Chn`,
  `ChnV.image`), and the annihilation operators read off coefficients. Hence the chains are
  linearly independent in the Verma module (`ChnV.eq_zero`). These statements are proved for any
  module with a homomorphism to the model, because they are used again for `osp`.
* For a combination `f` of chain monomials from `x` write `f = ∑_r y_{x,r} f_r`, `f_r = d_{x,r} f`.
  If `E_{a,a+1} f = 0` for `p ≤ a`, `a + 1 < x`, then `E_{a,a+1} f_r = 0` for `r ≠ a + 1` and
  `f_a = ± E_{a,a+1} f_{a+1}` (`d_rho`). So `f` is determined by `f_{x-1}`, which is a vector of the
  same kind one row lower. By induction `f` is determined by the coefficient of its longest chain
  (`Chn.eq_zero_of_extr`).

So a vector of weight `λ - β` annihilated by `n⁺` is determined by the coefficient of the longest
chain, which is `1` for `S_{-β} v_λ⁺`: this is `unique_of_primitive`. Characteristic zero is used to
separate the weights.
-/
import OddSingularVector.Model.Rep
import OddSingularVector.Weight

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {m n : ℕ}

attribute [local instance] stdParity

/-! ### Chains in the Fock space -/

/-- `Chn p x f`: `f` is a combination of the monomials `y_{x,r₁} y_{r₁,r₂} ⋯ y_{r_k,p} vac` with
`x > r₁ > ⋯ > r_k > p`. For `x = p` these are the multiples of the vacuum. -/
inductive Chn (p : Idx m n) : Idx m n → Fock K m n → Prop
  | base : Chn p p vac
  | zero (x : Idx m n) : Chn p x 0
  | add {x : Idx m n} {f g : Fock K m n} : Chn p x f → Chn p x g → Chn p x (f + g)
  | smul {x : Idx m n} (c : K) {f : Fock K m n} : Chn p x f → Chn p x (c • f)
  | cons {x r : Idx m n} {f : Fock K m n} (hr : p ≤ r) (hx : r < x) :
      Chn p r f → Chn p x (y (x, r) f)

theorem d_y_free {v v' : Var m n} {u : Fock K m n} (hu : d v u = 0) :
    d v (y v' u) = if v = v' then u else 0 := by
  rw [d_y_apply, hu, map_zero, smul_zero, zero_add]

namespace Chn

variable {p x : Idx m n} {f : Fock K m n}

/-- No variables in the rows above `x`. -/
theorem row (h : Chn p x f) : ∀ a b : Idx m n, x < a → d (a, b) f = 0 := by
  induction h with
  | base => intro a b _; exact d_vac _
  | zero x => intro a b _; exact map_zero _
  | add _ _ ih1 ih2 => intro a b ha; rw [map_add, ih1 a b ha, ih2 a b ha, add_zero]
  | smul c _ ih => intro a b ha; rw [map_smul, ih a b ha, smul_zero]
  | cons hr hx _ ih =>
    intro a b ha
    exact d_y_apply_of_ne (fun e => (ne_of_gt ha) (congrArg Prod.fst e)) (ih a b (lt_trans hx ha))

/-- Degree at most one in the variables of the row `x`. -/
theorem deg (h : Chn p x f) : ∀ c c' : Idx m n, d (x, c) (d (x, c') f) = 0 := by
  induction h with
  | base => intro c c'; rw [d_vac, map_zero]
  | zero x => intro c c'; rw [map_zero, map_zero]
  | add _ _ ih1 ih2 => intro c c'; rw [map_add, map_add, ih1 c c', ih2 c c', add_zero]
  | smul a _ ih => intro c c'; rw [map_smul, map_smul, ih c c', smul_zero]
  | cons hr hx hf _ =>
    intro c c'
    rw [d_y_free (hf.row _ _ hx)]
    split_ifs
    · exact hf.row _ _ hx
    · exact map_zero _

/-- The only variables of the row `x` are the `(x, c)` with `p ≤ c < x`. -/
theorem col (h : Chn p x f) : ∀ c : Idx m n, ¬ (p ≤ c ∧ c < x) → d (x, c) f = 0 := by
  induction h with
  | base => intro c _; exact d_vac _
  | zero x => intro c _; exact map_zero _
  | add _ _ ih1 ih2 => intro c hc; rw [map_add, ih1 c hc, ih2 c hc, add_zero]
  | smul a _ ih => intro c hc; rw [map_smul, ih c hc, smul_zero]
  | cons hr hx hf _ =>
    intro c hc
    rw [d_y_free (hf.row _ _ hx), ite_neg']
    intro e
    have e' : c = _ := congrArg Prod.snd e
    exact hc (by rw [e']; exact ⟨hr, hx⟩)

/-- The coefficient of `y (x, r)` is a combination of chains from `r`. -/
theorem extract (h : Chn p x f) : ∀ r : Idx m n, p ≤ r → r < x → Chn p r (d (x, r) f) := by
  induction h with
  | base => intro r _ _; rw [d_vac]; exact Chn.zero r
  | zero x => intro r _ _; rw [map_zero]; exact Chn.zero r
  | add _ _ ih1 ih2 => intro r hr hx; rw [map_add]; exact Chn.add (ih1 r hr hx) (ih2 r hr hx)
  | smul a _ ih => intro r hr hx; rw [map_smul]; exact Chn.smul a (ih r hr hx)
  | cons hr hx hf _ =>
    intro r' _ _
    rw [d_y_free (hf.row _ _ hx)]
    split_ifs with e
    · have e' : r' = _ := congrArg Prod.snd e
      rw [e']
      exact hf
    · exact Chn.zero r'

/-- A chain from `p` to `p` is a multiple of the vacuum. -/
theorem bottom (h : Chn p x f) : x = p → ∃ c : K, f = c • vac := by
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

/-- The decomposition along the row `x`. -/
theorem decomp (h : Chn p x f) : p < x → f = ∑ c : Idx m n, y (x, c) (d (x, c) f) := by
  induction h with
  | base => intro h; exact absurd h (lt_irrefl _)
  | zero x => intro _; simp
  | add _ _ ih1 ih2 =>
    intro hx
    simp only [map_add, Finset.sum_add_distrib]
    rw [← ih1 hx, ← ih2 hx]
  | smul a _ ih =>
    intro hx
    simp only [map_smul]
    rw [← Finset.smul_sum, ← ih hx]
  | @cons x r f hr hx hf _ =>
    intro _
    have e : ∀ c : Idx m n,
        y (x, c) (d (x, c) (y (x, r) f)) = if c = r then y (x, r) f else 0 := by
      intro c
      rw [d_y_free (hf.row _ _ hx)]
      by_cases hc : c = r
      · rw [hc, ite_pos' rfl, ite_pos' rfl]
      · rw [ite_neg' (fun e => hc (congrArg Prod.snd e)), ite_neg' hc, map_zero]
    simp [e]

end Chn

/-! ### The raising operators on vectors without variables in the higher rows -/

/-- On a vector without variables in the rows `≥ k₀`, the operators of the later stages agree with
those of the stage `k₀`. -/
theorem Rst_free (lam : Idx m n → K) {a b : Idx m n} {k₀ : ℕ} (ha : (a : ℕ) < k₀)
    (hb : (b : ℕ) < k₀) {f : Fock K m n}
    (hf : ∀ a' b' : Idx m n, k₀ ≤ (a' : ℕ) → d (a', b') f = 0) :
    ∀ k, k₀ ≤ k → k ≤ m + n → Rst lam k a b f = Rst lam k₀ a b f := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; rfl
  | succ k hk ih =>
    intro hk'
    have h : k < m + n := by omega
    have e : Rst lam (k + 1) = step lam ⟨k, h⟩ (Rst lam k) := by simp [Rst, h]
    rw [e, step_ground_LL (lam := lam) (r := Rst lam k) (κ := ⟨k, h⟩)
      (Fin.lt_def.mpr (by omega : (a : ℕ) < k)) (Fin.lt_def.mpr (by omega : (b : ℕ) < k))
      (fun c _ => hf ⟨k, h⟩ c hk), ih (by omega)]

/-- `E_{a,b}` with `a, b < x` on a vector without variables in the rows `≥ x`. -/
theorem rho_free' (lam : Idx m n → K) {a b x : Idx m n} (ha : a < x) (hb : b < x)
    {f : Fock K m n} (hf : ∀ a' b' : Idx m n, x ≤ a' → d (a', b') f = 0) :
    rho lam a b f = Rst lam (x : ℕ) a b f :=
  Rst_free lam (Fin.lt_def.mp ha) (Fin.lt_def.mp hb) (fun a' b' h => hf a' b' (Fin.le_def.mpr h))
    (m + n) (le_of_lt x.isLt) le_rfl

/-- `E_{a,b}` with `a, b < x` on a vector without variables in the rows above `x`. -/
theorem rho_free (lam : Idx m n → K) {a b x : Idx m n} (ha : a < x) (hb : b < x)
    {f : Fock K m n} (hf : ∀ a' b' : Idx m n, x < a' → d (a', b') f = 0) :
    rho lam a b f
      = Rst lam (x : ℕ) a b f - sg K (pv (a, b)) (pv (x, a)) • y (x, b) (d (x, a) f) := by
  have h1 : rho lam a b f = Rst lam ((x : ℕ) + 1) a b f :=
    Rst_free lam (k₀ := (x : ℕ) + 1) (by rw [Fin.lt_def] at ha; omega)
      (by rw [Fin.lt_def] at hb; omega)
      (fun a' b' h => hf a' b' (Fin.lt_def.mpr h)) (m + n) x.isLt le_rfl
  have e : Rst lam ((x : ℕ) + 1) = step lam x (Rst lam x) := by simp [Rst, x.isLt]
  rw [h1, e, step_LL (lam := lam) (r := Rst lam x) ha hb]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply]

/-- The coefficient of `y (x, r)` in `E_{a,b} f`, for a vector `f` without variables above the row
`x` and of degree at most one in the row `x`. -/
theorem d_rho (lam : Idx m n → K) {a b x r : Idx m n} (ha : a < x) (hb : b < x)
    {f : Fock K m n} (hrow : ∀ a' b' : Idx m n, x < a' → d (a', b') f = 0)
    (hdeg : ∀ c c' : Idx m n, d (x, c) (d (x, c') f) = 0) :
    d (x, r) (rho lam a b f)
      = sg K (pv (a, b)) (pv (x, r)) • rho lam a b (d (x, r) f)
        - sg K (pv (a, b)) (pv (x, a)) • (if r = b then d (x, a) f else 0) := by
  have hloc := (stageHyp_Rst lam (x : ℕ) (le_of_lt x.isLt)).locd a b (Fin.lt_def.mp ha)
    (Fin.lt_def.mp hb) (x, r) le_rfl
  have e1 : d (x, r) (Rst lam (x : ℕ) a b f)
      = sg K (pv (a, b)) (pv (x, r)) • Rst lam (x : ℕ) a b (d (x, r) f) := by
    have e : Rst lam (x : ℕ) a b * d (x, r)
        = sg K (pv (a, b)) (pv (x, r)) • (d (x, r) * Rst lam (x : ℕ) a b) := sub_eq_zero.mp hloc
    have e' := congrArg (fun T : Op K m n => T f) e
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at e'
    rw [e', smul_smul, sg_mul_self, one_smul]
  have e2 : rho lam a b (d (x, r) f) = Rst lam (x : ℕ) a b (d (x, r) f) := by
    refine rho_free' lam ha hb (fun a' b' h => ?_)
    rcases eq_or_lt_of_le h with e | h'
    · rw [← e]
      exact hdeg b' r
    · have e := congrArg (fun T : Op K m n => T f) (d_mul_d (K := K) (a', b') (x, r))
      simp only [Module.End.mul_apply, LinearMap.smul_apply] at e
      rw [e, hrow a' b' h', map_zero, smul_zero]
  have hi : (if (x, r) = (x, b) then d (x, a) f else 0) = (if r = b then d (x, a) f else 0) := by
    by_cases h : r = b
    · rw [h, ite_pos' rfl, ite_pos' rfl]
    · rw [ite_neg' h, ite_neg' (fun e => h (congrArg Prod.snd e))]
  rw [rho_free lam ha hb hrow, map_sub, map_smul, e1, e2, d_y_apply, hdeg r a, map_zero, smul_zero,
    zero_add, hi]

/-! ### A combination of chains is determined by the coefficient of the longest chain -/

/-- If the coefficient of the top variable `y (x, x - 1)` vanishes, so does the vector. -/
theorem Chn.eq_zero_of_top {lam : Idx m n → K} {p x : Idx m n} {f : Fock K m n} (h : Chn p x f)
    (hpx : p < x)
    (hk : ∀ a b : Idx m n, p ≤ a → (b : ℕ) = a + 1 → b < x → rho lam a b f = 0)
    {t : Idx m n} (ht : (x : ℕ) = t + 1) (htop : d (x, t) f = 0) : f = 0 := by
  have hall : ∀ j : ℕ, ∀ c : Idx m n, (c : ℕ) + j = t → p ≤ c → d (x, c) f = 0 := by
    intro j
    induction j with
    | zero =>
      intro c hc _
      have e : c = t := Fin.ext (by omega)
      rw [e]
      exact htop
    | succ j ih =>
      intro c hc hpc
      have hlt : (c : ℕ) + 1 < m + n := by have := t.isLt; omega
      obtain ⟨b, hb⟩ : ∃ b : Idx m n, (b : ℕ) = c + 1 := ⟨⟨_, hlt⟩, rfl⟩
      have hbx : b < x := by rw [Fin.lt_def]; omega
      have hcx : c < x := by rw [Fin.lt_def]; omega
      have h0 : d (x, b) f = 0 :=
        ih b (by omega) (le_trans hpc (by rw [Fin.le_def]; omega))
      have key := d_rho lam (r := b) hcx hbx h.row h.deg
      rw [hk c b hpc hb hbx, map_zero, h0, map_zero, smul_zero, ite_pos' rfl, zero_sub] at key
      have key' := congrArg (fun w : Fock K m n => sg K (pv (c, b)) (pv (x, c)) • w) key
      simp only [smul_zero, smul_neg, smul_smul, sg_mul_self, one_smul] at key'
      exact neg_eq_zero.mp key'.symm
  rw [h.decomp hpx]
  refine Finset.sum_eq_zero (fun c _ => ?_)
  by_cases hc : p ≤ c ∧ c < x
  · rw [hall ((t : ℕ) - c) c (by have := Fin.lt_def.mp hc.2; omega) hc.1, map_zero]
  · rw [h.col c hc, map_zero]

/-- **The space of the combinations of chains annihilated by the `E_{a,a+1}`, `p ≤ a`, `a + 1 < x`,
is at most one-dimensional**: such a vector vanishes when the coefficient of its longest chain
does. -/
theorem Chn.eq_zero_of_extr (lam : Idx m n → K) (p : Idx m n) :
    ∀ (k : ℕ) (x : Idx m n) (f : Fock K m n), (x : ℕ) = p + k + 1 → Chn p x f →
      (∀ a b : Idx m n, p ≤ a → (b : ℕ) = a + 1 → b < x → rho lam a b f = 0) →
      extr p k x f = 0 → f = 0 := by
  intro k
  induction k with
  | zero =>
    intro x f hx h hk he
    exact h.eq_zero_of_top (by rw [Fin.lt_def]; omega) hk (t := p) (by omega) he
  | succ k ih =>
    intro x f hx h hk he
    have hlt : (p : ℕ) + k + 1 < m + n := by have := x.isLt; omega
    obtain ⟨r, hr⟩ : ∃ r : Idx m n, (r : ℕ) = p + k + 1 := ⟨⟨_, hlt⟩, rfl⟩
    have er : posOr p ((p : ℕ) + k + 1) = r := posOr_eq r hr
    have hrx : r < x := by rw [Fin.lt_def]; omega
    have hpr : p ≤ r := by rw [Fin.le_def]; omega
    have h' : Chn p r (d (x, r) f) := h.extract r hpr hrx
    have hk' : ∀ a b : Idx m n, p ≤ a → (b : ℕ) = a + 1 → b < r →
        rho lam a b (d (x, r) f) = 0 := by
      intro a b hpa hb hbr
      have hbx : b < x := lt_trans hbr hrx
      have hax : a < x := by rw [Fin.lt_def] at hbx ⊢; omega
      have key := d_rho lam (r := r) hax hbx h.row h.deg
      rw [hk a b hpa hb hbx, map_zero, ite_neg' (ne_of_gt hbr), smul_zero, sub_zero] at key
      have key' := congrArg (fun w : Fock K m n => sg K (pv (a, b)) (pv (x, r)) • w) key
      simp only [smul_zero, smul_smul, sg_mul_self, one_smul] at key'
      exact key'.symm
    have he' : extr p k r (d (x, r) f) = 0 := by
      have e := he
      simp only [extr, er, Module.End.mul_apply] at e
      exact e
    have h0 := ih r (d (x, r) f) hr h' hk' he'
    exact h.eq_zero_of_top (by rw [Fin.lt_def]; omega) hk (t := r) (by omega) h0

/-- The coefficient of the longest chain is a multiple of the vacuum. -/
theorem Chn.extr_eq (p : Idx m n) :
    ∀ (k : ℕ) (x : Idx m n) (f : Fock K m n), (x : ℕ) = p + k + 1 → Chn p x f →
      ∃ c : K, extr p k x f = c • vac := by
  intro k
  induction k with
  | zero =>
    intro x f hx h
    exact (h.extract p le_rfl (by rw [Fin.lt_def]; omega)).bottom rfl
  | succ k ih =>
    intro x f hx h
    have hlt : (p : ℕ) + k + 1 < m + n := by have := x.isLt; omega
    obtain ⟨r, hr⟩ : ∃ r : Idx m n, (r : ℕ) = p + k + 1 := ⟨⟨_, hlt⟩, rfl⟩
    have er : posOr p ((p : ℕ) + k + 1) = r := posOr_eq r hr
    obtain ⟨c, hc⟩ := ih r (d (x, r) f) hr
      (h.extract r (by rw [Fin.le_def]; omega) (by rw [Fin.lt_def]; omega))
    refine ⟨c, ?_⟩
    simp only [extr, er, Module.End.mul_apply]
    exact hc

/-! ### Chains in a module that maps to the model

The statements of this section are about a `U(gl(m|n))`-module `V₀` with a vector `v₀` and a
homomorphism `φ : V₀ → Model lam` sending `v₀` to the vacuum. For the Verma module this is
`vermaToModel`; the same statements are used for the Verma module of `osp`, regarded as a module
over `U(gl(N|M))`. -/

section General

variable {V₀ : Type*} [AddCommGroup V₀] [Module (U K m n) V₀] [Module K V₀]
  [IsScalarTower K (U K m n) V₀] {lam : Idx m n → K}

/-- Scalars of `K` through a homomorphism to the model. -/
theorem map_smul_field (φ : V₀ →ₗ[U K m n] Model lam) (c : K) (z : V₀) :
    φ (c • z) = c • φ z := by
  rw [← algebraMap_smul (U K m n) c z, map_smul, algebraMap_smul]

/-- The image in the model of a combination of chains. -/
theorem ChnV.image (φ : V₀ →ₗ[U K m n] Model lam) {v₀ : V₀} (hφ : φ v₀ = toModel lam vac)
    {p x : Idx m n} {z : V₀} (h : ChnV K v₀ p x z) :
    ∃ f : Fock K m n, Chn p x f ∧ φ z = toModel lam f := by
  induction h with
  | base => exact ⟨vac, Chn.base, hφ⟩
  | zero x => exact ⟨0, Chn.zero x, by rw [map_zero, map_zero]⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨f1, h1, e1⟩ := ih1
    obtain ⟨f2, h2, e2⟩ := ih2
    exact ⟨f1 + f2, Chn.add h1 h2, by rw [map_add, map_add, e1, e2]⟩
  | smul c _ ih =>
    obtain ⟨f, h, e⟩ := ih
    exact ⟨c • f, Chn.smul c h, by rw [map_smul_field, e, map_smul]⟩
  | @cons x r z hr hx _ ih =>
    obtain ⟨f, h, e⟩ := ih
    refine ⟨y (x, r) f, Chn.cons hr hx h, ?_⟩
    rw [map_smul, e]
    exact E_smul_toModel_low lam hx (fun x' hx' => h.row x' _ (lt_trans hx hx'))

/-- **The chains are linearly independent**: a combination of chains whose image in the model
vanishes is zero. -/
theorem ChnV.eq_zero (φ : V₀ →ₗ[U K m n] Model lam) {v₀ : V₀} (hφ : φ v₀ = toModel lam vac)
    (p : Idx m n) :
    ∀ (d' : ℕ) (x : Idx m n), (x : ℕ) = p + d' → ∀ z : V₀,
      ChnV K v₀ p x z → φ z = 0 → z = 0 := by
  intro d'
  induction d' using Nat.strong_induction_on with
  | _ d' ih =>
    intro x hx z h hz
    rcases Nat.eq_zero_or_pos d' with hd | hd
    · have hxp : x = p := Fin.ext (by omega)
      obtain ⟨c, hc⟩ := h.bottom hxp
      rw [hc, map_smul_field, hφ, ← map_smul] at hz
      have hc0 : c • (vac : Fock K m n) = 0 :=
        (toModel lam).injective (hz.trans (map_zero _).symm)
      have hc' : c = 0 := by
        by_contra hne
        exact vac_ne_zero ((smul_eq_zero.mp hc0).resolve_left hne)
      rw [hc, hc', zero_smul]
    · have hpx : p < x := by rw [Fin.lt_def]; omega
      obtain ⟨zr, hzr, e⟩ := h.decomp hpx
      obtain ⟨fr, e1⟩ : ∃ fr : Idx m n → Fock K m n,
          ∀ r, φ (zr r) = toModel lam (fr r) :=
        ⟨fun r => (toModel lam).symm (φ (zr r)),
          fun r => ((toModel lam).apply_symm_apply _).symm⟩
      have c1 : ∀ r, p ≤ r → r < x → Chn p r (fr r) := by
        intro r hr hrx
        obtain ⟨f, hf, ef⟩ := (hzr r hr hrx).image φ hφ
        have e' : fr r = f := (toModel lam).injective ((e1 r).symm.trans ef)
        rw [e']
        exact hf
      have hz' : φ z = toModel lam (∑ r ∈ Finset.Ico p x, y (x, r) (fr r)) := by
        rw [e, map_sum, map_sum]
        refine Finset.sum_congr rfl (fun r hr => ?_)
        obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
        rw [map_smul, e1 r]
        exact E_smul_toModel_low lam hr2
          (fun x' hx' => (c1 r hr1 hr2).row x' _ (lt_trans hr2 hx'))
      have hF : ∑ r ∈ Finset.Ico p x, y (x, r) (fr r) = 0 :=
        (toModel lam).injective ((hz'.symm.trans hz).trans (map_zero _).symm)
      have hzero : ∀ r, p ≤ r → r < x → zr r = 0 := by
        intro r₁ hr1 hr2
        have h1 : d (x, r₁) (∑ r ∈ Finset.Ico p x, y (x, r) (fr r)) = 0 := by
          rw [hF, map_zero]
        rw [map_sum, Finset.sum_eq_single r₁] at h1
        · rw [d_y_free ((c1 r₁ hr1 hr2).row _ _ hr2), ite_pos' rfl] at h1
          refine ih ((r₁ : ℕ) - p) (by rw [Fin.lt_def] at hr2; omega) r₁
            (by rw [Fin.le_def] at hr1; omega) (zr r₁) (hzr r₁ hr1 hr2) ?_
          rw [e1, h1, map_zero]
        · intro b hb hne
          obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.mp hb
          rw [d_y_free ((c1 b hb1 hb2).row _ _ hb2), ite_neg']
          exact fun e => hne (congrArg Prod.snd e).symm
        · intro h'
          exact absurd (Finset.mem_Ico.mpr ⟨hr1, hr2⟩) h'
      rw [e]
      refine Finset.sum_eq_zero (fun r hr => ?_)
      obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
      rw [hzero r hr1 hr2, smul_zero]

/-- **Uniqueness among the combinations of chains.** Let `v₀` have weight `λ` and be annihilated by
`n⁺`, and let `λ` be `β`-atypical. A combination of chains from `q` down to `p` that is annihilated
by `n⁺` is a scalar multiple of `S_{-β} v₀`. -/
theorem unique_of_chain (φ : V₀ →ₗ[U K m n] Model lam) {v₀ : V₀} (hφ : φ v₀ = toModel lam vac)
    {p q : Idx m n} (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ)) (hat : Atypical lam p q)
    (hv : IsPrimitive K m n v₀) (hw : HasWeight K lam v₀) {u : V₀} (hu : IsPrimitive K m n u)
    (cu : ChnV K v₀ p q u) (cs : ChnV K v₀ p q (S lam p q • v₀)) :
    ∃ c : K, u = c • (S lam p q • v₀) := by
  have hpq : (p : ℕ) < q := by omega
  obtain ⟨k, hqk⟩ : ∃ k : ℕ, (q : ℕ) = p + k + 1 := ⟨(q : ℕ) - p - 1, by omega⟩
  have hk' : (q : ℕ) - p - 1 = k := by omega
  have hsP : IsPrimitive K m n (S lam p q • v₀) := isPrimitive_S_smul hp hq hat hv hw
  obtain ⟨fu, hfu, eu⟩ := cu.image φ hφ
  obtain ⟨fs, hfs, es⟩ := cs.image φ hφ
  -- the image of `S v₀` is the vector of `Rep.lean`, whose longest chain has coefficient `1`
  have es' : fs = fvec lam p q k q := by
    apply (toModel lam).injective
    rw [← es, map_smul, hφ, S_smul_eq_hvec hpq, hk', hvec_eq_fvec lam p q k q (by omega)]
  have hex : extr p k q fs = vac := by
    rw [es']
    exact extr_fvec lam p q k q (by omega)
  obtain ⟨c, hc⟩ := Chn.extr_eq p k q fu hqk hfu
  have kill : ∀ {z : V₀} {f : Fock K m n}, IsPrimitive K m n z →
      φ z = toModel lam f → ∀ a b : Idx m n, a < b → rho lam a b f = 0 := by
    intro z f hz e a b hab
    apply (toModel lam).injective
    rw [map_zero, ← E_smul_toModel, ← e, ← map_smul, hz a b hab, map_zero]
  have h0 : fu - c • fs = 0 := by
    refine Chn.eq_zero_of_extr lam p k q _ hqk ?_ ?_ ?_
    · have h := Chn.add hfu (Chn.smul (-c) hfs)
      rwa [neg_smul, ← sub_eq_add_neg] at h
    · intro a b _ hb _
      have hab : a < b := by rw [Fin.lt_def]; omega
      rw [map_sub, map_smul, kill hu eu a b hab, kill hsP es a b hab, smul_zero, sub_zero]
    · rw [map_sub, map_smul, hc, hex, sub_self]
  refine ⟨c, ?_⟩
  have hz : φ (u - c • (S lam p q • v₀)) = 0 := by
    rw [map_sub, map_smul_field, eu, es, ← map_smul, ← map_sub, h0, map_zero]
  have cz : ChnV K v₀ p q (u - c • (S lam p q • v₀)) := by
    have h := ChnV.add cu (ChnV.smul (-c) cs)
    rwa [neg_smul, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp (ChnV.eq_zero φ hφ p ((q : ℕ) - p) q (by omega) _ cz hz)

end General

/-! ### Uniqueness in the Verma module -/

/-- **Theorem 1, uniqueness** (characteristic zero). For a `β`-atypical weight `λ`, every vector
of `M(λ)` of weight `λ - β` annihilated by `n⁺` is a scalar multiple of `S_{-β} v_λ⁺`. -/
theorem unique_of_primitive [CharZero K] (lam : Idx m n → K) {p q : Idx m n} (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (hat : Atypical lam p q) {u : Verma lam} (hu : IsPrimitive K m n u)
    (hw : HasWeight K (shift lam p q) u) : ∃ c : K, u = c • (S lam p q • hwv lam) :=
  unique_of_chain (vermaToModel lam) (vermaToModel_hwv lam) hp hq hat (isPrimitive_hwv lam)
    (hasWeight_hwv lam) hu
    (chnV_of_hasWeight (hasWeight_hwv lam) (verma_mem_Lsp lam u) hw)
    (chnV_of_hasWeight (hasWeight_hwv lam) (verma_mem_Lsp lam _)
      (hasWeight_S_smul hp hq (hasWeight_hwv lam)))

/-! ### Homomorphisms of Verma modules -/

/-- The homomorphism `M(μ) → N` sending the highest weight vector to a given vector `v` of weight
`μ` annihilated by `n⁺` (the universal property of the Verma module). -/
noncomputable def vermaLift {N : Type u} [AddCommGroup N] [Module (U K m n) N] (mu : Idx m n → K)
    (v : N) (hv : IsPrimitive K m n v) (hw : HasWeight K mu v) : Verma mu →ₗ[U K m n] N :=
  (vermaIdeal mu).liftQ (LinearMap.toSpanSingleton (U K m n) N v) (by
    unfold vermaIdeal
    rw [Submodule.span_le]
    rintro x (⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hv i j hij
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
        sub_eq_zero]
      exact hw i)

theorem vermaLift_hwv {N : Type u} [AddCommGroup N] [Module (U K m n) N] (mu : Idx m n → K)
    (v : N) (hv : IsPrimitive K m n v) (hw : HasWeight K mu v) :
    vermaLift mu v hv hw (hwv mu) = v := by
  unfold vermaLift hwv
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-- **`Hom_g(M(λ - β), M(λ))` is one-dimensional** (characteristic zero): for a `β`-atypical
weight `λ` there is a non-zero homomorphism `M(λ - β) → M(λ)`, and every homomorphism is a scalar
multiple of it. -/
theorem hom_unique [CharZero K] (lam : Idx m n → K) {p q : Idx m n} (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (hat : Atypical lam p q) :
    ∃ f : Verma (shift lam p q) →ₗ[U K m n] Verma lam, f ≠ 0 ∧
      ∀ g : Verma (shift lam p q) →ₗ[U K m n] Verma lam, ∃ c : K, ∀ x, g x = c • f x := by
  have hsP : IsPrimitive K m n (S lam p q • hwv lam) :=
    isPrimitive_S_smul hp hq hat (isPrimitive_hwv lam) (hasWeight_hwv lam)
  have hsW : HasWeight K (shift lam p q) (S lam p q • hwv lam) :=
    hasWeight_S_smul hp hq (hasWeight_hwv lam)
  refine ⟨vermaLift (shift lam p q) (S lam p q • hwv lam) hsP hsW, ?_, ?_⟩
  · intro h
    have e := vermaLift_hwv (shift lam p q) (S lam p q • hwv lam) hsP hsW
    rw [h, LinearMap.zero_apply] at e
    exact S_smul_hwv_ne_zero' lam (lt_of_lt_of_le hp hq) e.symm
  · intro g
    have hgP : IsPrimitive K m n (g (hwv (shift lam p q))) := by
      intro i j hij
      rw [← map_smul, isPrimitive_hwv _ i j hij, map_zero]
    have hgW : HasWeight K (shift lam p q) (g (hwv (shift lam p q))) := by
      intro i
      rw [← map_smul, hasWeight_hwv _ i, map_smul]
    obtain ⟨c, hc⟩ := unique_of_primitive lam hp hq hat hgP hgW
    refine ⟨c, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have e : (Submodule.Quotient.mk a : Verma (shift lam p q)) = a • hwv (shift lam p q) := by
      unfold hwv
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, hc, vermaLift_hwv, smul_comm']

end OddSingularVector
