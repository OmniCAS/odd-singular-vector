/-
The restriction `Phi` intertwines the generators `T a b` of `osp` with the model of `gl(N|M)`.

Stage by stage:

* for the stages `k ≤ N + M` the operators of the two models correspond (`Phi_Rst_block`), because
  they are given by the same formulas in the creation and annihilation operators of the block;
* at the later stages the operators `E_{a,b}` of the block only gain terms that begin with a creation
  operator outside the block, which `Phi` kills; and `Phi ∘ E_{x,c} = 0` when the row `x` is outside
  the block (`Phi_Rst_out`). The second statement uses that the highest weight of the model of
  `gl(V)` vanishes outside the block.

Hence `Phi (T a b u) = rho lam a b (Phi u)` (`Phi_T`): the matrix of `T a b` is `E_{(0,a),(0,b)}`
plus a multiple of a matrix unit whose row is outside the block.
-/
import OddSingularVector.OSP.Restrict

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

attribute [local instance] stdParity

theorem uV_lt_uV {a b : Idx N M} : (uV a : Idx (DV N M) 0) < uV b ↔ a < b := by
  rw [Fin.lt_def, Fin.lt_def, uV_val, uV_val]

/-- Sums over the positions below a position of the block. -/
theorem sum_Iio_uV {A : Type*} [AddCommMonoid A] (κ : Idx N M) (f : Idx (DV N M) 0 → A) :
    ∑ c ∈ Iio (uV κ), f c = ∑ c ∈ Iio κ, f (uV c) := by
  have e : Iio (uV κ : Idx (DV N M) 0) = (Iio κ).map ⟨uV, uV_injective⟩ := by
    ext x
    simp only [mem_Iio, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      have hx' : (x : ℕ) < κ := by rw [Fin.lt_def, uV_val] at hx; exact hx
      refine ⟨⟨x, lt_trans hx' κ.isLt⟩, Fin.lt_def.mpr hx', Fin.ext rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact uV_lt_uV.mpr hc
  rw [e, sum_map]
  rfl

theorem LamV_uV (lam : Idx N M → K) (a : Idx N M) : LamV lam (uV a) = lam a := LamV_false lam a

theorem pv_uV (a b : Idx N M) : pv ((uV a, uV b) : Var (DV N M) 0) = pv ((a, b) : Var N M) :=
  pv_vV (a, b)

/-- The stages of the block: the two models correspond. -/
theorem Phi_Rst_block (lam : Idx N M → K) : ∀ k, k ≤ N + M → ∀ a b : Idx N M, (a : ℕ) < k →
    (b : ℕ) < k → ∀ u : Fock K (DV N M) 0,
      Phi (Rst (LamV lam) k (uV a) (uV b) u) = Rst lam k a b (Phi u) := by
  intro k
  induction k with
  | zero =>
    intro _ a _ ha
    exact absurd ha (Nat.not_lt_zero _)
  | succ k ih =>
    intro hk a b ha hb u
    have h : k < N + M := by omega
    have hV : k < DV N M + 0 := by simp only [DV]; omega
    obtain ⟨κ, hκ⟩ : ∃ κ : Idx N M, (κ : ℕ) = k := ⟨⟨k, h⟩, rfl⟩
    have e1 : Rst lam (k + 1) = step lam κ (Rst lam k) := by
      have : (⟨k, h⟩ : Idx N M) = κ := Fin.ext hκ.symm
      simp [Rst, h, this]
    have e2 : Rst (LamV lam) (k + 1) = step (LamV lam) (uV κ) (Rst (LamV lam) k) := by
      have : (⟨k, hV⟩ : Idx (DV N M) 0) = uV κ := Fin.ext (by rw [uV_val, hκ])
      simp [Rst, hV, this]
    have IH : ∀ a b : Idx N M, a < κ → b < κ → ∀ u : Fock K (DV N M) 0,
        Phi (Rst (LamV lam) k (uV a) (uV b) u) = Rst lam k a b (Phi u) :=
      fun a b ha hb u => ih (by omega) a b (by rw [Fin.lt_def] at ha; omega)
        (by rw [Fin.lt_def] at hb; omega) u
    -- the operators `E_{a,b}` with `a, b < κ`
    have hLL : ∀ a b : Idx N M, a < κ → b < κ → ∀ u : Fock K (DV N M) 0,
        Phi (step (LamV lam) (uV κ) (Rst (LamV lam) k) (uV a) (uV b) u)
          = step lam κ (Rst lam k) a b (Phi u) := by
      intro a b ha hb u
      rw [step_LL (lam := LamV lam) (r := Rst (LamV lam) k) (uV_lt_uV.mpr ha) (uV_lt_uV.mpr hb),
        step_LL (lam := lam) (r := Rst lam k) ha hb]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sub,
        map_smul]
      rw [IH a b ha hb, pv_uV, pv_uV]
      have e3 := Phi_y (K := K) (κ, b) (d ((uV κ, uV a) : Var (DV N M) 0) u)
      have e4 := Phi_d (K := K) (κ, a) u
      rw [show vV ((κ, b) : Var N M) = (uV κ, uV b) from rfl] at e3
      rw [show vV ((κ, a) : Var N M) = (uV κ, uV a) from rfl] at e4
      rw [e3, e4]
    rw [e1, e2]
    by_cases haκ : a < κ
    · by_cases hbκ : b < κ
      · exact hLL a b haκ hbκ u
      · have hbe : b = κ := Fin.ext (by rw [Fin.lt_def] at hbκ; omega)
        subst hbe
        rw [step_col (lam := LamV lam) (r := Rst (LamV lam) k) (uV_lt_uV.mpr haκ),
          step_col (lam := lam) (r := Rst lam k) haκ]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
          Module.End.mul_apply, map_sub, map_smul, map_sum]
        rw [sum_Iio_uV, pv_uV, LamV_uV]
        have e4 := Phi_d (K := K) (b, a) u
        rw [show vV ((b, a) : Var N M) = (uV b, uV a) from rfl] at e4
        rw [e4]
        congr 1
        refine Finset.sum_congr rfl (fun c hc => ?_)
        have e5 := Phi_d (K := K) (b, c) u
        rw [show vV ((b, c) : Var N M) = (uV b, uV c) from rfl] at e5
        rw [hLL a c haκ (mem_Iio.mp hc), e5]
    · have hae : a = κ := Fin.ext (by rw [Fin.lt_def] at haκ; omega)
      subst hae
      by_cases hbκ : b < a
      · rw [step_row (lam := LamV lam) (r := Rst (LamV lam) k) (uV_lt_uV.mpr hbκ),
          step_row (lam := lam) (r := Rst lam k) hbκ]
        exact Phi_y (K := K) (a, b) u
      · have hbe : b = a := Fin.ext (by rw [Fin.lt_def] at hbκ; omega)
        subst hbe
        rw [step_diag (lam := LamV lam) (r := Rst (LamV lam) k),
          step_diag (lam := lam) (r := Rst lam k)]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
          Module.End.mul_apply, Module.End.one_apply, map_add, map_smul, map_sum]
        rw [sum_Iio_uV, LamV_uV]
        congr 1
        refine Finset.sum_congr rfl (fun c _ => ?_)
        have e3 := Phi_y (K := K) (b, c) (d ((uV b, uV c) : Var (DV N M) 0) u)
        have e4 := Phi_d (K := K) (b, c) u
        rw [show vV ((b, c) : Var N M) = (uV b, uV c) from rfl] at e3 e4
        rw [e3, e4]

theorem LamV_out (lam : Idx N M → K) {κ : Idx (DV N M) 0} (h : N + M ≤ (κ : ℕ)) :
    LamV lam κ = 0 := by
  unfold LamV
  split_ifs with h'
  · omega
  · rfl

theorem not_inB_of_row {κ : Idx (DV N M) 0} (h : N + M ≤ (κ : ℕ)) (c : Idx (DV N M) 0) :
    ¬ InB (N := N) (M := M) (κ, c) := fun hin => by
  have := hin.1
  simp only at this
  omega

/-- The stages after the block: the operators of the block change by terms killed by `Phi`, and
`Phi ∘ E_{x,c} = 0` when the row `x` is outside the block. -/
theorem Phi_Rst_out (lam : Idx N M → K) : ∀ k, N + M ≤ k → k ≤ DV N M + 0 →
    (∀ (a b : Idx N M) (u : Fock K (DV N M) 0),
        Phi (Rst (LamV lam) k (uV a) (uV b) u) = Phi (Rst (LamV lam) (N + M) (uV a) (uV b) u)) ∧
      (∀ (x c : Idx (DV N M) 0), N + M ≤ (x : ℕ) → (x : ℕ) < k → (c : ℕ) < k →
        ∀ u : Fock K (DV N M) 0, Phi (K := K) (N := N) (M := M) (Rst (LamV lam) k x c u) = 0) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    exact ⟨fun _ _ _ => rfl, fun x _ hx hx' _ _ => absurd hx' (by omega)⟩
  | succ k hk ih =>
    intro hk'
    have hV : k < DV N M + 0 := by omega
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨κ, hκ⟩ : ∃ κ : Idx (DV N M) 0, (κ : ℕ) = k := ⟨⟨k, hV⟩, rfl⟩
    have hκo : N + M ≤ (κ : ℕ) := by omega
    have e : Rst (LamV lam) (k + 1) = step (LamV lam) κ (Rst (LamV lam) k) := by
      have : (⟨k, hV⟩ : Idx (DV N M) 0) = κ := Fin.ext hκ.symm
      simp [Rst, hV, this]
    have hy : ∀ (c : Idx (DV N M) 0) (u : Fock K (DV N M) 0),
        Phi (K := K) (N := N) (M := M) (y (κ, c) u) = 0 :=
      fun c u => Phi_y_out (κ, c) (not_inB_of_row hκo c) u
    -- the operators `E_{x,c}` with `x, c < κ` and `x` outside the block
    have hLL : ∀ (x c : Idx (DV N M) 0), N + M ≤ (x : ℕ) → x < κ → c < κ →
        ∀ u : Fock K (DV N M) 0,
          Phi (K := K) (N := N) (M := M) (step (LamV lam) κ (Rst (LamV lam) k) x c u) = 0 := by
      intro x c hx hxκ hcκ u
      rw [step_LL (lam := LamV lam) (r := Rst (LamV lam) k) hxκ hcκ]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sub,
        map_smul]
      rw [ih2 x c hx (by rw [Fin.lt_def] at hxκ; omega) (by rw [Fin.lt_def] at hcκ; omega) u, hy,
        smul_zero, sub_zero]
    rw [e]
    constructor
    · intro a b u
      have ha : (uV a : Idx (DV N M) 0) < κ := by rw [Fin.lt_def, uV_val]; have := a.isLt; omega
      have hb : (uV b : Idx (DV N M) 0) < κ := by rw [Fin.lt_def, uV_val]; have := b.isLt; omega
      rw [step_LL (lam := LamV lam) (r := Rst (LamV lam) k) ha hb]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sub,
        map_smul]
      rw [hy, smul_zero, sub_zero, ih1 a b u]
    · intro x c hx hxk hck u
      by_cases hxκ : x < κ
      · by_cases hcκ : c < κ
        · exact hLL x c hx hxκ hcκ u
        · have hce : c = κ := Fin.ext (by rw [Fin.lt_def] at hcκ; omega)
          subst hce
          rw [step_col (lam := LamV lam) (r := Rst (LamV lam) k) hxκ]
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
            Module.End.mul_apply, map_sub, map_smul, map_sum]
          rw [LamV_out lam hκo, mul_zero, zero_smul, sub_zero]
          exact Finset.sum_eq_zero (fun c' hc' => hLL x c' hx hxκ (mem_Iio.mp hc') _)
      · have hxe : x = κ := Fin.ext (by rw [Fin.lt_def] at hxκ; omega)
        subst hxe
        by_cases hcκ : c < x
        · rw [step_row (lam := LamV lam) (r := Rst (LamV lam) k) hcκ]
          exact hy c u
        · have hce : c = x := Fin.ext (by rw [Fin.lt_def] at hcκ; omega)
          subst hce
          rw [step_diag (lam := LamV lam) (r := Rst (LamV lam) k)]
          simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
            Module.End.mul_apply, Module.End.one_apply, map_add, map_smul, map_sum]
          rw [LamV_out lam hκo, zero_smul, zero_add]
          exact Finset.sum_eq_zero (fun c' _ => hy c' _)

/-- `Phi` intertwines the operators `E_{(0,a),(0,b)}` of the model of `gl(V)` with those of the
model of `gl(N|M)`. -/
theorem Phi_rho_block (lam : Idx N M → K) (a b : Idx N M) (u : Fock K (DV N M) 0) :
    Phi (rho (LamV lam) (uV a) (uV b) u) = rho lam a b (Phi u) := by
  have h1 := (Phi_Rst_out lam (DV N M + 0) (by simp only [DV]; omega) le_rfl).1 a b u
  have h2 := Phi_Rst_block lam (N + M) le_rfl a b a.isLt b.isLt u
  exact h1.trans h2

/-- `Phi ∘ E_{x,c} = 0` when the row `x` is outside the block. -/
theorem Phi_rho_out (lam : Idx N M → K) {x : Idx (DV N M) 0} (hx : N + M ≤ (x : ℕ))
    (c : Idx (DV N M) 0) (u : Fock K (DV N M) 0) :
    Phi (K := K) (N := N) (M := M) (rho (LamV lam) x c u) = 0 :=
  (Phi_Rst_out lam (DV N M + 0) (by simp only [DV]; omega) le_rfl).2 x c hx x.isLt c.isLt u

/-- **`Phi` intertwines the generators `T a b` of `osp` with the model of `gl(N|M)`.** -/
theorem Phi_T (odd : Bool) (lam : Idx N M → K) (a b : Idx N M) (u : Fock K (DV N M) 0) :
    Phi (Theta lam (mat K odd (.T a b)) u) = rho lam a b (Phi u) := by
  simp only [mat, map_add, map_smul, Theta_single, one_smul, LinearMap.add_apply,
    LinearMap.smul_apply]
  have h1 : Phi (rhoV lam (some (false, a)) (some (false, b)) u) = rho lam a b (Phi u) :=
    Phi_rho_block lam a b u
  have h2 : Phi (K := K) (N := N) (M := M) (rhoV lam (some (true, b)) (some (true, a)) u) = 0 :=
    Phi_rho_out lam (by rw [posV_true]; have := b.isLt; omega) _ u
  rw [h1, h2, smul_zero, add_zero]

end OddSingularVector
