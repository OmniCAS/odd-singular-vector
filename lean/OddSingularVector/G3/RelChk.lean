/-
Kernel checks of the table against the defining relations `RelG` of `UG` (used in `G3/Rel.lean`):

* `chk_kindG`, `chk_gposG`: the positions of the elements of `G_2` (`isGNG`);
* `chk_GG`, `chk_comG_*`: `[G_2, G_2] ⊆ G_2`, and the brackets of `G_2` are the commutators of the
  matrices (one theorem per element of `G_2`);
* `chk_dualG`: the linear forms `dualTabG` are dual to the matrices of `G_2` (so the matrices are
  linearly independent and the coefficients in `RelG.g2` are unique);
* `chk_Gsl`, `chk_sl`: `[G_2, sl(2)] = 0` and the brackets of `sl(2)`;
* `chk_GV`, `chk_slV`: the actions of `G_2` and `sl(2)` on the odd part;
* `chk_VV`, `chk_mu7G`, `chk_traceG`: the odd-odd brackets, with `μ₇` given by `mu7TabG` and the
  trace condition of `RelG.VV`;
* `chk_ginvG`: `ginvTabG` is `24` times the inverse of the Gram matrix of `G_2` (so the trace form
  of `G_2` is non-degenerate and the coefficients in `RelG.VV` are unique).
-/
import OddSingularVector.G3.Struct

namespace OddSingularVector

/-- `true` for `G _`. -/
def isGG : GenG → Bool
  | .G _ => true
  | _ => false

theorem chk_kindG : posListG.all (fun x => isGNG (posNG x) == isGG x) = true := by
  decide +kernel

theorem chk_gposG : (List.range 40).all (fun n => !isGNG n ||
    (decide (n < 31) && posN2 (gen2AtG n) == n && genAtG n == .G (gen2AtG n))) = true := by
  decide +kernel

theorem chk_GG : gposLG.all (fun m => gposLG.all fun n => (brNG m n).all fun p => isGNG p.1)
    = true := by
  decide +kernel

/-- The brackets of the elements of `G_2` at the positions `m`, `n` are the commutators of the
matrices. -/
def comChkG (m n : ℕ) : Bool :=
  (List.range 7).all fun I => (List.range 7).all fun J =>
    sum7G (fun R => mZG m I R * mZG n R J - mZG n I R * mZG m R J)
      == ((brNG m n).map fun p => p.2 * mZG p.1 I J).sum

theorem chk_comG_3 : gposLG.all (fun n => comChkG 3 n) = true := by decide +kernel
theorem chk_comG_5 : gposLG.all (fun n => comChkG 5 n) = true := by decide +kernel
theorem chk_comG_7 : gposLG.all (fun n => comChkG 7 n) = true := by decide +kernel
theorem chk_comG_9 : gposLG.all (fun n => comChkG 9 n) = true := by decide +kernel
theorem chk_comG_11 : gposLG.all (fun n => comChkG 11 n) = true := by decide +kernel
theorem chk_comG_12 : gposLG.all (fun n => comChkG 12 n) = true := by decide +kernel
theorem chk_comG_14 : gposLG.all (fun n => comChkG 14 n) = true := by decide +kernel
theorem chk_comG_15 : gposLG.all (fun n => comChkG 15 n) = true := by decide +kernel
theorem chk_comG_17 : gposLG.all (fun n => comChkG 17 n) = true := by decide +kernel
theorem chk_comG_18 : gposLG.all (fun n => comChkG 18 n) = true := by decide +kernel
theorem chk_comG_20 : gposLG.all (fun n => comChkG 20 n) = true := by decide +kernel
theorem chk_comG_22 : gposLG.all (fun n => comChkG 22 n) = true := by decide +kernel
theorem chk_comG_24 : gposLG.all (fun n => comChkG 24 n) = true := by decide +kernel
theorem chk_comG_26 : gposLG.all (fun n => comChkG 26 n) = true := by decide +kernel

theorem gposLG_eq : gposLG = [3, 5, 7, 9, 11, 12, 14, 15, 17, 18, 20, 22, 24, 26] := by
  decide +kernel

theorem chk_comG {m n : ℕ} (hm : m ∈ gposLG) (hn : n ∈ gposLG) : comChkG m n = true := by
  have key : ∀ k ∈ gposLG, gposLG.all (fun n => comChkG k n) = true := by
    rw [gposLG_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨chk_comG_3, chk_comG_5, chk_comG_7, chk_comG_9, chk_comG_11, chk_comG_12, chk_comG_14,
      chk_comG_15, chk_comG_17, chk_comG_18, chk_comG_20, chk_comG_22, chk_comG_24, chk_comG_26⟩
  have h := key m hm
  rw [List.all_eq_true] at h
  exact h n hn

/-- The linear forms dual to the matrices of `G_2`. -/
def dualNG (n : ℕ) : List (ℕ × ℤ) := dualTabG.getD n []

theorem chk_dualG : gposLG.all (fun m => (dualNG m).all (fun t => decide (t.1 < 49)) &&
    gposLG.all fun n => ((dualNG m).map fun t => t.2 * mZkG n t.1).sum == if n = m then 2 else 0)
    = true := by
  decide +kernel

theorem chk_Gsl : gposLG.all (fun m => brNG m 0 == [] && brNG m 30 == [] && brNG m 16 == [])
    = true := by
  decide +kernel

theorem chk_sl : brNG 16 0 = [(0, 4)] ∧ brNG 16 30 = [(30, -4)] ∧ brNG 0 30 = [(16, 2)] ∧
    brNG 0 0 = [] ∧ brNG 30 30 = [] ∧ brNG 16 16 = [] := by
  decide +kernel

/-- `[X, V p d] = (X e_p) ⊗ v_d` for `X` at the position `m`, as a sparse vector. -/
def gvLG (m P : ℕ) (d : Bool) : List (ℕ × ℤ) :=
  (List.range 7).map fun Q => (vposNG Q d, mZG m Q P)

theorem chk_GV : gposLG.all (fun m => (List.range 7).all fun P => [false, true].all fun d =>
    eqCfG (brNG m (vposNG P d)) (gvLG m P d)) = true := by
  decide +kernel

theorem chk_vposG : (List.range 7).all (fun P => [false, true].all fun d =>
    decide (vposNG P d < 31) && genAtG (vposNG P d) == .V (wAtG P) d) = true := by
  decide +kernel

theorem chk_slV : (List.range 7).all (fun P => [false, true].all fun d =>
    brNG 0 (vposNG P d) == (if d then [(vposNG P false, 2)] else []) &&
    brNG 30 (vposNG P d) == (if d then [] else [(vposNG P true, 2)]) &&
    brNG 16 (vposNG P d) == [(vposNG P d, if d then -2 else 2)]) = true := by
  decide +kernel

/-- `[V p d, V q d'] = 3 ψ(d, d') μ₇(p, q) - 2 bW7(p, q) μ₂(d, d')`, as a sparse vector (times
`2`). -/
def vvLG (P Q : ℕ) (d d' : Bool) : List (ℕ × ℤ) :=
  scaleG (psiZG d d') (mu7NG P Q) ++
    [(0, if !d && !d' then 4 * bW7ZG P Q else 0), (30, if d && d' then -4 * bW7ZG P Q else 0),
      (16, if d != d' then -2 * bW7ZG P Q else 0)]

theorem chk_VV : (List.range 7).all (fun P => (List.range 7).all fun Q =>
    [false, true].all fun d => [false, true].all fun d' =>
      eqCfG (brNG (vposNG P d) (vposNG Q d')) (vvLG P Q d d')) = true := by
  decide +kernel

theorem chk_mu7G : (List.range 7).all (fun P => (List.range 7).all fun Q =>
    (mu7NG P Q).all fun p => isGNG p.1) = true := by
  decide +kernel

/-- The trace condition: `tr(X μ₇(p, q)) = bW7(X e_p, e_q)` for `X` at the position `Y`. -/
theorem chk_traceG : gposLG.all (fun Y => (List.range 7).all fun P => (List.range 7).all fun Q =>
    ((mu7NG P Q).map fun p => p.2 * gramZG Y p.1).sum
      == 12 * sum7G (fun R => mZG Y R P * bW7ZG R Q)) = true := by
  decide +kernel

/-- `24` times the inverse of the Gram matrix. -/
def ginvNG (n : ℕ) : List (ℕ × ℤ) := ginvTabG.getD n []

theorem chk_ginvG : gposLG.all (fun m => (ginvNG m).all (fun t => isGNG t.1) &&
    gposLG.all fun n => ((ginvNG m).map fun t => t.2 * gramZG t.1 n).sum == if n = m then 24 else 0)
    = true := by
  decide +kernel

end OddSingularVector
