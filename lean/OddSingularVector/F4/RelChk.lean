/-
Kernel checks of the table against the defining relations `RelF` of `UF4` (used in `F4/Rel.lean`):

* `chk_kindF`, `chk_gposF`: the positions of the elements of `so(7)` (`isGNF`);
* `chk_GGF`, `chk_comF_*`: `[so(7), so(7)] ⊆ so(7)`, and the brackets of `so(7)` are the
  commutators of the matrices (one theorem per element of `so(7)`);
* `chk_GslF`, `chk_slF`: `[so(7), sl(2)] = 0` and the brackets of `sl(2)`;
* `chk_GVF`, `chk_slVF`: the actions of `so(7)` (by the spin matrices) and of `sl(2)` on the odd
  part;
* `chk_VVF`, `chk_mu7F`, `chk_traceF`: the odd-odd brackets, with `μ₇` given by `mu7TabF` and the
  trace condition of `RelF.VV`;
* `chk_ginvF`: `ginvTabF` is `2` times the inverse of the Gram matrix of `so(7)` (so the trace
  form of `so(7)` is non-degenerate: the coefficients in `RelF.VV` are unique, and the matrices
  of `so(7)` are linearly independent, so the coefficients in `RelF.b7` are unique).

This follows `G3/RelChk.lean`.
-/
import OddSingularVector.F4.Struct

namespace OddSingularVector

/-- `true` for `G _`. -/
def isGF : GenF → Bool
  | .G _ => true
  | _ => false

theorem chk_kindF : posListF.all (fun x => isGNF (posNF x) == isGF x) = true := by
  decide +kernel

theorem chk_gposF : (List.range 48).all (fun n => !isGNF n ||
    (decide (n < 40) && posNB7 (genB7AtF n) == n && genAtF n == .G (genB7AtF n))) = true := by
  decide +kernel

theorem chk_GGF : gposLF.all (fun m => gposLF.all fun n => (brNF m n).all fun p => isGNF p.1)
    = true := by
  decide +kernel

/-- The brackets of the elements of `so(7)` at the positions `m`, `n` are the commutators of the
matrices (the bracket is stored times `2`). -/
def comChkF (m n : ℕ) : Bool :=
  (List.range 7).all fun I => (List.range 7).all fun J =>
    2 * sum7F (fun R => mZF m I R * mZF n R J - mZF n I R * mZF m R J)
      == ((brNF m n).map fun p => p.2 * mZF p.1 I J).sum

theorem chk_comF_3 : gposLF.all (fun n => comChkF 3 n) = true := by decide +kernel
theorem chk_comF_5 : gposLF.all (fun n => comChkF 5 n) = true := by decide +kernel
theorem chk_comF_8 : gposLF.all (fun n => comChkF 8 n) = true := by decide +kernel
theorem chk_comF_9 : gposLF.all (fun n => comChkF 9 n) = true := by decide +kernel
theorem chk_comF_11 : gposLF.all (fun n => comChkF 11 n) = true := by decide +kernel
theorem chk_comF_12 : gposLF.all (fun n => comChkF 12 n) = true := by decide +kernel
theorem chk_comF_14 : gposLF.all (fun n => comChkF 14 n) = true := by decide +kernel
theorem chk_comF_15 : gposLF.all (fun n => comChkF 15 n) = true := by decide +kernel
theorem chk_comF_16 : gposLF.all (fun n => comChkF 16 n) = true := by decide +kernel
theorem chk_comF_18 : gposLF.all (fun n => comChkF 18 n) = true := by decide +kernel
theorem chk_comF_19 : gposLF.all (fun n => comChkF 19 n) = true := by decide +kernel
theorem chk_comF_20 : gposLF.all (fun n => comChkF 20 n) = true := by decide +kernel
theorem chk_comF_22 : gposLF.all (fun n => comChkF 22 n) = true := by decide +kernel
theorem chk_comF_23 : gposLF.all (fun n => comChkF 23 n) = true := by decide +kernel
theorem chk_comF_24 : gposLF.all (fun n => comChkF 24 n) = true := by decide +kernel
theorem chk_comF_26 : gposLF.all (fun n => comChkF 26 n) = true := by decide +kernel
theorem chk_comF_27 : gposLF.all (fun n => comChkF 27 n) = true := by decide +kernel
theorem chk_comF_29 : gposLF.all (fun n => comChkF 29 n) = true := by decide +kernel
theorem chk_comF_30 : gposLF.all (fun n => comChkF 30 n) = true := by decide +kernel
theorem chk_comF_32 : gposLF.all (fun n => comChkF 32 n) = true := by decide +kernel
theorem chk_comF_35 : gposLF.all (fun n => comChkF 35 n) = true := by decide +kernel

theorem gposLF_eq :
    gposLF = [3, 5, 8, 9, 11, 12, 14, 15, 16, 18, 19, 20, 22, 23, 24, 26, 27, 29, 30, 32, 35] := by
  decide +kernel

theorem chk_comF {m n : ℕ} (hm : m ∈ gposLF) (hn : n ∈ gposLF) : comChkF m n = true := by
  have key : ∀ k ∈ gposLF, gposLF.all (fun n => comChkF k n) = true := by
    rw [gposLF_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨chk_comF_3, chk_comF_5, chk_comF_8, chk_comF_9, chk_comF_11, chk_comF_12, chk_comF_14,
      chk_comF_15, chk_comF_16, chk_comF_18, chk_comF_19, chk_comF_20, chk_comF_22, chk_comF_23,
      chk_comF_24, chk_comF_26, chk_comF_27, chk_comF_29, chk_comF_30, chk_comF_32, chk_comF_35⟩
  have h := key m hm
  rw [List.all_eq_true] at h
  exact h n hn

theorem chk_GslF : gposLF.all (fun m => brNF m 0 == [] && brNF m 39 == [] && brNF m 21 == [])
    = true := by
  decide +kernel

theorem chk_slF : brNF 21 0 = [(0, 4)] ∧ brNF 21 39 = [(39, -4)] ∧ brNF 0 39 = [(21, 2)] ∧
    brNF 0 0 = [] ∧ brNF 39 39 = [] ∧ brNF 21 21 = [] := by
  decide +kernel

/-- `[X, V s d] = (σ(X) s) ⊗ v_d` for `X` at the position `m`, as a sparse vector (times `2`). -/
def gvLF (m S : ℕ) (d : Bool) : List (ℕ × ℤ) :=
  (List.range 8).map fun T => (vposNF T d, spZF m T S)

theorem chk_GVF : gposLF.all (fun m => (List.range 8).all fun S => [false, true].all fun d =>
    eqCfF (brNF m (vposNF S d)) (gvLF m S d)) = true := by
  decide +kernel

theorem chk_vposF : (List.range 8).all (fun S => [false, true].all fun d =>
    decide (vposNF S d < 40)) = true := by
  decide +kernel

theorem chk_slVF : (List.range 8).all (fun S => [false, true].all fun d =>
    brNF 0 (vposNF S d) == (if d then [(vposNF S false, 2)] else []) &&
    brNF 39 (vposNF S d) == (if d then [] else [(vposNF S true, 2)]) &&
    brNF 21 (vposNF S d) == [(vposNF S d, if d then -2 else 2)]) = true := by
  decide +kernel

/-- `[V s d, V t d'] = 4 ψ(d, d') μ₇(s, t) - 3 ω(s, t) μ₂(d, d')`, as a sparse vector (times
`2`; `μ₇` is stored times `4`). -/
def vvLF (S T : ℕ) (d d' : Bool) : List (ℕ × ℤ) :=
  scaleF (2 * psiZF d d') (mu7NF S T) ++
    [(0, if !d && !d' then 6 * omZF S T else 0), (39, if d && d' then -6 * omZF S T else 0),
      (21, if d != d' then -3 * omZF S T else 0)]

theorem chk_VVF : (List.range 8).all (fun S => (List.range 8).all fun T =>
    [false, true].all fun d => [false, true].all fun d' =>
      eqCfF (brNF (vposNF S d) (vposNF T d')) (vvLF S T d d')) = true := by
  decide +kernel

theorem chk_mu7F : (List.range 8).all (fun S => (List.range 8).all fun T =>
    (mu7NF S T).all fun p => isGNF p.1) = true := by
  decide +kernel

/-- The trace condition: `tr(X μ₇(s, t)) = ω(σ(X) s, t)` for `X` at the position `Y`. -/
theorem chk_traceF : gposLF.all (fun Y => (List.range 8).all fun S => (List.range 8).all fun T =>
    ((mu7NF S T).map fun p => p.2 * gramZF Y p.1).sum
      == 2 * sum8F (fun R => spZF Y R S * omZF R T)) = true := by
  decide +kernel

/-- `2` times the inverse of the Gram matrix. -/
def ginvNF (n : ℕ) : List (ℕ × ℤ) := ginvTabF.getD n []

theorem chk_ginvF : gposLF.all (fun m => (ginvNF m).all (fun t => isGNF t.1) &&
    gposLF.all fun n => ((ginvNF m).map fun t => t.2 * gramZF t.1 n).sum == if n = m then 2 else 0)
    = true := by
  decide +kernel

end OddSingularVector
