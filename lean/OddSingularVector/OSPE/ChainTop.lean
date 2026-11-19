/-
The top term of the chain-sum vector of the Borel subalgebra (II), and its non-vanishing.

The term `(I, J)` of `chainE λ i₀ e` acts on the vacuum as a product of `|I| + |J| + 1` lowering
letters `ThFE x y`: the `|I|` even letters of the inner chain, the `|J|` even letters of the outer
chain and the odd letter `ThFE x_a (0, k_b)`. Each letter is `ThetaE` of a strictly lower matrix
for `posE`, so it raises the degree of `Fle` by at most one and agrees with its creation part
`ellME` up to an operator that does not raise it. The even creation parts commute with the odd one,
so the vector of the term `(I, J)` is `ellME Y (ftm P 1)` modulo one degree less, where `Y` is the
odd letter and `P` the product of the linear polynomials of the even letters (`chainPairVecE_top`).
Only the term `(R, C)` (`R = rowsE`, `C = colsE`, coefficient `1`) reaches the degree
`|R| + |C| + 1` (`repE_chainE_top`). Every letter has a non-zero entry at its own place (the long
root letter `F((1,a),(0,a))` has the entry `2`), so `P ≠ 0`, and the annihilation operator of the
odd variable of `Y` shows that the top term does not lie in `Fle (|R| + |C|)`
(`repE_chainE_not_mem_Fle`); in particular the vector is not zero (`repE_chainE_ne_zero`).

* `ellME_comm_even`, `d_ellME_ftm`, `lpolME_ne_zero`: the creation parts in the model of (II).
* `FM_single_lowE`, `FM_single_self_ne_zero`: the letters are lower, with a non-zero entry.
* `polDownE`, `polUpE`: the top polynomials of the two chains.
* `chainDownE_mem`, `chainDownE_top`, `chainUpO_mem`, `chainUpO_top`: degree and top term of the
  action of the two chains.
* `chainPairVecE_mem`, `chainPairVecE_top`: the same for the vector of a pair of chains.
* `repE_chainE_mem`, `repE_chainE_top`: the chain-sum vector has degree at most `|R| + |C| + 1`,
  with the top term of the full chains.
-/
import OddSingularVector.OSPE.ChainExp
import OddSingularVector.OSPE.PBW

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Creation parts in the model of (II) -/

theorem y_comm_evenE {v w : Var (DVE N M) 0} (hv : pv v = false) :
    (y v * y w : Op K (DVE N M) 0) = y w * y v := by
  rw [y_mul_y, hv]
  simp [sg]

/-- The creation part of a matrix with even entries commutes with every creation part. -/
theorem ellME_comm_even {X : Matrix (IdxO N M) (IdxO N M) K}
    (hX : ∀ i j, X i j ≠ 0 → pvE i j = false) (Y : Matrix (IdxO N M) (IdxO N M) K) :
    (ellME X * ellME Y : Op K (DVE N M) 0) = ellME Y * ellME X := by
  have key : ∀ i j : IdxO N M,
      (X i j • y ((posVE i, posVE j) : Var (DVE N M) 0) : Op K (DVE N M) 0) * ellME Y
        = ellME Y * (X i j • y ((posVE i, posVE j) : Var (DVE N M) 0)) := by
    intro i j
    by_cases h : X i j = 0
    · rw [h, zero_smul, zero_mul, mul_zero]
    · have hv : pv ((posVE i, posVE j) : Var (DVE N M) 0) = false := hX i j h
      rw [smul_mul_assoc, mul_smul_comm]
      congr 1
      unfold ellME
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, y_comm_evenE hv]
  show (∑ i, ∑ j, X i j • y ((posVE i, posVE j) : Var (DVE N M) 0) : Op K (DVE N M) 0) * ellME Y
    = ellME Y * ∑ i, ∑ j, X i j • y ((posVE i, posVE j) : Var (DVE N M) 0)
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => key i j

theorem ellME_comm_even_apply {X : Matrix (IdxO N M) (IdxO N M) K}
    (hX : ∀ i j, X i j ≠ 0 → pvE i j = false) (Y : Matrix (IdxO N M) (IdxO N M) K)
    (u : Fock K (DVE N M) 0) : ellME X (ellME Y u) = ellME Y (ellME X u) :=
  congrArg (fun T : Op K (DVE N M) 0 => T u) (ellME_comm_even hX Y)

/-- The annihilation operator of an odd variable picks the entry of the matrix. -/
theorem d_ellME_ftm (Y : Matrix (IdxO N M) (IdxO N M) K) {i₀ j₀ : IdxO N M}
    (hodd : pvE i₀ j₀ = true) (P : MvPolynomial (BVar (DVE N M) 0) K) :
    d ((posVE i₀, posVE j₀) : Var (DVE N M) 0) (ellME Y (ftm P 1)) = Y i₀ j₀ • ftm P 1 := by
  classical
  have key : ∀ i j : IdxO N M,
      d ((posVE i₀, posVE j₀) : Var (DVE N M) 0)
        ((Y i j • y ((posVE i, posVE j) : Var (DVE N M) 0)) (ftm P 1))
      = if i = i₀ ∧ j = j₀ then Y i j • ftm P 1 else 0 := by
    intro i j
    rw [LinearMap.smul_apply, map_smul, d_y_apply', d_odd_ftm_oneE hodd, map_zero, smul_zero,
      zero_add]
    by_cases he : i = i₀ ∧ j = j₀
    · rw [ite_pos' he, ite_pos' (by rw [he.1, he.2])]
    · rw [ite_neg' he, ite_neg' (fun h => he ⟨(posVE_injective (congrArg Prod.fst h)).symm,
        (posVE_injective (congrArg Prod.snd h)).symm⟩), smul_zero]
  unfold ellME
  rw [LinearMap.sum_apply, map_sum]
  have e1 : ∀ i : IdxO N M,
      d ((posVE i₀, posVE j₀) : Var (DVE N M) 0)
        ((∑ j, Y i j • y ((posVE i, posVE j) : Var (DVE N M) 0)) (ftm P 1))
      = ∑ j, if i = i₀ ∧ j = j₀ then Y i j • ftm P 1 else 0 := by
    intro i
    rw [LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => key i j
  rw [Finset.sum_congr rfl fun i _ => e1 i, sum_sum_ite_and (fun i j => Y i j • ftm P 1) _ _]

/-- The linear polynomial of a matrix with a non-zero even entry is not zero. -/
theorem lpolME_ne_zero {X : Matrix (IdxO N M) (IdxO N M) K} {i₀ j₀ : IdxO N M}
    (hpar : pvE i₀ j₀ = false) (hX : X i₀ j₀ ≠ 0) : lpolME X ≠ 0 := by
  classical
  have hpar' : pv ((posVE i₀, posVE j₀) : Var (DVE N M) 0) = false := hpar
  intro h0
  have key : MvPolynomial.eval
      (fun b : BVar (DVE N M) 0 => if b = ⟨(posVE i₀, posVE j₀), hpar'⟩ then (1 : K) else 0)
      (lpolME X) = X i₀ j₀ := by
    unfold lpolME
    rw [map_sum, Finset.sum_eq_single i₀, map_sum, Finset.sum_eq_single j₀]
    · rw [dite_pos' hpar', MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, ite_pos' rfl, mul_one]
    · intro j _ hj
      by_cases h : pv ((posVE i₀, posVE j) : Var (DVE N M) 0) = false
      · rw [dite_pos' h, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, ite_neg' (fun e => hj (posVE_injective
            (congrArg Prod.snd (congrArg Subtype.val e)))), mul_zero]
      · rw [dite_neg' h, map_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : pv ((posVE i, posVE j) : Var (DVE N M) 0) = false
      · rw [dite_pos' h, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, ite_neg' (fun e => hi (posVE_injective
            (congrArg Prod.fst (congrArg Subtype.val e)))), mul_zero]
      · rw [dite_neg' h, map_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h0, map_zero] at key
  exact hX key.symm

/-! ### The letters -/

/-- `FM E_{k,l}` is strictly lower triangular for `posE` when `l` comes before `k`. -/
theorem FM_single_lowE {k l : IdxO N M} (hk : k ≠ none) (hl : l ≠ none) (h : posE l < posE k) :
    LowME (FM K (Matrix.single k l (1 : K))) := by
  intro a b hne
  rw [FM_single, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
    Matrix.single_apply] at hne
  by_cases h1 : k = a ∧ l = b
  · obtain ⟨rfl, rfl⟩ := h1
    exact h
  · by_cases h2 : barO l = a ∧ barO k = b
    · obtain ⟨rfl, rfl⟩ := h2
      exact (posE_barO_lt hk hl).mpr h
    · rw [ite_neg' h1, ite_neg' h2, smul_zero, add_zero] at hne
      exact absurd rfl hne

theorem FM_single_self_entry (a b : IdxO N M) :
    FM K (Matrix.single a b (1 : K)) a b
      = 1 + (-thO K (barO b) (barO a)) * (if barO b = a ∧ barO a = b then 1 else 0) := by
  rw [FM_single, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply,
    ite_pos' ⟨rfl, rfl⟩, smul_eq_mul]

/-- The entry of `FM E_{a,b}` at its own place is `1`, or `2` for a long root of `sp(2N)`
(`a = b̄`, `b` a `δ`). -/
theorem FM_single_self_ne_zero [CharZero K] {a b : IdxO N M} (h : barO b = a → pO b = true) :
    FM K (Matrix.single a b (1 : K)) a b ≠ 0 := by
  rw [FM_single_self_entry]
  by_cases hc : barO b = a ∧ barO a = b
  · rw [ite_pos' hc, mul_one, hc.2]
    have hp := h hc.1
    have hg := gO_mul_bar (K := K) b
    rw [hp, ite_pos' rfl] at hg
    have e : thO K (barO b) b = -1 := by
      unfold thO
      rw [pO_barO, hp, mul_comm (gO K (barO b)), hg]
      simp
    rw [e]
    norm_num
  · rw [ite_neg' hc, mul_zero, add_zero]
    exact one_ne_zero

/-- The parity of the entries of `FM E_{a,b}`. -/
theorem FM_single_pvE {a b : IdxO N M} {p : Bool} (h : xor (pO a) (pO b) = p) :
    ∀ i j, FM K (Matrix.single a b (1 : K)) i j ≠ 0 → pvE i j = p := by
  intro i j hne
  rw [pvE_eq_pvV, FM_single_parity a b i j hne, pvV_eq, h]

theorem pO_some_false_ge (a : Idx N M) (ha : N ≤ (a : ℕ)) :
    pO (some (false, a) : IdxO N M) = false :=
  decide_eq_false (by omega)

/-- An inner letter is lower, with even entries. -/
theorem inner_letterE {a b : ℕ} (ha : a ∈ SeNE N M) (hb : b ∈ SeNE N M) (hlt : b < a) :
    LowME (FM K (Matrix.single (atE a : IdxO N M) (atE b) (1 : K)))
      ∧ (∀ i j, FM K (Matrix.single (atE a : IdxO N M) (atE b) (1 : K)) i j ≠ 0 →
          pvE i j = false) := by
  have ha' := atE_mem_SeE ha
  have hb' := atE_mem_SeE hb
  refine ⟨FM_single_lowE (SeE_ne_none ha') (SeE_ne_none hb') ?_, FM_single_pvE ?_⟩
  · rw [posE_atE_SeN ha, posE_atE_SeN hb]
    exact hlt
  · rw [pO_SeE ha', pO_SeE hb']
    rfl

/-- The linear polynomial of an inner letter is not zero (the letter of the long root
`F((1,a),(0,a))` has the entry `2`). -/
theorem lpolME_inner_ne_zero [CharZero K] {a b : ℕ} (ha : a ∈ SeNE N M) (hb : b ∈ SeNE N M) :
    lpolME (FM K (Matrix.single (atE a : IdxO N M) (atE b) (1 : K))) ≠ 0 := by
  have ha' := atE_mem_SeE ha
  have hb' := atE_mem_SeE hb
  refine lpolME_ne_zero ?_ (FM_single_self_ne_zero fun _ => pO_SeE hb')
  rw [pvE_eq_pvV, pvV_eq, pO_SeE ha', pO_SeE hb']
  rfl

/-- An outer letter is lower, with even entries. -/
theorem outer_letterE {a b : Idx N M} (ha : N ≤ (a : ℕ)) (hlt : a < b) :
    LowME (FM K (Matrix.single (some (false, b)) (some (false, a) : IdxO N M) (1 : K)))
      ∧ (∀ i j, FM K (Matrix.single (some (false, b)) (some (false, a) : IdxO N M) (1 : K)) i j
          ≠ 0 → pvE i j = false) := by
  have hb : N ≤ (b : ℕ) := le_trans ha (le_of_lt (Fin.lt_def.mp hlt))
  refine ⟨FM_single_lowE (Option.some_ne_none _) (Option.some_ne_none _) ?_, FM_single_pvE ?_⟩
  · rw [posE_false, posE_false, ordE_ge_N a ha, ordE_ge_N b hb]
    have := Fin.lt_def.mp hlt
    omega
  · rw [pO_some_false_ge a ha, pO_some_false_ge b hb]
    rfl

/-- The linear polynomial of an outer letter is not zero. -/
theorem lpolME_outer_ne_zero [CharZero K] {a b : Idx N M} (ha : N ≤ (a : ℕ)) (hb : N ≤ (b : ℕ)) :
    lpolME (FM K (Matrix.single (some (false, b)) (some (false, a) : IdxO N M) (1 : K))) ≠ 0 := by
  refine lpolME_ne_zero ?_ (FM_single_self_ne_zero fun h => absurd h (by simp [barO]))
  rw [pvE_eq_pvV, pvV_eq, pO_some_false_ge a ha, pO_some_false_ge b hb]
  rfl

/-- The odd letter: lower, odd at its own place, with the entry `1` there. -/
theorem odd_letterE {x : IdxO N M} (hx : x ∈ (SeE : Finset (IdxO N M))) {k : Idx N M}
    (hk : N ≤ (k : ℕ)) :
    LowME (FM K (Matrix.single x (some (false, k) : IdxO N M) (1 : K)))
      ∧ pvE x (some (false, k)) = true
      ∧ FM K (Matrix.single x (some (false, k) : IdxO N M) (1 : K)) x (some (false, k)) = 1 := by
  refine ⟨FM_single_lowE (SeE_ne_none hx) (Option.some_ne_none _) ?_, ?_, ?_⟩
  · have h1 := Finset.mem_Ico.mp (posE_mem_SeN hx)
    have h2 := ordE_lt k
    rw [posE_false, ordE_ge_N k hk]
    omega
  · rw [pvE_eq_pvV, pvV_eq, pO_SeE hx, pO_some_false_ge k hk]
    rfl
  · rw [FM_single_self_entry]
    have hne : ¬ (barO (some (false, k) : IdxO N M) = x ∧ barO x = some (false, k)) := by
      rintro ⟨h1, -⟩
      have h2 := pO_SeE hx
      rw [← h1, pO_barO, pO_some_false_ge k hk] at h2
      exact Bool.noConfusion h2
    rw [ite_neg' hne, mul_zero, add_zero]

/-! ### The top polynomials of the two chains -/

variable (K N M) in
/-- The product of the linear polynomials of the letters of a chain of the inner block. -/
noncomputable def polDownE : List ℕ → MvPolynomial (BVar (DVE N M) 0) K
  | a :: b :: l => lpolME (FM K (Matrix.single (atE a : IdxO N M) (atE b) 1)) * polDownE (b :: l)
  | _ => 1

variable (K) in
/-- The product of the linear polynomials of the letters of a chain of the outer block. -/
noncomputable def polUpE : List (Idx N M) → MvPolynomial (BVar (DVE N M) 0) K
  | a :: b :: l =>
    lpolME (FM K (Matrix.single (some (false, b)) (some (false, a) : IdxO N M) 1)) * polUpE (b :: l)
  | _ => 1

theorem polDownE_isHomogeneous : ∀ (l : List ℕ) (n : ℕ),
    (polDownE K N M (n :: l)).IsHomogeneous l.length
  | [], _ => MvPolynomial.isHomogeneous_one _ _
  | x :: xs, n => by
    have h := (lpolME_isHomogeneous (FM K (Matrix.single (atE n : IdxO N M) (atE x) 1))).mul
      (polDownE_isHomogeneous xs x)
    rw [List.length_cons, add_comm]
    exact h

theorem polUpE_isHomogeneous : ∀ (l : List (Idx N M)) (p : Idx N M),
    (polUpE K (p :: l)).IsHomogeneous l.length
  | [], _ => MvPolynomial.isHomogeneous_one _ _
  | k :: ks, p => by
    have h := (lpolME_isHomogeneous
      (FM K (Matrix.single (some (false, k)) (some (false, p) : IdxO N M) 1))).mul
      (polUpE_isHomogeneous ks k)
    rw [List.length_cons, add_comm]
    exact h

theorem polDownE_ne_zero [CharZero K] : ∀ (l : List ℕ) (n : ℕ), n ∈ SeNE N M →
    (∀ x ∈ l, x ∈ SeNE N M) → polDownE K N M (n :: l) ≠ 0
  | [], _, _, _ => one_ne_zero
  | x :: xs, n, hn, hl => by
    have hx := hl x List.mem_cons_self
    exact mul_ne_zero (lpolME_inner_ne_zero hn hx)
      (polDownE_ne_zero xs x hx fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem polUpE_ne_zero [CharZero K] : ∀ (l : List (Idx N M)) (p : Idx N M), N ≤ (p : ℕ) →
    (p :: l).Pairwise (· < ·) → polUpE K (p :: l) ≠ 0
  | [], _, _, _ => one_ne_zero
  | k :: ks, p, hp, hl => by
    have hpk : p < k := List.rel_of_pairwise_cons hl List.mem_cons_self
    have hk : N ≤ (k : ℕ) := le_trans hp (le_of_lt (Fin.lt_def.mp hpk))
    exact mul_ne_zero (lpolME_outer_ne_zero hp hk) (polUpE_ne_zero ks k hk hl.of_cons)

/-! ### The action of the chains: degree and top term -/

/-- The chain of the inner block raises the degree by at most its number of letters. -/
theorem chainDownE_mem (lam : Idx N M → K) : ∀ (l : List ℕ) (n : ℕ), n ∈ SeNE N M →
    (∀ x ∈ l, x ∈ SeNE N M) → ∀ (d : ℤ) (u : Fock K (DVE N M) 0),
      u ∈ Fle K (DVE N M) 0 d →
        repE lam (chainDownE K (n :: l)) u ∈ Fle K (DVE N M) 0 (d + l.length)
  | [], n, _, _, d, u, hu => by
    show repE lam 1 u ∈ _
    rw [map_one, Module.End.one_apply, List.length_nil, Nat.cast_zero, add_zero]
    exact hu
  | x :: xs, n, hn, hl, d, u, hu => by
    have hx := hl x List.mem_cons_self
    have ih := chainDownE_mem lam xs x hx (fun y hy => hl y (List.mem_cons_of_mem _ hy)) d u hu
    show repE lam (FO K false (atE n) (atE x) * chainDownE K (x :: xs)) u ∈ _
    rw [map_mul, Module.End.mul_apply, repE_FO lam (SeE_ne_none (atE_mem_SeE hn))
      (SeE_ne_none (atE_mem_SeE hx))]
    have h := opLe_ThetaE lam (FM K (Matrix.single (atE n : IdxO N M) (atE x) 1)) _ _ ih
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact h

/-- **The top term of the action of a chain of the inner block.** If `u` has degree at most `d`
and agrees with `ellME Y (ftm P 1)` up to degree `d - 1`, the chain applied to `u` agrees with
`ellME Y (ftm (polDownE * P) 1)` up to one degree less than its degree bound. -/
theorem chainDownE_top (lam : Idx N M → K) : ∀ (l : List ℕ) (n : ℕ), n ∈ SeNE N M →
    (∀ x ∈ l, x ∈ SeNE N M) → (n :: l).Pairwise (· > ·) →
    ∀ (d : ℤ) (u : Fock K (DVE N M) 0) (Y : Matrix (IdxO N M) (IdxO N M) K)
      (P : MvPolynomial (BVar (DVE N M) 0) K),
      u ∈ Fle K (DVE N M) 0 d → u - ellME Y (ftm P 1) ∈ Fle K (DVE N M) 0 (d - 1) →
        repE lam (chainDownE K (n :: l)) u - ellME Y (ftm (polDownE K N M (n :: l) * P) 1)
          ∈ Fle K (DVE N M) 0 (d + l.length - 1)
  | [], n, _, _, _, d, u, Y, P, _, h => by
    show repE lam 1 u - ellME Y (ftm (1 * P) 1) ∈ _
    rw [map_one, Module.End.one_apply, one_mul, List.length_nil, Nat.cast_zero, add_zero]
    exact h
  | x :: xs, n, hn, hl, hp, d, u, Y, P, hu, h => by
    have hx := hl x List.mem_cons_self
    have hl' : ∀ y ∈ xs, y ∈ SeNE N M := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hxn : x < n := List.rel_of_pairwise_cons hp List.mem_cons_self
    obtain ⟨hlow, hev⟩ := inner_letterE (K := K) hn hx hxn
    have ih := chainDownE_top lam xs x hx hl' hp.of_cons d u Y P hu h
    have hu' := chainDownE_mem lam xs x hx hl' d u hu
    have et : ellME Y (ftm (polDownE K N M (n :: x :: xs) * P) 1)
        = ellME (FM K (Matrix.single (atE n : IdxO N M) (atE x) 1))
            (ellME Y (ftm (polDownE K N M (x :: xs) * P) 1)) := by
      show ellME Y (ftm (lpolME (FM K (Matrix.single (atE n : IdxO N M) (atE x) 1))
          * polDownE K N M (x :: xs) * P) 1) = _
      rw [mul_assoc, ← ellME_ftm hev, ellME_comm_even_apply hev]
    show repE lam (FO K false (atE n) (atE x) * chainDownE K (x :: xs)) u - _ ∈ _
    rw [map_mul, Module.End.mul_apply, repE_FO lam (SeE_ne_none (atE_mem_SeE hn))
      (SeE_ne_none (atE_mem_SeE hx)), et]
    have e : ThFE lam (atE n) (atE x) (repE lam (chainDownE K (x :: xs)) u)
        - ellME (FM K (Matrix.single (atE n : IdxO N M) (atE x) 1))
            (ellME Y (ftm (polDownE K N M (x :: xs) * P) 1))
        = (ThetaE lam (FM K (Matrix.single (atE n : IdxO N M) (atE x) 1))
              - ellME (FM K (Matrix.single (atE n : IdxO N M) (atE x) 1)))
            (repE lam (chainDownE K (x :: xs)) u)
          + ellME (FM K (Matrix.single (atE n : IdxO N M) (atE x) 1))
            (repE lam (chainDownE K (x :: xs)) u
              - ellME Y (ftm (polDownE K N M (x :: xs) * P) 1)) := by
      rw [LinearMap.sub_apply, map_sub]
      unfold ThFE
      abel
    rw [e]
    have hd : d + (((x :: xs).length : ℕ) : ℤ) - 1 = d + xs.length := by
      rw [List.length_cons]
      push_cast
      ring
    rw [hd]
    refine Submodule.add_mem _ ?_ ?_
    · have := opLe_ThetaE_sub_ellME lam hlow _ _ hu'
      rwa [add_zero] at this
    · have := opLe_ellME (FM K (Matrix.single (atE n : IdxO N M) (atE x) 1)) _ _ ih
      rwa [sub_add_cancel] at this

/-- The chain of the outer block raises the degree by at most its number of letters. -/
theorem chainUpO_mem (lam : Idx N M → K) : ∀ (l : List (Idx N M)) (p : Idx N M) (d : ℤ)
    (u : Fock K (DVE N M) 0), u ∈ Fle K (DVE N M) 0 d →
      repE lam (chainUpO K false (p :: l)) u ∈ Fle K (DVE N M) 0 (d + l.length)
  | [], p, d, u, hu => by
    show repE lam 1 u ∈ _
    rw [map_one, Module.End.one_apply, List.length_nil, Nat.cast_zero, add_zero]
    exact hu
  | k :: ks, p, d, u, hu => by
    have ih := chainUpO_mem lam ks k d u hu
    show repE lam (gen K false (.T k p) * chainUpO K false (k :: ks)) u ∈ _
    rw [map_mul, Module.End.mul_apply, repE_gen]
    have h := opLe_ThetaE lam (mat K false (.T k p)) _ _ ih
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact h

/-- **The top term of the action of a chain of the outer block.** -/
theorem chainUpO_top (lam : Idx N M → K) : ∀ (l : List (Idx N M)) (p : Idx N M), N ≤ (p : ℕ) →
    (p :: l).Pairwise (· < ·) →
    ∀ (d : ℤ) (u : Fock K (DVE N M) 0) (Y : Matrix (IdxO N M) (IdxO N M) K)
      (P : MvPolynomial (BVar (DVE N M) 0) K),
      u ∈ Fle K (DVE N M) 0 d → u - ellME Y (ftm P 1) ∈ Fle K (DVE N M) 0 (d - 1) →
        repE lam (chainUpO K false (p :: l)) u - ellME Y (ftm (polUpE K (p :: l) * P) 1)
          ∈ Fle K (DVE N M) 0 (d + l.length - 1)
  | [], p, _, _, d, u, Y, P, _, h => by
    show repE lam 1 u - ellME Y (ftm (1 * P) 1) ∈ _
    rw [map_one, Module.End.one_apply, one_mul, List.length_nil, Nat.cast_zero, add_zero]
    exact h
  | k :: ks, p, hp, hl, d, u, Y, P, hu, h => by
    have hpk : p < k := List.rel_of_pairwise_cons hl List.mem_cons_self
    have hk : N ≤ (k : ℕ) := le_trans hp (le_of_lt (Fin.lt_def.mp hpk))
    obtain ⟨hlow, hev⟩ := outer_letterE (K := K) hp hpk
    have ih := chainUpO_top lam ks k hk hl.of_cons d u Y P hu h
    have hu' := chainUpO_mem lam ks k d u hu
    have et : ellME Y (ftm (polUpE K (p :: k :: ks) * P) 1)
        = ellME (FM K (Matrix.single (some (false, k)) (some (false, p) : IdxO N M) 1))
            (ellME Y (ftm (polUpE K (k :: ks) * P) 1)) := by
      show ellME Y (ftm (lpolME
          (FM K (Matrix.single (some (false, k)) (some (false, p) : IdxO N M) 1))
          * polUpE K (k :: ks) * P) 1) = _
      rw [mul_assoc, ← ellME_ftm hev, ellME_comm_even_apply hev]
    show repE lam (gen K false (.T k p) * chainUpO K false (k :: ks)) u - _ ∈ _
    rw [map_mul, Module.End.mul_apply, repE_gen, ← FM_ff false k p, et]
    have e : ThetaE lam (FM K (Matrix.single (some (false, k)) (some (false, p) : IdxO N M) 1))
          (repE lam (chainUpO K false (k :: ks)) u)
        - ellME (FM K (Matrix.single (some (false, k)) (some (false, p) : IdxO N M) 1))
            (ellME Y (ftm (polUpE K (k :: ks) * P) 1))
        = (ThetaE lam (FM K (Matrix.single (some (false, k)) (some (false, p) : IdxO N M) 1))
              - ellME (FM K (Matrix.single (some (false, k)) (some (false, p) : IdxO N M) 1)))
            (repE lam (chainUpO K false (k :: ks)) u)
          + ellME (FM K (Matrix.single (some (false, k)) (some (false, p) : IdxO N M) 1))
            (repE lam (chainUpO K false (k :: ks)) u
              - ellME Y (ftm (polUpE K (k :: ks) * P) 1)) := by
      rw [LinearMap.sub_apply, map_sub]
      abel
    rw [e]
    have hd : d + (((k :: ks).length : ℕ) : ℤ) - 1 = d + ks.length := by
      rw [List.length_cons]
      push_cast
      ring
    rw [hd]
    refine Submodule.add_mem _ ?_ ?_
    · have := opLe_ThetaE_sub_ellME lam hlow _ _ hu'
      rwa [add_zero] at this
    · have := opLe_ellME
        (FM K (Matrix.single (some (false, k)) (some (false, p) : IdxO N M) 1)) _ _ ih
      rwa [sub_add_cancel] at this

/-! ### The vector of a pair of chains -/

theorem pairwise_gt_sortE (I : Finset ℕ) : (I.sort (· ≥ ·)).Pairwise (· > ·) :=
  ((Finset.pairwise_sort I (· ≥ ·)).and (Finset.sort_nodup I (· ≥ ·))).imp
    fun h => lt_of_le_of_ne h.1 (Ne.symm h.2)

theorem pairwise_lt_sortE (J : Finset (Idx N M)) : (J.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((Finset.pairwise_sort J (· ≤ ·)).and (Finset.sort_nodup J (· ≤ ·))).imp
    fun h => lt_of_le_of_ne h.1 h.2

theorem sort_mem_SeNE {i₀ : IdxO N M} (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {I : Finset ℕ}
    (hI : I ⊆ rowsE M (posE i₀)) : ∀ x ∈ I.sort (· ≥ ·), x ∈ SeNE N M := by
  intro x hx
  have h1 : x ∈ rowsE M (posE i₀) := hI ((Finset.mem_sort _).mp hx)
  rw [rowsE_eq hi] at h1
  exact (Finset.mem_filter.mp h1).1

theorem pairwise_downE {i₀ : IdxO N M} {I : Finset ℕ} (hI : I ⊆ rowsE M (posE i₀)) :
    (posE i₀ :: I.sort (· ≥ ·)).Pairwise (· > ·) := by
  refine List.pairwise_cons.mpr ⟨fun x hx => ?_, pairwise_gt_sortE I⟩
  have h1 : x ∈ rowsE M (posE i₀) := hI ((Finset.mem_sort _).mp hx)
  exact (Finset.mem_Ico.mp h1).2

theorem pairwise_upE {e : Idx N M} {J : Finset (Idx N M)} (hJ : J ⊆ colsE e) :
    (e :: J.sort (· ≤ ·)).Pairwise (· < ·) := by
  refine List.pairwise_cons.mpr ⟨fun k hk => ?_, pairwise_lt_sortE J⟩
  exact (Finset.mem_filter.mp (hJ ((Finset.mem_sort _).mp hk))).2

/-- The last vector of the inner chain lies in the inner block. -/
theorem lastI_mem_SeE {i₀ : IdxO N M} (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {I : Finset ℕ}
    (hI : I ⊆ rowsE M (posE i₀)) :
    (atE ((I.sort (· ≥ ·)).getLastD (posE i₀)) : IdxO N M) ∈ (SeE : Finset (IdxO N M)) :=
  atE_mem_SeE (getLastD_indE (fun n => n ∈ SeNE N M) _ _ (posE_mem_SeN hi) (sort_mem_SeNE hi hI))

/-- The last position of the outer chain is an `ε`. -/
theorem lastJ_ge_N {e : Idx N M} (he : N ≤ (e : ℕ)) {J : Finset (Idx N M)} (hJ : J ⊆ colsE e) :
    N ≤ (((J.sort (· ≤ ·)).getLastD e : Idx N M) : ℕ) :=
  getLastD_indE (fun k : Idx N M => N ≤ (k : ℕ)) _ _ he fun _ hk =>
    le_trans he (le_of_lt (Fin.lt_def.mp
      (Finset.mem_filter.mp (hJ ((Finset.mem_sort _).mp hk))).2))

/-- The vector of the term `(I, J)` has degree at most `|I| + |J| + 1`. -/
theorem chainPairVecE_mem (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) (e : Idx N M) {I : Finset ℕ}
    (hI : I ⊆ rowsE M (posE i₀)) (J : Finset (Idx N M)) :
    chainPairVecE lam i₀ e I J ∈ Fle K (DVE N M) 0 ((I.card : ℤ) + J.card + 1) := by
  unfold chainPairVecE
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    repE_FO lam (SeE_ne_none (lastI_mem_SeE hi hI)) (Option.some_ne_none _)]
  have h0 := opLe_ThetaE lam (FM K (Matrix.single (atE ((I.sort (· ≥ ·)).getLastD (posE i₀)))
    (some (false, (J.sort (· ≤ ·)).getLastD e) : IdxO N M) 1)) 0 vac vac_mem_Fle
  have h1 := chainUpO_mem lam (J.sort (· ≤ ·)) e _ _ h0
  have h2 := chainDownE_mem lam (I.sort (· ≥ ·)) (posE i₀) (posE_mem_SeN hi)
    (sort_mem_SeNE hi hI) _ _ h1
  rw [Finset.length_sort, Finset.length_sort] at h2
  have e2 : (0 : ℤ) + 1 + (J.card : ℤ) + (I.card : ℤ) = (I.card : ℤ) + J.card + 1 := by ring
  rw [e2] at h2
  exact h2

/-- **The top term of the vector of the term `(I, J)`**: modulo degree `|I| + |J|`, it is the
creation part of the odd letter applied to the product of the linear polynomials of the even
letters. -/
theorem chainPairVecE_top (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {e : Idx N M} (he : N ≤ (e : ℕ)) {I : Finset ℕ}
    (hI : I ⊆ rowsE M (posE i₀)) {J : Finset (Idx N M)} (hJ : J ⊆ colsE e) :
    chainPairVecE lam i₀ e I J
        - ellME (FM K (Matrix.single (atE ((I.sort (· ≥ ·)).getLastD (posE i₀)))
            (some (false, (J.sort (· ≤ ·)).getLastD e) : IdxO N M) 1))
          (ftm (polDownE K N M (posE i₀ :: I.sort (· ≥ ·)) * polUpE K (e :: J.sort (· ≤ ·))) 1)
      ∈ Fle K (DVE N M) 0 ((I.card : ℤ) + J.card) := by
  have hx := lastI_mem_SeE hi hI
  have hk := lastJ_ge_N he hJ
  obtain ⟨hY, -, -⟩ := odd_letterE (K := K) hx hk
  unfold chainPairVecE
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    repE_FO lam (SeE_ne_none hx) (Option.some_ne_none _)]
  have h0 := opLe_ThetaE lam (FM K (Matrix.single (atE ((I.sort (· ≥ ·)).getLastD (posE i₀)))
    (some (false, (J.sort (· ≤ ·)).getLastD e) : IdxO N M) 1)) 0 vac vac_mem_Fle
  have h0' := opLe_ThetaE_sub_ellME lam hY 0 vac vac_mem_Fle
  rw [LinearMap.sub_apply] at h0'
  have h0'' : ThFE lam (atE ((I.sort (· ≥ ·)).getLastD (posE i₀)))
        (some (false, (J.sort (· ≤ ·)).getLastD e)) vac
      - ellME (FM K (Matrix.single (atE ((I.sort (· ≥ ·)).getLastD (posE i₀)))
          (some (false, (J.sort (· ≤ ·)).getLastD e) : IdxO N M) 1)) (ftm 1 1)
      ∈ Fle K (DVE N M) 0 (0 + 1 - 1) := by
    rw [show (0 : ℤ) + 1 - 1 = 0 + 0 by norm_num]
    exact h0'
  have h1 := chainUpO_top lam (J.sort (· ≤ ·)) e he (pairwise_upE hJ) _ _ _ 1 h0 h0''
  have h1m := chainUpO_mem lam (J.sort (· ≤ ·)) e _ _ h0
  have h2 := chainDownE_top lam (I.sort (· ≥ ·)) (posE i₀) (posE_mem_SeN hi)
    (sort_mem_SeNE hi hI) (pairwise_downE hI) _ _ _ _ h1m h1
  rw [mul_one, Finset.length_sort, Finset.length_sort] at h2
  have e2 : (0 : ℤ) + 1 + (J.card : ℤ) + (I.card : ℤ) - 1 = (I.card : ℤ) + J.card := by ring
  rw [e2] at h2
  exact h2

/-! ### The top term of the chain-sum vector -/

theorem repE_chainE_vac (lam : Idx N M → K) (i₀ : IdxO N M) (e : Idx N M) :
    repE lam (chainE lam i₀ e) vac
      = ∑ I ∈ (rowsE M (posE i₀)).powerset, ∑ J ∈ (colsE e).powerset,
          ((∏ n ∈ rowsE M (posE i₀) \ I, (ellE lam i₀ - ellE lam (atE n)))
            * ∏ k ∈ colsE e \ J, (lam e - lam k + (((k : ℕ) : K) - ((e : ℕ) : K))))
          • chainPairVecE lam i₀ e I J := by
  unfold chainE chainPairVecE
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, LinearMap.smul_apply]

/-- The chain-sum vector has degree at most `|R| + |C| + 1`. -/
theorem repE_chainE_mem (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) (e : Idx N M) :
    repE lam (chainE lam i₀ e) vac
      ∈ Fle K (DVE N M) 0 (((rowsE M (posE i₀)).card : ℤ) + (colsE e).card + 1) := by
  rw [repE_chainE_vac]
  refine Submodule.sum_mem _ fun I hI => Submodule.sum_mem _ fun J hJ => ?_
  have hI' := Finset.mem_powerset.mp hI
  refine Submodule.smul_mem _ _ (Fle_mono ?_ (chainPairVecE_mem lam hi e hI' J))
  have h1 := Finset.card_le_card hI'
  have h2 := Finset.card_le_card (Finset.mem_powerset.mp hJ)
  omega

/-- **The top term of the chain-sum vector.** Only the term `(R, C)` of the full chains reaches the
degree `|R| + |C| + 1`; modulo degree `|R| + |C|` the vector is the top vector of that term. -/
theorem repE_chainE_top (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {e : Idx N M} (he : N ≤ (e : ℕ)) :
    repE lam (chainE lam i₀ e) vac
        - ellME (FM K (Matrix.single
            (atE (((rowsE M (posE i₀)).sort (· ≥ ·)).getLastD (posE i₀)))
            (some (false, ((colsE e).sort (· ≤ ·)).getLastD e) : IdxO N M) 1))
          (ftm (polDownE K N M (posE i₀ :: (rowsE M (posE i₀)).sort (· ≥ ·))
            * polUpE K (e :: (colsE e).sort (· ≤ ·))) 1)
      ∈ Fle K (DVE N M) 0 (((rowsE M (posE i₀)).card : ℤ) + (colsE e).card) := by
  classical
  set R := rowsE M (posE i₀) with hR
  set C := colsE e with hC
  set T := ellME (FM K (Matrix.single (atE ((R.sort (· ≥ ·)).getLastD (posE i₀)))
      (some (false, (C.sort (· ≤ ·)).getLastD e) : IdxO N M) 1))
    (ftm (polDownE K N M (posE i₀ :: R.sort (· ≥ ·)) * polUpE K (e :: C.sort (· ≤ ·))) 1) with hT
  have hsum : ∑ I ∈ R.powerset, ∑ J ∈ C.powerset, (if I = R ∧ J = C then T else 0) = T := by
    rw [Finset.sum_eq_single R]
    · rw [Finset.sum_eq_single C]
      · rw [ite_pos' ⟨rfl, rfl⟩]
      · intro J _ hJ
        rw [ite_neg' (fun h => hJ h.2)]
      · intro h
        exact absurd (Finset.mem_powerset_self C) h
    · intro I _ hI
      exact Finset.sum_eq_zero fun J _ => ite_neg' (fun h => hI h.1) _ _
    · intro h
      exact absurd (Finset.mem_powerset_self R) h
  rw [repE_chainE_vac, ← hsum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun I hI => ?_
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun J hJ => ?_
  have hI' := Finset.mem_powerset.mp hI
  have hJ' := Finset.mem_powerset.mp hJ
  by_cases h : I = R ∧ J = C
  · rw [ite_pos' h, h.1, h.2, Finset.sdiff_self, Finset.sdiff_self, Finset.prod_empty,
      Finset.prod_empty, mul_one, one_smul, hT]
    exact chainPairVecE_top lam hi he (subset_refl _) (subset_refl _)
  · rw [ite_neg' h, sub_zero]
    refine Submodule.smul_mem _ _ (Fle_mono ?_ (chainPairVecE_mem lam hi e hI' J))
    have h1 := Finset.card_le_card hI'
    have h2 := Finset.card_le_card hJ'
    have e1 : R.card = (rowsE M (posE i₀)).card := rfl
    have e2 : C.card = (colsE e).card := rfl
    by_cases hIR : I = R
    · have hJC : J ≠ C := fun h' => h ⟨hIR, h'⟩
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hJ', hJC⟩)
      omega
    · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hI', hIR⟩)
      omega

/-- **The chain-sum vector has degree exactly `|R| + |C| + 1`**: it does not lie in
`Fle (|R| + |C|)`. -/
theorem repE_chainE_not_mem_Fle [CharZero K] (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {e : Idx N M} (he : N ≤ (e : ℕ)) :
    repE lam (chainE lam i₀ e) vac
      ∉ Fle K (DVE N M) 0 (((rowsE M (posE i₀)).card : ℤ) + (colsE e).card) := by
  have hx := lastI_mem_SeE hi (subset_refl (rowsE M (posE i₀)))
  have hk := lastJ_ge_N he (subset_refl (colsE e))
  obtain ⟨-, hodd, hone⟩ := odd_letterE (K := K) hx hk
  have hP : (polDownE K N M (posE i₀ :: (rowsE M (posE i₀)).sort (· ≥ ·))
      * polUpE K (e :: (colsE e).sort (· ≤ ·))).IsHomogeneous
        ((rowsE M (posE i₀)).card + (colsE e).card) := by
    have h := (polDownE_isHomogeneous (K := K) (N := N) (M := M)
      ((rowsE M (posE i₀)).sort (· ≥ ·)) (posE i₀)).mul
      (polUpE_isHomogeneous (K := K) ((colsE e).sort (· ≤ ·)) e)
    rwa [Finset.length_sort, Finset.length_sort] at h
  have hP0 : polDownE K N M (posE i₀ :: (rowsE M (posE i₀)).sort (· ≥ ·))
      * polUpE K (e :: (colsE e).sort (· ≤ ·)) ≠ 0 :=
    mul_ne_zero
      (polDownE_ne_zero _ _ (posE_mem_SeN hi) (sort_mem_SeNE hi (subset_refl _)))
      (polUpE_ne_zero _ _ he (pairwise_upE (subset_refl _)))
  intro hw
  have h2 := Submodule.sub_mem _ hw (repE_chainE_top lam hi he)
  rw [sub_sub_cancel] at h2
  have h4 := d_Fle (K := K) ((posVE (atE (((rowsE M (posE i₀)).sort (· ≥ ·)).getLastD (posE i₀))),
    posVE (some (false, ((colsE e).sort (· ≤ ·)).getLastD e) : IdxO N M)) : Var (DVE N M) 0) _ h2
  rw [Submodule.mem_comap, d_ellME_ftm _ hodd, hone, one_smul, ← Nat.cast_add] at h4
  exact hP0 (eq_zero_of_isHomogeneous_of_mem_Fle _ _ hP h4)

/-- **The chain-sum element of (II) does not annihilate the vacuum of the model.** -/
theorem repE_chainE_ne_zero [CharZero K] (lam : Idx N M → K) {i₀ : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) {e : Idx N M} (he : N ≤ (e : ℕ)) :
    repE lam (chainE lam i₀ e) vac ≠ 0 := fun h0 => by
  have h := repE_chainE_not_mem_Fle lam hi he
  rw [h0] at h
  exact h (Submodule.zero_mem _)

end OddSingularVector
