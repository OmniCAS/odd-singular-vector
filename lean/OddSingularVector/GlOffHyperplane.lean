/-
Off the hyperplane there is no singular vector of weight `λ - β` for `gl(m|n)`
(`Challenge/GlOffHyperplane.lean`), by the Casimir argument.

* `casGL`: the Casimir element `Ω = ∑_{i,j} (-1)^{|j|} E_{i,j} E_{j,i}` of `U(gl(m|n))`; it commutes
  with every `E_{k,l}` (`casGL_comm`: the commutator is a sum of four double sums with a Kronecker
  delta, which cancel in pairs by a sign identity, `sgn_key`), hence it is central
  (`casGL_comm_all`).
* On a vector of weight `μ` annihilated by `n⁺`, `Ω` acts by the scalar `HvalGL μ`
  (`casGL_smul_of_primitive`); so on `M(λ) = U(gl(m|n)) v_λ⁺` it acts by `HvalGL λ`.
* `HvalGL λ - HvalGL (λ - β) = 2 (λ_p + λ_q + (m - p) - (q - m + 1))`, twice the left-hand side of
  `Atypical` (`HvalGL_sub`; the linear part is a signed count of the positions strictly between
  `p` and `q`, `sum_sgIdx_between`).
* Hence a vector of `M(λ)` of weight `λ - β` annihilated by `n⁺` is zero when `λ` is not
  `β`-atypical (`primitive_eq_zero_off`), and every homomorphism `M(λ - β) → M(λ)` is zero
  (`hom_eq_zero_off`). Characteristic zero is used to divide by `2`.
-/
import OddSingularVector.Model.Unique

namespace OddSingularVector

open Finset

universe u v

variable {K : Type u} [Field K] {m n : ℕ}

variable (K) in
/-- `(-1)^{|i|}`: `1` for the even positions `i < m`, `-1` for the odd ones. -/
def sgIdx (i : Idx m n) : K := if (i : ℕ) < m then 1 else -1

variable (K m n) in
/-- The Casimir element `Ω = ∑_{i,j} (-1)^{|j|} E_{i,j} E_{j,i}` of `U(gl(m|n))`. -/
def casGL : U K m n := ∑ i : Idx m n, ∑ j : Idx m n, sgIdx K j • (E K i j * E K j i)

theorem sgn_swap12 (i j k l : Idx m n) : sgn K j i k l = sgn K i j k l := by
  unfold sgn
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m <;> simp [hi, hj]

theorem sgn_key (i k l : Idx m n) :
    sgIdx K k * sgn K k i k l = sgIdx K l * sgn K l i k l := by
  unfold sgIdx sgn
  by_cases hi : (i : ℕ) < m <;> by_cases hk : (k : ℕ) < m <;> by_cases hl : (l : ℕ) < m <;>
    simp [hi, hk, hl]

/-- One term of `[Ω, E_{k,l}]`. -/
theorem cas_term (i j k l : Idx m n) :
    E K i j * E K j i * E K k l - E K k l * (E K i j * E K j i)
      = sgn K j i k l • (if j = k then E K i l * E K j i else 0)
        - (if l = i then E K k j * E K j i else 0)
        + (if i = k then E K i j * E K j l else 0)
        - sgn K j i k l • (if l = j then E K i j * E K k i else 0) := by
  have e1 := E_mul_E (K := K) j i k l
  have e2 := E_mul_E (K := K) i j k l
  rw [← sgn_swap12 i j k l] at e2
  have hA : E K i j * E K j i * E K k l
      = sgn K j i k l • (E K i j * E K k l * E K j i)
        + (if i = k then E K i j * E K j l else 0)
        - sgn K j i k l • (if l = j then E K i j * E K k i else 0) := by
    rw [mul_assoc, e1]
    simp only [mul_add, mul_sub, mul_smul_comm, mul_ite, mul_zero, mul_assoc]
  have hB : E K i j * E K k l * E K j i
      = sgn K j i k l • (E K k l * (E K i j * E K j i))
        + (if j = k then E K i l * E K j i else 0)
        - sgn K j i k l • (if l = i then E K k j * E K j i else 0) := by
    rw [e2]
    simp only [add_mul, sub_mul, smul_mul_assoc, ite_mul, zero_mul, mul_assoc]
  rw [hA, hB]
  rcases sgn_eq_one_or (K := K) j i k l with h | h <;> rw [h] <;>
    simp only [one_smul, neg_smul, smul_add, smul_sub, smul_neg, neg_neg] <;> abel

theorem casGL_comm (k l : Idx m n) : casGL K m n * E K k l = E K k l * casGL K m n := by
  rw [← sub_eq_zero]
  have e : casGL K m n * E K k l - E K k l * casGL K m n
      = ∑ i : Idx m n, ∑ j : Idx m n,
          sgIdx K j • (E K i j * E K j i * E K k l - E K k l * (E K i j * E K j i)) := by
    simp only [casGL, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_sub_distrib, smul_sub]
  rw [e]
  simp only [cas_term, smul_sub, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    smul_ite, smul_zero, smul_smul]
  -- the four double sums with a Kronecker delta
  have s1 : ∑ i : Idx m n, ∑ j : Idx m n,
      (if j = k then (sgIdx K j * sgn K j i k l) • (E K i l * E K j i) else 0)
      = ∑ i : Idx m n, (sgIdx K k * sgn K k i k l) • (E K i l * E K k i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have s4 : ∑ i : Idx m n, ∑ j : Idx m n,
      (if l = j then (sgIdx K j * sgn K j i k l) • (E K i j * E K k i) else 0)
      = ∑ i : Idx m n, (sgIdx K l * sgn K l i k l) • (E K i l * E K k i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have s2 : ∑ i : Idx m n, ∑ j : Idx m n,
      (if l = i then sgIdx K j • (E K k j * E K j i) else 0)
      = ∑ j : Idx m n, sgIdx K j • (E K k j * E K j l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have s3 : ∑ i : Idx m n, ∑ j : Idx m n,
      (if i = k then sgIdx K j • (E K i j * E K j l) else 0)
      = ∑ j : Idx m n, sgIdx K j • (E K k j * E K j l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [s1, s2, s3, s4]
  simp only [sub_add_cancel]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun i _ => by rw [sgn_key, sub_self]

/-- `Ω` is central. -/
theorem casGL_comm_all (x : U K m n) : casGL K m n * x = x * casGL K m n := by
  induction x using U_induction with
  | h0 c => rw [Algebra.commutes]
  | h1 i j => exact casGL_comm i j
  | hmul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  | hadd x y hx hy => rw [mul_add, add_mul, hx, hy]

variable (K) in
/-- The scalar by which `Ω` acts on a vector of weight `μ` annihilated by `n⁺`. -/
def HvalGL (mu : Idx m n → K) : K :=
  ∑ i : Idx m n, ∑ j : Idx m n, sgIdx K j *
    (if i = j then mu i * mu i else if i < j then mu i - sgn K i j j i * mu j else 0)

section Module

variable {M : Type v} [AddCommGroup M] [Module (U K m n) M] [Module K M]
  [IsScalarTower K (U K m n) M]

/-- On a vector of weight `μ` annihilated by `n⁺`, `Ω` acts by `HvalGL μ`. -/
theorem casGL_smul_of_primitive {mu : Idx m n → K} {w : M} (hw : IsPrimitive K m n w)
    (hwt : HasWeight K mu w) : casGL K m n • w = HvalGL K mu • w := by
  rw [hasWeight_iff] at hwt
  have term : ∀ i j : Idx m n, E K i j • E K j i • w
      = (if i = j then mu i * mu i else if i < j then mu i - sgn K i j j i * mu j else 0) • w := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, hwt i, smul_comm', hwt i, smul_smul]
    · rw [if_neg hij]
      by_cases hlt : i < j
      · rw [if_pos hlt, E_smul_E_smul, hw i j hlt, smul_zero, smul_zero, zero_add,
          if_pos rfl, if_pos rfl, hwt i, hwt j, smul_smul, sub_smul]
      · rw [if_neg hlt, zero_smul]
        have hji : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
        rw [hw j i hji, smul_zero]
  unfold casGL HvalGL
  simp only [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_assoc, mul_smul, term, smul_smul]

end Module

/-- `∑_{p < j < q} (-1)^{|j|} = (m - 1 - p) - (q - m)`. -/
theorem sum_sgIdx_between (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ)) :
    ∑ j : Idx m n, (if p < j ∧ j < q then sgIdx K j else 0)
      = ((m : K) - ((p : ℕ) : K) - 1) - (((q : ℕ) : K) - (m : K)) := by
  have e : ∀ j : Idx m n, (if p < j ∧ j < q then sgIdx K j else 0)
      = (fun k : ℕ => if (p : ℕ) < k ∧ k < (q : ℕ) then (if k < m then (1 : K) else -1) else 0) j := by
    intro j
    simp only [sgIdx, Fin.lt_def]
  rw [Finset.sum_congr rfl fun j _ => e j, Fin.sum_univ_eq_sum_range
    (fun k : ℕ => if (p : ℕ) < k ∧ k < (q : ℕ) then (if k < m then (1 : K) else -1) else 0) (m + n)]
  rw [← Finset.sum_filter]
  have hf : (Finset.range (m + n)).filter (fun k => (p : ℕ) < k ∧ k < (q : ℕ))
      = Finset.Ico ((p : ℕ) + 1) (q : ℕ) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have := q.isLt
    omega
  rw [hf, ← Finset.sum_Ico_consecutive _ (show (p : ℕ) + 1 ≤ m by omega) hq]
  have h1 : ∑ k ∈ Finset.Ico ((p : ℕ) + 1) m, (if k < m then (1 : K) else -1)
      = ∑ k ∈ Finset.Ico ((p : ℕ) + 1) m, (1 : K) :=
    Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_Ico.mp hk).2]
  have h2 : ∑ k ∈ Finset.Ico m (q : ℕ), (if k < m then (1 : K) else -1)
      = ∑ k ∈ Finset.Ico m (q : ℕ), (-1 : K) :=
    Finset.sum_congr rfl fun k hk => by rw [if_neg (not_lt.mpr (Finset.mem_Ico.mp hk).1)]
  rw [h1, h2, Finset.sum_const, Finset.sum_const, Nat.card_Ico, Nat.card_Ico, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, mul_neg_one, Nat.cast_sub (by omega), Nat.cast_sub hq, Nat.cast_add,
    Nat.cast_one]
  ring


theorem sgIdx_mul_sgn (i j : Idx m n) : sgIdx K j * sgn K i j j i = sgIdx K i := by
  unfold sgIdx sgn
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m <;> simp [hi, hj]

/-- `HvalGL μ = ∑_i (-1)^{|i|} μ_i² + ∑_{i < j} ((-1)^{|j|} μ_i - (-1)^{|i|} μ_j)`. -/
theorem HvalGL_eq (mu : Idx m n → K) :
    HvalGL K mu = ∑ i : Idx m n, sgIdx K i * (mu i * mu i)
      + ∑ i : Idx m n, ∑ j : Idx m n,
          (if i < j then sgIdx K j * mu i - sgIdx K i * mu j else 0) := by
  have e : ∀ i j : Idx m n, sgIdx K j *
      (if i = j then mu i * mu i else if i < j then mu i - sgn K i j j i * mu j else 0)
      = (if i = j then sgIdx K i * (mu i * mu i) else 0)
        + (if i < j then sgIdx K j * mu i - sgIdx K i * mu j else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg hij, if_neg hij, zero_add]
      by_cases hlt : i < j
      · rw [if_pos hlt, if_pos hlt, mul_sub, ← mul_assoc, sgIdx_mul_sgn]
      · rw [if_neg hlt, if_neg hlt, mul_zero]
  unfold HvalGL
  simp only [e, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem sgIdx_of_lt {i : Idx m n} (h : (i : ℕ) < m) : sgIdx K i = 1 := if_pos h

theorem sgIdx_of_ge {i : Idx m n} (h : m ≤ (i : ℕ)) : sgIdx K i = -1 := if_neg (not_lt.mpr h)

/-- **The difference of the Casimir scalars** is twice the left-hand side of `Atypical`. -/
theorem HvalGL_sub (lam : Idx m n → K) {p q : Idx m n} (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ)) :
    HvalGL K lam - HvalGL K (shift lam p q)
      = 2 * (lam p + lam q + ((m : K) - ((p : ℕ) : K)) - (((q : ℕ) : K) - (m : K) + 1)) := by
  have hpq : p ≠ q := fun h => by rw [h] at hp; omega
  set d : Idx m n → K := fun i => (if i = p then 1 else 0) - (if i = q then 1 else 0) with hd
  have hs : ∀ i, shift lam p q i = lam i - d i := by
    intro i
    simp only [shift, hd]
    ring
  rw [HvalGL_eq, HvalGL_eq]
  simp only [hs]
  -- the diagonal part
  have hA : ∑ i : Idx m n, sgIdx K i * (lam i * lam i)
      - ∑ i : Idx m n, sgIdx K i * ((lam i - d i) * (lam i - d i)) = 2 * lam p + 2 * lam q := by
    rw [← Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_add p q hpq]
    · simp only [hd, ↓reduceIte, hpq, Ne.symm hpq, sgIdx_of_lt hp, sgIdx_of_ge hq]
      ring
    · rintro c ⟨hcp, hcq⟩
      simp only [hd, hcp, hcq, ↓reduceIte]
      ring
  -- the off-diagonal part
  have hB : ∑ i : Idx m n, ∑ j : Idx m n, (if i < j then sgIdx K j * lam i - sgIdx K i * lam j else 0)
      - ∑ i : Idx m n, ∑ j : Idx m n,
          (if i < j then sgIdx K j * (lam i - d i) - sgIdx K i * (lam j - d j) else 0)
      = 2 * (((m : K) - ((p : ℕ) : K) - 1) - (((q : ℕ) : K) - (m : K))) := by
    rw [← Finset.sum_sub_distrib]
    have e1 : ∀ i : Idx m n, ∑ j : Idx m n, (if i < j then sgIdx K j * lam i - sgIdx K i * lam j else 0)
        - ∑ j : Idx m n, (if i < j then sgIdx K j * (lam i - d i) - sgIdx K i * (lam j - d j) else 0)
        = ∑ j : Idx m n, ((if i < j then sgIdx K j * d i else 0) - (if i < j then sgIdx K i * d j else 0)) := by
      intro i
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    simp only [e1, Finset.sum_sub_distrib]
    -- the first sum: `∑_{j > p} - ∑_{j > q}`
    have f1 : ∑ i : Idx m n, ∑ j : Idx m n, (if i < j then sgIdx K j * d i else 0)
        = ∑ j : Idx m n, (if p < j then sgIdx K j else 0) - ∑ j : Idx m n, (if q < j then sgIdx K j else 0) := by
      have : ∀ i : Idx m n, ∑ j : Idx m n, (if i < j then sgIdx K j * d i else 0)
          = d i * ∑ j : Idx m n, (if i < j then sgIdx K j else 0) := by
        intro i
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl fun i _ => this i]
      simp only [hd, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    -- the second sum: `∑_{i < p} - ∑_{i < q}`
    have f2 : ∑ i : Idx m n, ∑ j : Idx m n, (if i < j then sgIdx K i * d j else 0)
        = ∑ i : Idx m n, (if i < p then sgIdx K i else 0) - ∑ i : Idx m n, (if i < q then sgIdx K i else 0) := by
      rw [Finset.sum_comm]
      have : ∀ j : Idx m n, ∑ i : Idx m n, (if i < j then sgIdx K i * d j else 0)
          = d j * ∑ i : Idx m n, (if i < j then sgIdx K i else 0) := by
        intro j
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl fun i _ => this i]
      simp only [hd, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [f1, f2, ← sum_sgIdx_between p q hp hq]
    -- pointwise: the coefficient of `(-1)^{|j|}` is `2 [p < j < q] + [j = p] + [j = q]`
    have pt : ∀ j : Idx m n, (if p < j then sgIdx K j else 0) - (if q < j then sgIdx K j else 0)
        - ((if j < p then sgIdx K j else 0) - (if j < q then sgIdx K j else 0))
        = 2 * (if p < j ∧ j < q then sgIdx K j else 0)
          + ((if j = p then sgIdx K j else 0) + (if j = q then sgIdx K j else 0)) := by
      intro j
      have hpq' : (p : ℕ) < q := by omega
      rcases lt_trichotomy (j : ℕ) p with h | h | h
      · have h1 : ¬ p < j := fun e => by rw [Fin.lt_def] at e; omega
        have h2 : ¬ q < j := fun e => by rw [Fin.lt_def] at e; omega
        have h3 : j < p := Fin.lt_def.mpr h
        have h4 : j < q := Fin.lt_def.mpr (by omega)
        have h5 : ¬ (p < j ∧ j < q) := fun e => h1 e.1
        have h6 : j ≠ p := fun e => by rw [e] at h; omega
        have h7 : j ≠ q := fun e => by rw [e] at h; omega
        simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, false_and, and_false, true_and, and_true]
        ring
      · have hj : j = p := Fin.ext h
        subst hj
        have h2 : ¬ j < j := lt_irrefl j
        have h4 : j < q := Fin.lt_def.mpr hpq'
        have h2' : ¬ q < j := fun e => by rw [Fin.lt_def] at e; omega
        have h7 : j ≠ q := hpq
        simp only [h2, h4, h2', h7, false_and, ↓reduceIte, false_and, and_false, true_and, and_true]
        ring
      · rcases lt_trichotomy (j : ℕ) q with h' | h' | h'
        · have h1 : p < j := Fin.lt_def.mpr h
          have h2 : ¬ q < j := fun e => by rw [Fin.lt_def] at e; omega
          have h3 : ¬ j < p := fun e => by rw [Fin.lt_def] at e; omega
          have h4 : j < q := Fin.lt_def.mpr h'
          have h6 : j ≠ p := fun e => by rw [e] at h; omega
          have h7 : j ≠ q := fun e => by rw [e] at h'; omega
          simp only [h1, h2, h3, h4, h6, h7, and_self, ↓reduceIte, false_and, and_false, true_and, and_true]
          ring
        · have hj : j = q := Fin.ext h'
          subst hj
          have h1 : p < j := Fin.lt_def.mpr h
          have h2 : ¬ j < j := lt_irrefl j
          have h3 : ¬ j < p := fun e => by rw [Fin.lt_def] at e; omega
          have h6 : j ≠ p := fun e => hpq e.symm
          simp only [h1, h2, h3, h6, and_false, ↓reduceIte, false_and, and_false, true_and, and_true]
          ring
        · have h1 : p < j := Fin.lt_def.mpr h
          have h2 : q < j := Fin.lt_def.mpr h'
          have h3 : ¬ j < p := fun e => by rw [Fin.lt_def] at e; omega
          have h4 : ¬ j < q := fun e => by rw [Fin.lt_def] at e; omega
          have h6 : j ≠ p := fun e => by rw [e] at h; omega
          have h7 : j ≠ q := fun e => by rw [e] at h'; omega
          simp only [h1, h2, h3, h4, h6, h7, and_false, ↓reduceIte, false_and, and_false, true_and, and_true]
          ring
    rw [show ∀ (A B C D : Idx m n → K), ((∑ j, A j) - ∑ j, B j) - ((∑ j, C j) - ∑ j, D j)
        = ∑ j, ((A j - B j) - (C j - D j)) from fun A B C D => by
          simp only [Finset.sum_sub_distrib]]
    rw [Finset.sum_congr rfl fun j _ => pt j]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), sgIdx_of_lt hp,
      sgIdx_of_ge hq]
    ring
  linear_combination hA + hB

/-! ### The statements -/

/-- **Off the hyperplane there is no singular vector of weight `λ - β`.** -/
theorem primitive_eq_zero_off [CharZero K] (lam : Idx m n → K) {p q : Idx m n}
    (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ)) (hat : ¬ Atypical lam p q) {w : Verma lam}
    (hw : IsPrimitive K m n w) (hwt : HasWeight K (shift lam p q) w) : w = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : U K m n, w = u • hwv lam := by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    refine ⟨u, ?_⟩
    unfold hwv
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have h1 : casGL K m n • w = HvalGL K lam • w := by
    rw [hu, ← mul_smul, casGL_comm_all, mul_smul,
      casGL_smul_of_primitive (isPrimitive_hwv lam) (hasWeight_hwv lam), smul_comm']
  have h2 := casGL_smul_of_primitive hw hwt
  have h3 : (HvalGL K lam - HvalGL K (shift lam p q)) • w = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  rw [HvalGL_sub lam hp hq] at h3
  rcases smul_eq_zero.mp h3 with h | h
  · exact absurd ((mul_eq_zero.mp h).resolve_left two_ne_zero) hat
  · exact h

/-- **Off the hyperplane `Hom_g(M(λ - β), M(λ)) = 0`.** -/
theorem hom_eq_zero_off [CharZero K] (lam : Idx m n → K) {p q : Idx m n}
    (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ)) (hat : ¬ Atypical lam p q)
    (f : Verma (shift lam p q) →ₗ[U K m n] Verma lam) : f = 0 := by
  have hf : f (hwv (shift lam p q)) = 0 := by
    refine primitive_eq_zero_off lam hp hq hat ?_ ?_
    · intro i j hij
      rw [← map_smul, isPrimitive_hwv _ i j hij, map_zero]
    · intro i
      rw [← map_smul, hasWeight_hwv _ i, map_smul]
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have e : (Submodule.Quotient.mk a : Verma (shift lam p q)) = a • hwv (shift lam p q) := by
    unfold hwv
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [e, map_smul, hf, smul_zero, LinearMap.zero_apply]

end OddSingularVector
