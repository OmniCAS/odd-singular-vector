/-
The element `S_{-β}` of formula (7) as the end of a recursion.

For a function `c` on positions and a position `p`, put

  `HH c p [] x = E_{x,p}`,   `HH c p (r :: L) x = c r • HH c p L x + E_{x,r} * HH c p L r`.

Then, for every finite set `A` of positions, the sum over the subsets `J` of `A` of
`(∏_{r ∈ A \ J} c r) • E_{x,j_k} ⋯ E_{j_1,p}` is `HH c p L x`, `L` the decreasing list of `A`
(`sum_powerset_chainProd`). In particular `S lam p q = HH c p L q` with `L = q-1, …, p+1`
(`S_eq_HH`).
-/
import OddSingularVector.Basic

namespace OddSingularVector

universe u

variable {K : Type u} [Field K] {m n : ℕ}

/-- The recursion: `HH c p L x` for a list `L` of positions (the most recent one first). -/
def HH (c : Idx m n → K) (p : Idx m n) : List (Idx m n) → Idx m n → U K m n
  | [], x => E K x p
  | r :: L, x => c r • HH c p L x + E K x r * HH c p L r

@[simp] theorem HH_nil (c : Idx m n → K) (p x : Idx m n) : HH c p [] x = E K x p := rfl

@[simp] theorem HH_cons (c : Idx m n → K) (p r : Idx m n) (L : List (Idx m n)) (x : Idx m n) :
    HH c p (r :: L) x = c r • HH c p L x + E K x r * HH c p L r := rfl

theorem chainProd_cons_cons (a b : Idx m n) (l : List (Idx m n)) :
    chainProd K (a :: b :: l) = E K a b * chainProd K (b :: l) := rfl

/-- The sum over the subsets of `A` is the recursion along the decreasing list of `A`. -/
theorem sum_powerset_chainProd (c : Idx m n → K) (p : Idx m n) (A : Finset (Idx m n)) :
    ∀ x : Idx m n,
      ∑ J ∈ A.powerset, (∏ r ∈ A \ J, c r) • chainProd K (x :: (J.sort (· ≥ ·) ++ [p]))
        = HH c p (A.sort (· ≥ ·)) x := by
  induction A using Finset.induction_on_max with
  | empty =>
    intro x
    simp [chainProd]
  | insert a A ha ih =>
    intro x
    have haA : a ∉ A := fun h => lt_irrefl a (ha a h)
    have hsortA : (insert a A).sort (· ≥ ·) = a :: A.sort (· ≥ ·) :=
      Finset.sort_insert (r := (· ≥ ·)) (fun b hb => (ha b hb).le) haA
    rw [Finset.sum_powerset_insert haA, hsortA, HH_cons, ← ih x, ← ih a, Finset.smul_sum,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun J hJ => ?_
      have hJA : J ⊆ A := Finset.mem_powerset.mp hJ
      have haJ : a ∉ J := fun h => haA (hJA h)
      rw [Finset.insert_sdiff_of_notMem _ haJ, Finset.prod_insert (by simp [haA]), mul_smul]
    · refine Finset.sum_congr rfl fun J hJ => ?_
      have hJA : J ⊆ A := Finset.mem_powerset.mp hJ
      have haJ : a ∉ J := fun h => haA (hJA h)
      have hsortJ : (insert a J).sort (· ≥ ·) = a :: J.sort (· ≥ ·) :=
        Finset.sort_insert (r := (· ≥ ·)) (fun b hb => (ha b (hJA hb)).le) haJ
      have hsd : insert a A \ insert a J = A \ J := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (Or.inl h1) h2
          · exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨Or.inr h1, ?_⟩
          rintro (h | h)
          · exact haA (h ▸ h1)
          · exact h2 h
      rw [hsd, hsortJ, List.cons_append, chainProd_cons_cons, mul_smul_comm]

/-- Formula (7) as a recursion. -/
theorem S_eq_HH (lam : Idx m n → K) (p q : Idx m n) :
    S lam p q = HH (cCoeff lam p q) p ((Finset.Ioo p q).sort (· ≥ ·)) q := by
  unfold S dJ EJ
  exact sum_powerset_chainProd _ _ _ _

/-! ### The decreasing list of an interval -/

/-- The position `i`, or `p` when `i` is out of range. -/
def posOr (p : Idx m n) (i : ℕ) : Idx m n := if h : i < m + n then ⟨i, h⟩ else p

theorem posOr_val {p : Idx m n} {i : ℕ} (h : i < m + n) : ((posOr p i : Idx m n) : ℕ) = i := by
  simp [posOr, h]

theorem posOr_eq {p : Idx m n} {i : ℕ} (r : Idx m n) (h : (r : ℕ) = i) : posOr p i = r := by
  apply Fin.ext
  rw [posOr_val (h ▸ r.isLt), h]

/-- The list `p + k, p + k - 1, …, p + 1` of positions. -/
def desc (p : Idx m n) : ℕ → List (Idx m n)
  | 0 => []
  | k + 1 => posOr p ((p : ℕ) + k + 1) :: desc p k

theorem sort_Ioo (p : Idx m n) : ∀ (k : ℕ) (q : Idx m n), (p : ℕ) + k + 1 = q →
    (Finset.Ioo p q).sort (· ≥ ·) = desc p k := by
  intro k
  induction k with
  | zero =>
    intro q hq
    have : Finset.Ioo p q = ∅ := by
      ext y
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro h
      rw [Fin.lt_def] at h
      rw [Fin.le_def]
      omega
    simp [this, desc]
  | succ k ih =>
    intro q hq
    have hr : (p : ℕ) + k + 1 < m + n := by have := q.isLt; omega
    let r : Idx m n := ⟨(p : ℕ) + k + 1, hr⟩
    have hrv : (r : ℕ) = (p : ℕ) + k + 1 := rfl
    have hIoo : Finset.Ioo p q = insert r (Finset.Ioo p r) := by
      ext y
      simp only [Finset.mem_Ioo, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
      omega
    have hnot : r ∉ Finset.Ioo p r := by simp
    rw [hIoo, Finset.sort_insert (r := (· ≥ ·)) (fun b hb => (Finset.mem_Ioo.mp hb).2.le) hnot,
      ih r hrv.symm]
    simp only [desc]
    rw [posOr_eq r hrv]

end OddSingularVector
