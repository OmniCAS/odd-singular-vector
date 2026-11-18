/-
The gradient of an invariant polynomial, for `osp(2M|2N)`.

`Gradient.lean` shows with the chain lemma that the gradient matrix `gradM P` of an invariant
polynomial `P` vanishes below the first subdiagonal of every block of `g_0` in which the generic
element `gradY` has non-zero entries between consecutive positions. For `osp(2M|2N)` the block
`so(2M)` (`soD`) is not of this kind. Its positions are, with `L = N + M - 1`,

  `(0,N) < ⋯ < (0,L) < (1,L) < ⋯ < (1,N)`,

and the generic element has no entry between the two middle positions `(0,L)` and `(1,L)`
(`gradY_barO_soD`): the Dynkin diagram has a fork, the simple generators of the block are the
`T (x + 1) x` and `Q (L - 1) L`.

Give the two middle positions the same place (`placeD`): `(0,x) ↦ x` and `(1,x) ↦ 2L - x`. Then
the difference of the places of the two indices of an entry is the height of its root. In the
block the generic element raises the places (`gradY_placeD_lt`), and its entries between positions
whose places differ by one are, up to sign, the variables of the simple generators
(`gradY_ne_zero_soD`). The fork lemma (`grad_fork`) is the analogue of the chain lemma for such a
block: an antisymmetric matrix `G` whose commutator with the generic element vanishes below the
diagonal vanishes at the positions whose places differ by at least two (`gradM_eq_zero_soD`).

At the fork the equation of one position does not isolate one entry of `G`. For `x + 2 ≤ L` put
`a = ∂P/∂X_{T L x}` and `b = ∂P/∂X_{Q x L}`, so that `gradM P (0,L) (0,x) = a` and
`gradM P (1,L) (0,x) = -b`, and `C = gradM P (1,L-1) (0,x+1)`; put `s = X_{T L (L-1)}`,
`t = X_{Q (L-1) L}` and `r = X_{T (x+1) x}`. Modulo the entries which are already known to vanish,
the equations at the positions `((0,L-1), (0,x))`, `((0,L), (0,x+1))` and `((1,L), (0,x+1))` read

  `s a + t b = 0`,   `t C = a r`,   `s C = b r`,

hence `2 s t C = 0`, so `C = 0` and `a = b = 0`.

Hence, for `osp(2M|2N)`, an invariant polynomial involves only the variables of the simple
generators (`pderiv_eq_zero_of_invD`).
-/
import OddSingularVector.OSP.Gradient

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The fork lemma -/

/-- **The fork lemma.** Let `S` be a block of positions with places `q`, stable under an involution
`bar` without fixed points which reflects the places in `c₀`. The places of the block form an
interval, and two positions of the block have the same place only if they are the two positions of
place `c₀`, exchanged by `bar` (the fork). Let `Y` be a matrix which preserves the block, raises
the places and does not vanish between positions whose places differ by one, and let `G` be a
matrix which commutes with `Y` at the positions `(i, j)` of the block with `q j < q i`. If `G` and
`Y` are antisymmetric for `bar` and `2 ≠ 0`, then `G a c = 0` as soon as `q c + 2 ≤ q a`.

The proof is a descending induction on the height `q a - q c`. By the antisymmetry of `G` one may
assume `q a + q c ≤ 2 c₀`, and for these positions one proceeds by induction on the column `q c`.
Let `i` be a position one step before `a`. In the equation at `(i, c)` the right side vanishes by
induction. If `a` is not at the fork, the left side is `Y i a * G a c`. If `a` is at the fork, the
equation reads `s A + t B = 0` with `A = G a c`, `B = G (bar a) c`, `s = Y i a`, `t = Y i (bar a)`;
with `c'` one step after `c`, the equations at `(a, c')` and `(bar a, c')` read `-t C = A y` and
`-s C = B y`, where `C = G (bar i) c'` and `y = Y c c'`. Hence `2 s t C = 0`, so `C = 0` and
`A = 0`. -/
theorem grad_fork {ι A : Type*} [Fintype ι] [CommRing A] [NoZeroDivisors A] (h2 : (2 : A) ≠ 0)
    (q : ι → ℕ) (c₀ : ℕ) (S : ι → Prop) (bar : ι → ι) (G Y : ι → ι → A)
    (hbS : ∀ i, S i → S (bar i))
    (hbq : ∀ i, S i → q (bar i) + q i = 2 * c₀)
    (hbb : ∀ i, S i → bar (bar i) = i)
    (hbne : ∀ i, S i → bar i ≠ i)
    (hq : ∀ i j, S i → S j → q i = q j → i = j ∨ (q j = c₀ ∧ i = bar j))
    (hex : ∀ c a, S c → S a → ∀ n, q c ≤ n → n ≤ q a → ∃ k, S k ∧ q k = n)
    (hYS : ∀ i k, Y i k ≠ 0 → (S i ↔ S k))
    (hYq : ∀ i k, S i → S k → Y i k ≠ 0 → q i < q k)
    (hpiv : ∀ i k, S i → S k → q k = q i + 1 → Y i k ≠ 0)
    (hGm : ∀ a c, S a → S c → G (bar c) (bar a) = -G a c)
    (hYm : ∀ i k, S i → S k → Y (bar k) (bar i) = -Y i k)
    (heq : ∀ i j, S i → S j → q j < q i → ∑ k, Y i k * G k j = ∑ k, G i k * Y k j)
    {a c : ι} (ha : S a) (hc : S c) (hac : q c + 2 ≤ q a) : G a c = 0 := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, ∀ i, q i ≤ D :=
    ⟨Finset.univ.sup q, fun i => Finset.le_sup (Finset.mem_univ i)⟩
  -- the reduction to the positions with `q a + q c ≤ 2 c₀`
  have hmir : ∀ a c : ι, S a → S c → q c + 2 ≤ q a → ¬ q a + q c ≤ 2 * c₀ →
      (G (bar c) (bar a) = 0 → G a c = 0) ∧ q (bar a) + 2 ≤ q (bar c)
        ∧ q (bar c) + q (bar a) ≤ 2 * c₀ ∧ q (bar c) - q (bar a) = q a - q c := by
    intro a c ha hc hac hs
    have h1 := hbq a ha
    have h3 := hbq c hc
    refine ⟨fun e => ?_, by omega, by omega, by omega⟩
    rw [hGm a c ha hc] at e
    exact neg_eq_zero.mp e
  have key : ∀ (n m : ℕ) (a c : ι), S a → S c → q c + 2 ≤ q a → q a + q c ≤ 2 * c₀ →
      D - (q a - q c) = n → q c = m → G a c = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      -- the entries of greater height vanish
      have hi : ∀ a c : ι, S a → S c → q c + 2 ≤ q a → D - (q a - q c) < n → G a c = 0 := by
        intro a c ha hc hac hn
        by_cases hs : q a + q c ≤ 2 * c₀
        · exact ihn _ hn (q c) a c ha hc hac hs rfl rfl
        · obtain ⟨h1, h3, h4, h5⟩ := hmir a c ha hc hac hs
          exact h1 (ihn (D - (q (bar c) - q (bar a))) (by omega) (q (bar a)) (bar c) (bar a)
            (hbS c hc) (hbS a ha) h3 h4 rfl rfl)
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro a c ha hc hac hs hn hm
        have hDa := hD a
        obtain ⟨i, hSi, hqi⟩ := hex c a hc ha (q a - 1) (by omega) (by omega)
        have hDi := hD i
        have e := heq i c hSi hc (by omega)
        -- the right side of the equation at `(i, c)`: entries of `G` of greater height, or of
        -- the same height in an earlier column
        have hR : ∑ k, G i k * Y k c = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hz : Y k c = 0
          · rw [hz, mul_zero]
          · have hSk : S k := (hYS k c hz).mpr hc
            have hlt := hYq k c hSk hc hz
            by_cases hk1 : q k + 1 = q c
            · rw [ihm (q k) (by omega) i k hSi hSk (by omega) (by omega) (by omega) rfl, zero_mul]
            · rw [hi i k hSi hSk (by omega) (by omega), zero_mul]
        rw [hR] at e
        -- the left side of the equation at `(i, c)`: the entries of `G` in the rows after the
        -- place of `a` are of greater height
        have hL : ∀ k : ι, q k ≠ q a → Y i k * G k c = 0 := by
          intro k hka
          by_cases hz : Y i k = 0
          · rw [hz, zero_mul]
          · have hSk : S k := (hYS i k hz).mp hSi
            have hlt := hYq i k hSi hSk hz
            have hDk := hD k
            rw [hi k c hSk hc (by omega) (by omega), mul_zero]
        by_cases hfork : q a = c₀
        · -- the fork: the equation at `(i, c)` involves `G a c` and `G (bar a) c`
          have hSb := hbS a ha
          have hba := hbq a ha
          have hne : a ≠ bar a := fun h => hbne a ha h.symm
          rw [Finset.sum_eq_add_of_mem a (bar a) (Finset.mem_univ _) (Finset.mem_univ _) hne] at e
          swap
          · rintro k _ ⟨hk1, hk2⟩
            by_cases hka : q k = q a
            · by_cases hz : Y i k = 0
              · rw [hz, zero_mul]
              · have hSk : S k := (hYS i k hz).mp hSi
                rcases hq k a hSk ha hka with h | ⟨_, h⟩
                · exact absurd h hk1
                · exact absurd h hk2
            · exact hL k hka
          obtain ⟨c', hSc', hqc'⟩ := hex c a hc ha (q c + 1) (by omega) (by omega)
          have hSbi := hbS i hSi
          have hbi := hbq i hSi
          -- the equations at `(a, c')` and `(bar a, c')`
          have hfork2 : ∀ a' : ι, S a' → q a' = c₀ →
              Y a' (bar i) * G (bar i) c' = G a' c * Y c c' := by
            intro a' ha' hqa'
            have hDa' := hD a'
            have e' := heq a' c' ha' hSc' (by omega)
            have eL : ∑ k, Y a' k * G k c' = Y a' (bar i) * G (bar i) c' := by
              refine Finset.sum_eq_single (bar i) (fun k _ hk => ?_)
                (fun h => absurd (Finset.mem_univ _) h)
              by_cases hz : Y a' k = 0
              · rw [hz, zero_mul]
              · have hSk : S k := (hYS a' k hz).mp ha'
                have hlt := hYq a' k ha' hSk hz
                have hDk := hD k
                by_cases hk1 : q k = c₀ + 1
                · rcases hq k (bar i) hSk hSbi (by omega) with h | ⟨h, _⟩
                  · exact absurd h hk
                  · omega
                · rw [hi k c' hSk hSc' (by omega) (by omega), mul_zero]
            have eR : ∑ k, G a' k * Y k c' = G a' c * Y c c' := by
              refine Finset.sum_eq_single c (fun k _ hk => ?_)
                (fun h => absurd (Finset.mem_univ _) h)
              by_cases hz : Y k c' = 0
              · rw [hz, mul_zero]
              · have hSk : S k := (hYS k c' hz).mpr hSc'
                have hlt := hYq k c' hSk hSc' hz
                by_cases hkc : q k = q c
                · rcases hq k c hSk hc hkc with h | ⟨h, _⟩
                  · exact absurd h hk
                  · omega
                · rw [hi a' k ha' hSk (by omega) (by omega), zero_mul]
            rw [eL, eR] at e'
            exact e'
          have e2 := hfork2 a ha hfork
          have e3 := hfork2 (bar a) hSb (by omega)
          have m2 : Y a (bar i) = -Y i (bar a) := by
            have := hYm i (bar a) hSi hSb
            rwa [hbb a ha] at this
          rw [m2] at e2
          rw [hYm i a hSi ha] at e3
          have hs : Y i a ≠ 0 := hpiv i a hSi ha (by omega)
          have ht : Y i (bar a) ≠ 0 := hpiv i (bar a) hSi hSb (by omega)
          have hy : Y c c' ≠ 0 := hpiv c c' hc hSc' hqc'
          have hC : G (bar i) c' = 0 := by
            have h : 2 * Y i a * Y i (bar a) * G (bar i) c' = 0 := by
              linear_combination (-Y c c') * e - Y i a * e2 - Y i (bar a) * e3
            exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero h2 hs) ht)
          rw [hC, mul_zero] at e2
          exact (mul_eq_zero.mp e2.symm).resolve_right hy
        · -- outside the fork: the equation at `(i, c)` isolates `Y i a * G a c`
          rw [Finset.sum_eq_single a] at e
          · exact (mul_eq_zero.mp e).resolve_left (hpiv i a hSi ha (by omega))
          · intro k _ hk
            by_cases hka : q k = q a
            · by_cases hz : Y i k = 0
              · rw [hz, zero_mul]
              · have hSk : S k := (hYS i k hz).mp hSi
                rcases hq k a hSk ha hka with h | ⟨h, _⟩
                · exact absurd h hk
                · exact absurd h hfork
            · exact hL k hka
          · intro h
            exact absurd (Finset.mem_univ _) h
  by_cases hs : q a + q c ≤ 2 * c₀
  · exact key _ _ a c ha hc hac hs rfl rfl
  · obtain ⟨h1, h3, h4, _⟩ := hmir a c ha hc hac hs
    exact h1 (key _ _ (bar c) (bar a) (hbS c hc) (hbS a ha) h3 h4 rfl rfl)

/-! ### The block `so(2M)` -/

/-- The positions of the block `so(2M)` of `g_0`: the vectors of weight `±ε`. -/
def soD : IdxO N M → Prop
  | some (_, x) => N ≤ (x : ℕ)
  | none => False

/-- The place of a position of the block `so(2M)`: `(0, x) ↦ x` and `(1, x) ↦ 2(N+M) - 2 - x`.
The places follow the order of the positions, except that the two middle positions `(0, N+M-1)`
and `(1, N+M-1)` have the same place `N + M - 1`. -/
def placeD : IdxO N M → ℕ
  | some (false, x) => (x : ℕ)
  | some (true, x) => 2 * (N + M) - 2 - (x : ℕ)
  | none => 0

/-- The block is stable under `barO`. -/
theorem soD_barO {i : IdxO N M} (h : soD i) : soD (barO i) := by
  rcases i with _ | ⟨b, x⟩
  · exact h
  · exact h

/-- `barO` reflects the places of the block in the middle place `N + M - 1`. -/
theorem placeD_barO {i : IdxO N M} (h : soD i) : placeD (barO i) + placeD i = 2 * (N + M - 1) := by
  rcases i with _ | ⟨_ | _, x⟩
  · exact h.elim
  · have hx := x.isLt
    show 2 * (N + M) - 2 - (x : ℕ) + (x : ℕ) = 2 * (N + M - 1)
    omega
  · have hx := x.isLt
    show (x : ℕ) + (2 * (N + M) - 2 - (x : ℕ)) = 2 * (N + M - 1)
    omega

/-- `barO` has no fixed point in the block. -/
theorem barO_ne_of_soD {i : IdxO N M} (h : soD i) : barO i ≠ i := by
  rcases i with _ | ⟨_ | _, x⟩
  · exact h.elim
  · intro e
    have e' : (some (true, x) : IdxO N M) = some (false, x) := e
    simp at e'
  · intro e
    have e' : (some (false, x) : IdxO N M) = some (true, x) := e
    simp at e'

/-- Two positions of the block with the same place are equal, or they are the two middle
positions. -/
theorem placeD_eq {i j : IdxO N M} (hi : soD i) (hj : soD j) (h : placeD i = placeD j) :
    i = j ∨ (placeD j = N + M - 1 ∧ i = barO j) := by
  rcases i with _ | ⟨_ | _, x⟩
  · exact hi.elim
  · rcases j with _ | ⟨_ | _, y⟩
    · exact hj.elim
    · have h' : (x : ℕ) = y := h
      have e : x = y := Fin.ext h'
      subst e
      exact Or.inl rfl
    · have h' : (x : ℕ) = 2 * (N + M) - 2 - (y : ℕ) := h
      have hx := x.isLt
      have hy := y.isLt
      have e : x = y := Fin.ext (by omega)
      subst e
      refine Or.inr ⟨?_, rfl⟩
      show 2 * (N + M) - 2 - (x : ℕ) = N + M - 1
      omega
  · rcases j with _ | ⟨_ | _, y⟩
    · exact hj.elim
    · have h' : 2 * (N + M) - 2 - (x : ℕ) = y := h
      have hx := x.isLt
      have hy := y.isLt
      have e : x = y := Fin.ext (by omega)
      subst e
      refine Or.inr ⟨?_, rfl⟩
      show (x : ℕ) = N + M - 1
      omega
    · have h' : 2 * (N + M) - 2 - (x : ℕ) = 2 * (N + M) - 2 - (y : ℕ) := h
      have hx := x.isLt
      have hy := y.isLt
      have e : x = y := Fin.ext (by omega)
      subst e
      exact Or.inl rfl

/-- The places of the block are between `N` and `N + 2M - 2`. -/
theorem placeD_bounds {i : IdxO N M} (h : soD i) :
    N ≤ placeD i ∧ placeD i + N + 2 ≤ 2 * (N + M) := by
  rcases i with _ | ⟨_ | _, x⟩
  · exact h.elim
  · have hx := x.isLt
    have h' : N ≤ (x : ℕ) := h
    show N ≤ (x : ℕ) ∧ (x : ℕ) + N + 2 ≤ 2 * (N + M)
    omega
  · have hx := x.isLt
    have h' : N ≤ (x : ℕ) := h
    show N ≤ 2 * (N + M) - 2 - (x : ℕ) ∧ 2 * (N + M) - 2 - (x : ℕ) + N + 2 ≤ 2 * (N + M)
    omega

/-- Every number between `N` and `N + 2M - 2` is the place of a position of the block. -/
theorem exists_placeD {n : ℕ} (h1 : N ≤ n) (h2 : n + N + 2 ≤ 2 * (N + M)) :
    ∃ k : IdxO N M, soD k ∧ placeD k = n := by
  by_cases h : n < N + M
  · exact ⟨some (false, ⟨n, h⟩), h1, rfl⟩
  · refine ⟨some (true, ⟨2 * (N + M) - 2 - n, by omega⟩), ?_, ?_⟩
    · show N ≤ 2 * (N + M) - 2 - n
      omega
    · show 2 * (N + M) - 2 - (2 * (N + M) - 2 - n) = n
      omega

/-- In the block, the places follow the order of the positions. -/
theorem posV_lt_of_placeD_lt {i j : IdxO N M} (hi : soD i) (hj : soD j)
    (h : placeD j < placeD i) : (posV j : Idx (DV N M) 0) < posV i := by
  rw [Fin.lt_def]
  rcases i with _ | ⟨_ | _, x⟩
  · exact hi.elim
  · rcases j with _ | ⟨_ | _, y⟩
    · exact hj.elim
    · exact h
    · have h' : 2 * (N + M) - 2 - (y : ℕ) < x := h
      have hx := x.isLt
      have hy := y.isLt
      omega
  · rcases j with _ | ⟨_ | _, y⟩
    · exact hj.elim
    · have hx := x.isLt
      have hy := y.isLt
      rw [posV_false, posV_true]
      omega
    · have h' : 2 * (N + M) - 2 - (y : ℕ) < 2 * (N + M) - 2 - (x : ℕ) := h
      have hx := x.isLt
      have hy := y.isLt
      rw [posV_true, posV_true]
      omega

/-! ### The gradient matrix and the generic element in the block `so(2M)` -/

/-- The signs `g` are trivial on the block `so(2M)`. -/
theorem gO_soD {i : IdxO N M} (h : soD i) : gO K i = 1 := by
  rcases i with _ | ⟨_ | _, x⟩
  · rfl
  · rfl
  · show (if (x : ℕ) < N then (-1 : K) else 1) = 1
    exact ite_neg' (not_lt.mpr h) _ _

/-- In the block `so(2M)` the gradient matrix is antisymmetric for `barO`. -/
theorem gradM_mirror_soD (odd : Bool) (P : MvPolynomial (LE odd N M) K) {i j : IdxO N M}
    (hi : soD i) (hj : soD j) : gradM odd P (barO j) (barO i) = -gradM odd P i j := by
  rw [gradM_mirror', gO_soD hi, gO_soD hj, mul_one, neg_smul, one_smul]

/-- In the block `so(2M)` the generic element is antisymmetric for `barO`. -/
theorem gradY_mirror_soD (odd : Bool) {i k : IdxO N M} (hi : soD i) (hk : soD k) :
    gradY K odd (barO k) (barO i) = -gradY K odd i k := by
  rw [gradY_mirror', gO_soD hi, gO_soD hk, mul_one, neg_smul, one_smul]

/-- The generic element has no entry between a position of the block `so(2M)` and its mirror; in
particular none between the two middle positions. -/
theorem gradY_barO_soD [CharZero K] (odd : Bool) {i : IdxO N M} (hi : soD i) :
    gradY K odd i (barO i) = 0 := by
  have h := gradY_mirror_soD (K := K) odd hi (soD_barO hi)
  rw [barO_barO] at h
  have h' : (2 : MvPolynomial (LE odd N M) K) * gradY K odd i (barO i) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h').resolve_left two_ne_zero

/-- The generic element preserves the block `so(2M)`. -/
theorem gradY_soD_iff {i k : IdxO N M} (h : gradY K false i k ≠ 0) : soD i ↔ soD k := by
  have h' := gradY_ne_zero false h
  rcases i with _ | ⟨b, x⟩
  · exact absurd rfl (h'.2.2.2 rfl).1
  · rcases k with _ | ⟨b', y⟩
    · exact absurd rfl (h'.2.2.2 rfl).2
    · have e : decide ((x : ℕ) < N) = decide ((y : ℕ) < N) := h'.2.1
      have e' := decide_eq_decide.mp e
      show N ≤ (x : ℕ) ↔ N ≤ (y : ℕ)
      omega

/-- In the block `so(2M)` the generic element raises the places. -/
theorem gradY_placeD_lt [CharZero K] {i k : IdxO N M} (hi : soD i) (hk : soD k)
    (h : gradY K false i k ≠ 0) : placeD i < placeD k := by
  have hlt := Fin.lt_def.mp (gradY_ne_zero false h).1
  rcases i with _ | ⟨_ | _, x⟩
  · exact hi.elim
  · rcases k with _ | ⟨_ | _, y⟩
    · exact hk.elim
    · exact hlt
    · have hx := x.isLt
      have hy := y.isLt
      have hne : (x : ℕ) ≠ y := by
        intro e
        have e' : x = y := Fin.ext e
        subst e'
        exact h (gradY_barO_soD false hi)
      show (x : ℕ) < 2 * (N + M) - 2 - (y : ℕ)
      omega
  · rcases k with _ | ⟨_ | _, y⟩
    · exact hk.elim
    · have hx := x.isLt
      have hy := y.isLt
      rw [posV_true, posV_false] at hlt
      omega
    · have hx := x.isLt
      have hy := y.isLt
      rw [posV_true, posV_true] at hlt
      show 2 * (N + M) - 2 - (x : ℕ) < 2 * (N + M) - 2 - (y : ℕ)
      omega

/-- The pivots of the block `so(2M)`: the entries of the generic element between positions whose
places differ by one. They are, up to sign, the variables of the generators `T (x + 1) x` and of
the generator `Q (L - 1) L`, `L = N + M - 1`. -/
theorem gradY_ne_zero_soD {i k : IdxO N M} (hi : soD i) (hk : soD k)
    (hik : placeD k = placeD i + 1) : gradY K false i k ≠ 0 := by
  rcases i with _ | ⟨_ | _, x⟩
  · exact hi.elim
  · rcases k with _ | ⟨_ | _, y⟩
    · exact hk.elim
    · -- `((0, x), (0, x + 1))`: the variable of `T (x + 1) x`
      have hxy : (y : ℕ) = x + 1 := hik
      have hLE : IsLE false (.T y x : Gen N M) :=
        ⟨Fin.lt_def.mpr (by omega), fun h => absurd h (not_lt.mpr hi)⟩
      have e : gradY K false (some (false, x)) (some (false, y))
          = MvPolynomial.X (⟨.T y x, hLE⟩ : LE false N M) :=
        gradY_lead (K := K) false (⟨.T y x, hLE⟩ : LE false N M)
      rw [e]
      exact MvPolynomial.X_ne_zero _
    · -- `((0, x), (1, y))` with `{x, y} = {L - 1, L}`: plus or minus the variable of `Q (L - 1) L`
      have hxy : 2 * (N + M) - 2 - (y : ℕ) = x + 1 := hik
      have hx := x.isLt
      have hy := y.isLt
      rcases Nat.lt_or_gt_of_ne (show (x : ℕ) ≠ y by omega) with hlt | hgt
      · have hLE : IsLE false (.Q x y : Gen N M) := ⟨hi, Fin.lt_def.mpr hlt⟩
        have e : gradY K false (some (false, y)) (some (true, x))
            = MvPolynomial.X (⟨.Q x y, hLE⟩ : LE false N M) :=
          gradY_lead (K := K) false (⟨.Q x y, hLE⟩ : LE false N M)
        have m : gradY K false (some (false, x)) (some (true, y))
            = -gradY K false (some (false, y)) (some (true, x)) :=
          gradY_mirror_soD (K := K) false (i := some (false, y)) (k := some (true, x)) hk hi
        rw [m, e]
        exact neg_ne_zero.mpr (MvPolynomial.X_ne_zero _)
      · have hLE : IsLE false (.Q y x : Gen N M) := ⟨hk, Fin.lt_def.mpr hgt⟩
        have e : gradY K false (some (false, x)) (some (true, y))
            = MvPolynomial.X (⟨.Q y x, hLE⟩ : LE false N M) :=
          gradY_lead (K := K) false (⟨.Q y x, hLE⟩ : LE false N M)
        rw [e]
        exact MvPolynomial.X_ne_zero _
  · rcases k with _ | ⟨_ | _, y⟩
    · exact hk.elim
    · -- `((1, x), (0, y))`: the place of `(0, y)` is not after the place of `(1, x)`
      have hxy : (y : ℕ) = 2 * (N + M) - 2 - (x : ℕ) + 1 := hik
      have hx := x.isLt
      have hy := y.isLt
      omega
    · -- `((1, y + 1), (1, y))`: minus the variable of `T (y + 1) y`
      have hxy : 2 * (N + M) - 2 - (y : ℕ) = 2 * (N + M) - 2 - (x : ℕ) + 1 := hik
      have hx := x.isLt
      have hy := y.isLt
      have hLE : IsLE false (.T x y : Gen N M) :=
        ⟨Fin.lt_def.mpr (by omega), fun h => absurd h (not_lt.mpr hk)⟩
      have e : gradY K false (some (false, y)) (some (false, x))
          = MvPolynomial.X (⟨.T x y, hLE⟩ : LE false N M) :=
        gradY_lead (K := K) false (⟨.T x y, hLE⟩ : LE false N M)
      have m : gradY K false (some (true, x)) (some (true, y))
          = -gradY K false (some (false, y)) (some (false, x)) :=
        gradY_mirror_soD (K := K) false (i := some (false, y)) (k := some (false, x)) hk hi
      rw [m, e]
      exact neg_ne_zero.mpr (MvPolynomial.X_ne_zero _)

/-- In the block `so(2M)`, the gradient matrix of an invariant polynomial vanishes at the
positions whose places differ by at least two. -/
theorem gradM_eq_zero_soD [CharZero K] (P : MvPolynomial (LE false N M) K)
    (hinv : ∀ h : LE false N M, DE false (mat K false h.1)ᵀ P = 0)
    {a c : IdxO N M} (ha : soD a) (hc : soD c) (hac : placeD c + 2 ≤ placeD a) :
    gradM false P a c = 0 := by
  refine grad_fork two_ne_zero placeD (N + M - 1) soD barO (gradM false P) (gradY K false)
    (fun _ => soD_barO) (fun _ => placeD_barO) (fun i _ => barO_barO i) (fun _ => barO_ne_of_soD)
    (fun _ _ => placeD_eq) ?_ (fun _ _ => gradY_soD_iff) (fun _ _ => gradY_placeD_lt)
    (fun _ _ => gradY_ne_zero_soD) (fun _ _ => gradM_mirror_soD false P)
    (fun _ _ => gradY_mirror_soD false) ?_ ha hc hac
  · intro c a hc ha n h1 h2
    have h3 := (placeD_bounds hc).1
    have h4 := (placeD_bounds ha).2
    exact exists_placeD (by omega) (by omega)
  · intro i j hi hj hlt
    have h := gradE_eq_zero false P hinv (posV_lt_of_placeD_lt hi hj hlt)
    unfold gradE at h
    rw [Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h

/-! ### An invariant polynomial involves only the variables of the simple generators -/

/-- The simple even lowering generators of `g_0` for `osp(2M|2N)`. -/
def IsSimpleD : Gen N M → Prop
  | .T a b => (a : ℕ) = (b : ℕ) + 1
  | .Q a b => (a : ℕ) + 2 = N + M ∧ (b : ℕ) + 1 = N + M
  | _ => False

/-- An invariant polynomial involves only the variables of the simple generators. -/
theorem pderiv_eq_zero_of_invD [CharZero K] (P : MvPolynomial (LE false N M) K)
    (hinv : ∀ h : LE false N M, DE false (mat K false h.1)ᵀ P = 0)
    (g : LE false N M) (hg : ¬ IsSimpleD g.1) : MvPolynomial.pderiv g P = 0 := by
  obtain ⟨g, hLE⟩ := g
  cases g with
  | T a b =>
    have h1 : (b : ℕ) < a := Fin.lt_def.mp hLE.1
    have h2 : (a : ℕ) ≠ (b : ℕ) + 1 := hg
    by_cases hb : (b : ℕ) < N
    · -- the block `gl(N)`
      exact pderiv_eq_zero_of_inv_gl false P hinv a b hLE (hLE.2 hb) (by omega)
    · -- the block `so(2M)`, the position `((0, a), (0, b))`
      rw [← gradM_lead false P (⟨.T a b, hLE⟩ : LE false N M)]
      exact gradM_eq_zero_soD P hinv (a := some (false, a)) (c := some (false, b))
        (show N ≤ (a : ℕ) by omega) (show N ≤ (b : ℕ) by omega)
        (show (b : ℕ) + 2 ≤ (a : ℕ) by omega)
  | Q a b =>
    -- the block `so(2M)`, the position `((1, a), (0, b))`
    have h1 : N ≤ (a : ℕ) := hLE.1
    have h2 : (a : ℕ) < b := Fin.lt_def.mp hLE.2
    have h3 : ¬ ((a : ℕ) + 2 = N + M ∧ (b : ℕ) + 1 = N + M) := hg
    have hb := b.isLt
    rw [← gradM_lead false P (⟨.Q a b, hLE⟩ : LE false N M)]
    exact gradM_eq_zero_soD P hinv (a := some (true, a)) (c := some (false, b))
      (show N ≤ (a : ℕ) from h1) (show N ≤ (b : ℕ) by omega)
      (show (b : ℕ) + 2 ≤ 2 * (N + M) - 2 - (a : ℕ) by omega)
  | Rm a => exact absurd hLE.1 (by decide)
  | P a b => exact hLE.elim
  | Rp a => exact hLE.elim

end OddSingularVector
