/-
The anti-involution of `gl(V)` whose fixed points are `osp`.

`V` has the basis `(0,a)`, `(1,a)` (`a` a position) and the vector of weight zero; `barO` exchanges
`(0,a)` and `(1,a)`. For a matrix `X` put

  `(X*)_{i,j} = θ(i,j) X_{\bar j, \bar i}`,   `θ(i,j) = g_i g_j (-1)^{p_i (p_i + p_j)}`,

where `p_i` is the parity of the index `i` and `g_i = -1` on the indices `(1,a)` with `a` a `δ`
(`g_i = 1` otherwise). Then `X ↦ X*` is an anti-automorphism in the super sense
(`starM_mul`), the matrices of the generators satisfy `X* = -X` (`starM_mat`), and
`FM X = X - X*` is the projection to `osp` up to the factor `2`.

The matrices `FM E_{i,j}` are multiples of the matrices of the generators (`FM_ff`, …); this is the
dictionary between the uniform description by matrix units and the generators `T`, `P`, `Q`, `Rp`,
`Rm` of `Defs/OSP.lean`.
-/
import OddSingularVector.OSP.Model

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### Indices -/

/-- The involution of the basis of `V`: it exchanges the vectors of weights `ε` and `-ε`. -/
def barO : IdxO N M → IdxO N M
  | some (b, a) => some (!b, a)
  | none => none

@[simp] theorem barO_barO (i : IdxO N M) : barO (barO i) = i := by
  rcases i with _ | ⟨b, a⟩
  · rfl
  · show some (!!b, a) = some (b, a)
    rw [Bool.not_not]

theorem barO_injective : Function.Injective (barO (N := N) (M := M)) := fun i j h => by
  have h' := congrArg barO h
  rwa [barO_barO, barO_barO] at h'

theorem barO_eq_iff (i j : IdxO N M) : barO i = j ↔ i = barO j :=
  ⟨fun h => by rw [← h, barO_barO], fun h => by rw [h, barO_barO]⟩

/-- The parity of a basis vector of `V` (`true` for the vectors of weight `±δ`). -/
def pO : IdxO N M → Bool
  | some (_, a) => decide ((a : ℕ) < N)
  | none => false

@[simp] theorem pO_barO (i : IdxO N M) : pO (barO i) = pO i := by
  rcases i with _ | ⟨b, a⟩ <;> rfl

theorem pvV_eq (i j : IdxO N M) : pvV i j = xor (pO i) (pO j) := by
  rcases i with _ | ⟨b, a⟩ <;> rcases j with _ | ⟨b', a'⟩
  · unfold pvV pv
    rw [pr_posV_none]
    rfl
  · rw [pvV_none_some]
    show _ = xor false _
    rw [Bool.false_xor]
    rfl
  · rw [pvV_some_none]
    show _ = xor _ false
    rw [Bool.xor_false]
    rfl
  · rw [pvV_some]
    rfl

/-! ### The signs -/

variable (K) in
/-- `g_i = -1` on the indices `(1,a)` with `a` a `δ`, and `1` otherwise. -/
def gO : IdxO N M → K
  | some (true, a) => if (a : ℕ) < N then -1 else 1
  | _ => 1

theorem gO_mul_self (i : IdxO N M) : gO K i * gO K i = 1 := by
  rcases i with _ | ⟨_ | _, a⟩
  · show (1 : K) * 1 = 1
    rw [mul_one]
  · show (1 : K) * 1 = 1
    rw [mul_one]
  · show (if (a : ℕ) < N then (-1 : K) else 1) * (if (a : ℕ) < N then (-1 : K) else 1) = 1
    split_ifs <;> ring

variable (K) in
/-- The sign `θ(i,j) = g_i g_j (-1)^{p_i (p_i + p_j)}`. -/
def thO (i j : IdxO N M) : K := gO K i * gO K j * (if pO i && !pO j then -1 else 1)

/-- `g_i g_{\bar i} = (-1)^{p_i}`. -/
theorem gO_mul_bar (i : IdxO N M) : gO K i * gO K (barO i) = if pO i then -1 else 1 := by
  rcases i with _ | ⟨_ | _, a⟩
  · show (1 : K) * 1 = if false then -1 else 1
    simp
  · show (1 : K) * (if (a : ℕ) < N then (-1 : K) else 1) = if decide ((a : ℕ) < N) then -1 else 1
    by_cases h : (a : ℕ) < N <;> simp [h]
  · show (if (a : ℕ) < N then (-1 : K) else 1) * 1 = if decide ((a : ℕ) < N) then -1 else 1
    by_cases h : (a : ℕ) < N <;> simp [h]

/-- `θ(i,j) θ(\bar j, \bar i) = 1`. -/
theorem thO_mul_bar (i j : IdxO N M) : thO K i j * thO K (barO j) (barO i) = 1 := by
  have hi := gO_mul_bar (K := K) i
  have hj := gO_mul_bar (K := K) j
  unfold thO
  rw [pO_barO, pO_barO]
  have e : gO K i * gO K j * (if pO i && !pO j then (-1 : K) else 1)
      * (gO K (barO j) * gO K (barO i) * (if pO j && !pO i then (-1 : K) else 1))
      = (gO K i * gO K (barO i)) * (gO K j * gO K (barO j))
        * ((if pO i && !pO j then (-1 : K) else 1) * (if pO j && !pO i then (-1 : K) else 1)) := by
    ring
  rw [e, hi, hj]
  cases pO i <;> cases pO j <;> simp

/-- The cocycle identity: `θ(i,k) θ(k,j) = (-1)^{(p_j + p_k)(p_k + p_i)} θ(i,j)`. -/
theorem thO_cocycle (i j k : IdxO N M) :
    thO K i k * thO K k j = sg K (xor (pO j) (pO k)) (xor (pO k) (pO i)) * thO K i j := by
  have hk := gO_mul_self (K := K) k
  unfold thO
  have e : gO K i * gO K k * (if pO i && !pO k then (-1 : K) else 1)
      * (gO K k * gO K j * (if pO k && !pO j then (-1 : K) else 1))
      = (gO K k * gO K k) * (gO K i * gO K j)
        * ((if pO i && !pO k then (-1 : K) else 1) * (if pO k && !pO j then (-1 : K) else 1)) := by
    ring
  rw [e, hk]
  cases pO i <;> cases pO j <;> cases pO k <;> simp [sg]

/-! ### The anti-involution -/

variable (K) in
/-- `X ↦ X*`: `(X*)_{i,j} = θ(i,j) X_{\bar j, \bar i}`. -/
def starM (X : Matrix (IdxO N M) (IdxO N M) K) : Matrix (IdxO N M) (IdxO N M) K :=
  fun i j => thO K i j * X (barO j) (barO i)

theorem starM_apply (X : Matrix (IdxO N M) (IdxO N M) K) (i j : IdxO N M) :
    starM K X i j = thO K i j * X (barO j) (barO i) := rfl

theorem starM_add (X Y : Matrix (IdxO N M) (IdxO N M) K) :
    starM K (X + Y) = starM K X + starM K Y := by
  ext i j
  simp only [starM_apply, Matrix.add_apply, mul_add]

theorem starM_sub (X Y : Matrix (IdxO N M) (IdxO N M) K) :
    starM K (X - Y) = starM K X - starM K Y := by
  ext i j
  simp only [starM_apply, Matrix.sub_apply, mul_sub]

theorem starM_neg (X : Matrix (IdxO N M) (IdxO N M) K) : starM K (-X) = -starM K X := by
  ext i j
  simp only [starM_apply, Matrix.neg_apply, mul_neg]

theorem starM_smul (c : K) (X : Matrix (IdxO N M) (IdxO N M) K) :
    starM K (c • X) = c • starM K X := by
  ext i j
  simp only [starM_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem starM_zero : starM K (0 : Matrix (IdxO N M) (IdxO N M) K) = 0 := by
  ext i j
  simp only [starM_apply, Matrix.zero_apply, mul_zero]

theorem starM_starM (X : Matrix (IdxO N M) (IdxO N M) K) : starM K (starM K X) = X := by
  ext i j
  rw [starM_apply, starM_apply, barO_barO, barO_barO, ← mul_assoc, thO_mul_bar, one_mul]

theorem starM_single (i j : IdxO N M) (c : K) :
    starM K (Matrix.single i j c)
      = Matrix.single (barO j) (barO i) (thO K (barO j) (barO i) * c) := by
  ext k l
  rw [starM_apply, Matrix.single_apply, Matrix.single_apply]
  by_cases h : i = barO l ∧ j = barO k
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_pos' ⟨rfl, rfl⟩, ite_pos' ⟨barO_barO k, barO_barO l⟩, barO_barO, barO_barO]
  · rw [ite_neg' h, mul_zero, ite_neg']
    rintro ⟨h1, h2⟩
    exact h ⟨by rw [← h2, barO_barO], by rw [← h1, barO_barO]⟩

/-- `X ↦ X*` is an anti-automorphism in the super sense: for `X` of parity `p` and `Y` of parity
`q`, `(X Y)* = (-1)^{pq} Y* X*`. -/
theorem starM_mul (p q : Bool) (X Y : Matrix (IdxO N M) (IdxO N M) K)
    (hX : ∀ i j, X i j ≠ 0 → pvV i j = p) (hY : ∀ i j, Y i j ≠ 0 → pvV i j = q) :
    starM K (X * Y) = sg K p q • (starM K Y * starM K X) := by
  ext i j
  rw [starM_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum]
  rw [← Equiv.sum_comp (Function.Involutive.toPerm barO barO_barO)]
  refine Finset.sum_congr rfl fun k _ => ?_
  show thO K i j * (X (barO j) (barO k) * Y (barO k) (barO i))
    = sg K p q * (starM K Y i k * starM K X k j)
  rw [starM_apply, starM_apply]
  by_cases hx : X (barO j) (barO k) = 0
  · rw [hx, zero_mul, mul_zero, mul_zero, mul_zero, mul_zero]
  by_cases hy : Y (barO k) (barO i) = 0
  · rw [hy, mul_zero, mul_zero, mul_zero, zero_mul, mul_zero]
  have e1 := hX _ _ hx
  have e2 := hY _ _ hy
  rw [pvV_eq, pO_barO, pO_barO] at e1 e2
  have c := thO_cocycle (K := K) i j k
  rw [e1, e2] at c
  have s := sg_mul_self (K := K) p q
  calc thO K i j * (X (barO j) (barO k) * Y (barO k) (barO i))
      = (sg K p q * sg K p q) * thO K i j * (X (barO j) (barO k) * Y (barO k) (barO i)) := by
        rw [s, one_mul]
    _ = sg K p q * (thO K i k * thO K k j) * (X (barO j) (barO k) * Y (barO k) (barO i)) := by
        rw [c]; ring
    _ = sg K p q * (thO K i k * Y (barO k) (barO i) * (thO K k j * X (barO j) (barO k))) := by
        ring

/-- `X*` has the parity of `X`. -/
theorem starM_parity (p : Bool) (X : Matrix (IdxO N M) (IdxO N M) K)
    (hX : ∀ i j, X i j ≠ 0 → pvV i j = p) : ∀ i j, starM K X i j ≠ 0 → pvV i j = p := by
  intro i j h
  rw [starM_apply] at h
  have h' := hX _ _ (right_ne_zero_of_mul h)
  rw [pvV_eq, pO_barO, pO_barO] at h'
  rw [pvV_eq, Bool.xor_comm]
  exact h'

/-! ### The projection to `osp` -/

variable (K) in
/-- `FM X = X - X*`. -/
def FM (X : Matrix (IdxO N M) (IdxO N M) K) : Matrix (IdxO N M) (IdxO N M) K := X - starM K X

theorem FM_add (X Y : Matrix (IdxO N M) (IdxO N M) K) : FM K (X + Y) = FM K X + FM K Y := by
  unfold FM
  rw [starM_add]
  abel

theorem FM_sub (X Y : Matrix (IdxO N M) (IdxO N M) K) : FM K (X - Y) = FM K X - FM K Y := by
  unfold FM
  rw [starM_sub]
  abel

theorem FM_smul (c : K) (X : Matrix (IdxO N M) (IdxO N M) K) : FM K (c • X) = c • FM K X := by
  unfold FM
  rw [starM_smul, smul_sub]

theorem FM_zero : FM K (0 : Matrix (IdxO N M) (IdxO N M) K) = 0 := by
  unfold FM
  rw [starM_zero, sub_zero]

theorem FM_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (IdxO N M) (IdxO N M) K) :
    FM K (∑ i ∈ s, f i) = ∑ i ∈ s, FM K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, FM_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, FM_add, ih]

theorem starM_FM (X : Matrix (IdxO N M) (IdxO N M) K) : starM K (FM K X) = -FM K X := by
  unfold FM
  rw [starM_sub, starM_starM]
  abel

/-- `FM X` has the parity of `X`. -/
theorem FM_parity (p : Bool) (X : Matrix (IdxO N M) (IdxO N M) K)
    (hX : ∀ i j, X i j ≠ 0 → pvV i j = p) : ∀ i j, FM K X i j ≠ 0 → pvV i j = p := by
  intro i j h
  by_cases h1 : X i j = 0
  · have h2 : starM K X i j ≠ 0 := by
      intro h2
      apply h
      show X i j - starM K X i j = 0
      rw [h1, h2, sub_zero]
    exact starM_parity p X hX i j h2
  · exact hX i j h1

/-- **Equivariance of the projection.** For `Y` in `osp` (`Y* = -Y`) of parity `q` and `X` of
parity `p`, the bracket of `Y` with `FM X` is `FM` of the bracket of `Y` with `X`. -/
theorem FM_bracket (p q : Bool) (X Y : Matrix (IdxO N M) (IdxO N M) K)
    (hX : ∀ i j, X i j ≠ 0 → pvV i j = p) (hY : ∀ i j, Y i j ≠ 0 → pvV i j = q)
    (hs : starM K Y = -Y) :
    Y * FM K X - sg K q p • (FM K X * Y) = FM K (Y * X - sg K q p • (X * Y)) := by
  have e1 := starM_mul q p Y X hY hX
  have e2 := starM_mul p q X Y hX hY
  rw [hs] at e1 e2
  have s := sg_mul_self (K := K) q p
  have c := sg_comm (K := K) p q
  unfold FM
  rw [starM_sub, starM_smul, e1, e2, c]
  have e3 : sg K q p • (sg K q p • (-Y * starM K X)) = -Y * starM K X := by
    rw [smul_smul, s, one_smul]
  rw [e3]
  simp only [mul_sub, sub_mul, smul_sub, neg_mul, mul_neg, smul_neg]
  abel

/-! ### The matrices of the generators are in `osp` -/

theorem thO_ff (a b : Idx N M) :
    thO K (some (false, a) : IdxO N M) (some (false, b))
      = if (a : ℕ) < N ∧ N ≤ (b : ℕ) then -1 else 1 := by
  show (1 : K) * 1 * (if decide ((a : ℕ) < N) && !decide ((b : ℕ) < N) then -1 else 1) = _
  by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> simp [ha, hb]

theorem thO_tt (a b : Idx N M) :
    thO K (some (true, a) : IdxO N M) (some (true, b))
      = if N ≤ (a : ℕ) ∧ (b : ℕ) < N then -1 else 1 := by
  show (if (a : ℕ) < N then (-1 : K) else 1) * (if (b : ℕ) < N then (-1 : K) else 1)
    * (if decide ((a : ℕ) < N) && !decide ((b : ℕ) < N) then -1 else 1) = _
  by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> simp [ha, hb]

theorem thO_ft (a b : Idx N M) :
    thO K (some (false, a) : IdxO N M) (some (true, b))
      = if N ≤ (a : ℕ) ∧ N ≤ (b : ℕ) then 1 else -1 := by
  show (1 : K) * (if (b : ℕ) < N then (-1 : K) else 1)
    * (if decide ((a : ℕ) < N) && !decide ((b : ℕ) < N) then -1 else 1) = _
  by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> simp [ha, hb]

theorem thO_tf (a b : Idx N M) :
    thO K (some (true, a) : IdxO N M) (some (false, b))
      = if (a : ℕ) < N ∧ (b : ℕ) < N then -1 else 1 := by
  show (if (a : ℕ) < N then (-1 : K) else 1) * 1
    * (if decide ((a : ℕ) < N) && !decide ((b : ℕ) < N) then -1 else 1) = _
  by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> simp [ha, hb]

theorem thO_fn (a : Idx N M) :
    thO K (some (false, a) : IdxO N M) none = if (a : ℕ) < N then -1 else 1 := by
  show (1 : K) * 1 * (if decide ((a : ℕ) < N) && !false then -1 else 1) = _
  by_cases ha : (a : ℕ) < N <;> simp [ha]

theorem thO_nt (a : Idx N M) :
    thO K (none : IdxO N M) (some (true, a)) = if (a : ℕ) < N then -1 else 1 := by
  show (1 : K) * (if (a : ℕ) < N then (-1 : K) else 1)
    * (if false && !decide ((a : ℕ) < N) then -1 else 1) = _
  by_cases ha : (a : ℕ) < N <;> simp [ha]

theorem thO_tn (a : Idx N M) : thO K (some (true, a) : IdxO N M) none = 1 := by
  show (if (a : ℕ) < N then (-1 : K) else 1) * 1
    * (if decide ((a : ℕ) < N) && !false then -1 else 1) = _
  by_cases ha : (a : ℕ) < N <;> simp [ha]

theorem thO_nf (a : Idx N M) : thO K (none : IdxO N M) (some (false, a)) = 1 := by
  show (1 : K) * 1 * (if false && !decide ((a : ℕ) < N) then -1 else 1) = _
  simp

theorem thO_nn : thO K (none : IdxO N M) none = 1 := by
  show (1 : K) * 1 * (if false && !false then -1 else 1) = _
  simp

/-! ### The dictionary: `FM E_{i,j}` and the generators -/

theorem single_sub_single (i j k l : IdxO N M) (c : K) :
    Matrix.single i j (1 : K) - Matrix.single k l c
      = Matrix.single i j 1 + (-c) • Matrix.single k l 1 := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul]
  split_ifs <;> ring

theorem FM_single (i j : IdxO N M) :
    FM K (Matrix.single i j (1 : K))
      = Matrix.single i j 1 + (-thO K (barO j) (barO i)) • Matrix.single (barO j) (barO i) 1 := by
  unfold FM
  rw [starM_single, single_sub_single, mul_one]

theorem FM_ff (odd : Bool) (a b : Idx N M) :
    FM K (Matrix.single (some (false, a)) (some (false, b)) (1 : K)) = mat K odd (.T a b) := by
  rw [FM_single]
  show Matrix.single (some (false, a)) (some (false, b)) 1
      + (-thO K (some (true, b)) (some (true, a)))
        • Matrix.single (some (true, b)) (some (true, a)) 1
    = Matrix.single (some (false, a)) (some (false, b)) 1
      + sigT K a b • Matrix.single (some (true, b)) (some (true, a)) 1
  have e : -thO K (some (true, b) : IdxO N M) (some (true, a)) = sigT K a b := by
    rw [thO_tt]
    unfold sigT
    by_cases h : (a : ℕ) < N ∧ N ≤ (b : ℕ)
    · rw [ite_pos' h, ite_pos' ⟨h.2, h.1⟩, neg_neg]
    · rw [ite_neg' h, ite_neg' (fun h' => h ⟨h'.2, h'.1⟩)]
  rw [e]

theorem FM_tt (odd : Bool) (a b : Idx N M) :
    FM K (Matrix.single (some (true, a)) (some (true, b)) (1 : K))
      = sigT K b a • mat K odd (.T b a) := by
  rw [FM_single]
  show Matrix.single (some (true, a)) (some (true, b)) 1
      + (-thO K (some (false, b)) (some (false, a)))
        • Matrix.single (some (false, b)) (some (false, a)) 1
    = sigT K b a • (Matrix.single (some (false, b)) (some (false, a)) 1
      + sigT K b a • Matrix.single (some (true, a)) (some (true, b)) 1)
  have e1 : sigT K b a * sigT K b a = 1 := by
    unfold sigT
    split_ifs <;> ring
  have e2 : -thO K (some (false, b) : IdxO N M) (some (false, a)) = sigT K b a := by
    rw [thO_ff]
    unfold sigT
    split_ifs <;> ring
  rw [e2, smul_add, smul_smul, e1, one_smul, add_comm]

theorem FM_ft (odd : Bool) (a b : Idx N M) :
    FM K (Matrix.single (some (false, a)) (some (true, b)) (1 : K)) = mat K odd (.P a b) := by
  rw [FM_single]
  show Matrix.single (some (false, a)) (some (true, b)) 1
      + (-thO K (some (false, b)) (some (true, a)))
        • Matrix.single (some (false, b)) (some (true, a)) 1
    = Matrix.single (some (false, a)) (some (true, b)) 1
      + tauP K a b • Matrix.single (some (false, b)) (some (true, a)) 1
  have e : -thO K (some (false, b) : IdxO N M) (some (true, a)) = tauP K a b := by
    rw [thO_ft]
    unfold tauP
    by_cases ha : N ≤ (a : ℕ) <;> by_cases hb : N ≤ (b : ℕ) <;> simp [ha, hb]
  rw [e]

theorem FM_tf (odd : Bool) (a b : Idx N M) :
    FM K (Matrix.single (some (true, a)) (some (false, b)) (1 : K)) = mat K odd (.Q a b) := by
  rw [FM_single]
  show Matrix.single (some (true, a)) (some (false, b)) 1
      + (-thO K (some (true, b)) (some (false, a)))
        • Matrix.single (some (true, b)) (some (false, a)) 1
    = Matrix.single (some (true, a)) (some (false, b)) 1
      + tauQ K a b • Matrix.single (some (true, b)) (some (false, a)) 1
  have e : -thO K (some (true, b) : IdxO N M) (some (false, a)) = tauQ K a b := by
    rw [thO_tf]
    unfold tauQ
    by_cases ha : (a : ℕ) < N <;> by_cases hb : (b : ℕ) < N <;> simp [ha, hb]
  rw [e]

theorem FM_fn (a : Idx N M) :
    FM K (Matrix.single (some (false, a)) (none : IdxO N M) (1 : K)) = mat K true (.Rp a) := by
  rw [FM_single]
  show Matrix.single (some (false, a)) (none : IdxO N M) 1
      + (-thO K (none : IdxO N M) (some (true, a))) • Matrix.single none (some (true, a)) 1
    = Matrix.single (some (false, a)) none 1
      + rhoP K a • Matrix.single none (some (true, a)) 1
  have e : -thO K (none : IdxO N M) (some (true, a)) = rhoP K a := by
    rw [thO_nt]
    unfold rhoP
    by_cases ha : (a : ℕ) < N <;> simp [ha]
  rw [e]

theorem FM_nt (a : Idx N M) :
    FM K (Matrix.single (none : IdxO N M) (some (true, a)) (1 : K))
      = rhoP K a • mat K true (.Rp a) := by
  rw [FM_single]
  show Matrix.single (none : IdxO N M) (some (true, a)) 1
      + (-thO K (some (false, a)) (none : IdxO N M)) • Matrix.single (some (false, a)) none 1
    = rhoP K a • (Matrix.single (some (false, a)) none 1
      + rhoP K a • Matrix.single none (some (true, a)) 1)
  have e1 : rhoP K a * rhoP K a = 1 := by
    unfold rhoP
    split_ifs <;> ring
  have e2 : -thO K (some (false, a) : IdxO N M) none = rhoP K a := by
    rw [thO_fn]
    unfold rhoP
    split_ifs <;> ring
  rw [e2, smul_add, smul_smul, e1, one_smul, add_comm]

theorem FM_tn (a : Idx N M) :
    FM K (Matrix.single (some (true, a)) (none : IdxO N M) (1 : K)) = mat K true (.Rm a) := by
  rw [FM_single]
  show Matrix.single (some (true, a)) (none : IdxO N M) 1
      + (-thO K (none : IdxO N M) (some (false, a))) • Matrix.single none (some (false, a)) 1
    = Matrix.single (some (true, a)) none 1 - Matrix.single none (some (false, a)) 1
  rw [thO_nf, neg_one_smul, sub_eq_add_neg]

theorem FM_nf (a : Idx N M) :
    FM K (Matrix.single (none : IdxO N M) (some (false, a)) (1 : K)) = -mat K true (.Rm a) := by
  rw [FM_single]
  show Matrix.single (none : IdxO N M) (some (false, a)) 1
      + (-thO K (some (true, a)) (none : IdxO N M)) • Matrix.single (some (true, a)) none 1
    = -(Matrix.single (some (true, a)) none 1 - Matrix.single none (some (false, a)) 1)
  rw [thO_tn, neg_one_smul]
  abel

theorem FM_nn : FM K (Matrix.single (none : IdxO N M) none (1 : K)) = 0 := by
  rw [FM_single]
  show Matrix.single (none : IdxO N M) none 1
      + (-thO K (none : IdxO N M) none) • Matrix.single none none 1 = 0
  rw [thO_nn, neg_one_smul, add_neg_cancel]

/-- The matrices of the generators are fixed by `X ↦ -X*`. -/
theorem starM_mat (odd : Bool) (g : Gen N M) : starM K (mat K odd g) = -mat K odd g := by
  cases g with
  | T a b => rw [← FM_ff odd a b, starM_FM]
  | P a b => rw [← FM_ft odd a b, starM_FM]
  | Q a b => rw [← FM_tf odd a b, starM_FM]
  | Rp a =>
    cases odd
    · show starM K 0 = -0
      rw [starM_zero, neg_zero]
    · rw [← FM_fn a, starM_FM]
  | Rm a =>
    cases odd
    · show starM K 0 = -0
      rw [starM_zero, neg_zero]
    · rw [← FM_tn a, starM_FM]

end OddSingularVector
