/-
The product of the shifted Casimir operators of `gl(M)` and `sp(2N)` as a double chain sum, in the
model of the Borel subalgebra (II).

`WE λ i₀ e = PglE(CasE SdE) (PspE(CasE SeE) (F_{i₀,(0,e)} vac))`, where `PspE` is the product of
the factors `X - cspE x` over the inner positions `x` before `i₀` (`rowsE`) and `PglE` the product
of the factors `X - cglE k` over the `ε`'s `k` after `e` (`colsE`). By (T1), (T2) and the chain sums
of `OSP/ChainAbs.lean`, `WE` is the double sum over the chains of the two blocks with the
coefficients `(-4)^{|I|} ∏ (cspE i₀ - cspE x) · (-2)^{|J|} ∏ (cglE e - cglE k)` (`WE_eq_sum`), and
each term is the action on the vacuum of the corresponding term of `chainE` (`chainPairVecE`).
-/
import OddSingularVector.OSPE.ChainModel
import OddSingularVector.OSP.ChainModel

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The positions of the two blocks -/

/-- The positions of the inner block in the order (II). -/
def SeNE (N M : ℕ) : Finset ℕ := Finset.Ico M (M + 2 * N)

theorem atE_mem_SeE {n : ℕ} (hn : n ∈ SeNE N M) : (atE n : IdxO N M) ∈ (SeE : Finset (IdxO N M)) := by
  have h := Finset.mem_Ico.mp hn
  unfold atE
  rw [dite_neg' (by omega)]
  by_cases h₂ : n < M + N
  · rw [dite_pos' h₂]
    exact mem_SeE.mpr ⟨false, _, rfl, by simp; omega⟩
  · rw [dite_neg' h₂, dite_pos' (by omega)]
    exact mem_SeE.mpr ⟨true, _, rfl, by simp; omega⟩

theorem posE_mem_SeN {i : IdxO N M} (hi : i ∈ (SeE : Finset (IdxO N M))) : posE i ∈ SeNE N M := by
  obtain ⟨b, a, rfl, ha⟩ := mem_SeE.mp hi
  rw [SeNE, Finset.mem_Ico]
  cases b
  · rw [posE_false, ordE_lt_N a ha]
    omega
  · rw [posE_true, ordE_lt_N a ha]
    omega

theorem posE_atE_SeN {n : ℕ} (hn : n ∈ SeNE N M) : posE (atE n : IdxO N M) = n :=
  posE_atE (by have := Finset.mem_Ico.mp hn; omega)

theorem rowsE_eq {i₀ : IdxO N M} (hi : i₀ ∈ (SeE : Finset (IdxO N M))) :
    rowsE M (posE i₀) = (SeNE N M).filter (· < posE i₀) := by
  have h := Finset.mem_Ico.mp (posE_mem_SeN hi)
  ext n
  rw [rowsE, Finset.mem_Ico, Finset.mem_filter, SeNE, Finset.mem_Ico]
  omega

/-- A sum over the inner block before `i`, as a sum over positions. -/
theorem sum_SeE_filter {V : Type*} [AddCommMonoid V] (g : IdxO N M → V) (i : IdxO N M) :
    ∑ l ∈ (SeE : Finset (IdxO N M)).filter (fun l => posE l < posE i), g l
      = ∑ m ∈ (SeNE N M).filter (· < posE i), g (atE m) := by
  refine Finset.sum_nbij' posE atE (fun l hl => ?_) (fun m hm => ?_) (fun l hl => ?_)
    (fun m hm => ?_) (fun l hl => ?_)
  · have hl' := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨posE_mem_SeN hl'.1, hl'.2⟩
  · have hm' := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨atE_mem_SeE hm'.1, ?_⟩
    rw [posE_atE_SeN hm'.1]
    exact hm'.2
  · exact atE_posE l
  · exact posE_atE_SeN (Finset.mem_filter.mp hm).1
  · rw [atE_posE]

/-- The outer positions, as positions of `Idx N M`. -/
def SdIE (N M : ℕ) : Finset (Idx N M) := Finset.univ.filter (fun k : Idx N M => N ≤ (k : ℕ))

theorem colsE_eq {e : Idx N M} (he : N ≤ (e : ℕ)) : colsE e = (SdIE N M).filter (e < ·) := by
  ext k
  rw [colsE, Finset.mem_filter, Finset.mem_filter, SdIE, Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨⟨Finset.mem_univ _, le_trans he (le_of_lt (Fin.lt_def.mp h))⟩, h⟩
  · rintro ⟨_, h⟩
    exact ⟨Finset.mem_univ _, h⟩

theorem fe_mem_SdE {k : Idx N M} (hk : N ≤ (k : ℕ)) :
    (some (false, k) : IdxO N M) ∈ (SdE : Finset (IdxO N M)) := mem_SdE.mpr ⟨k, rfl, hk⟩

/-- A sum over the outer positions after `e`, as a sum over `Idx N M`. -/
theorem sum_SdE_filter {V : Type*} [AddCommMonoid V] (g : IdxO N M → V) {e : Idx N M}
    (he : N ≤ (e : ℕ)) :
    ∑ k ∈ (SdE : Finset (IdxO N M)).filter (fun k => posE (some (false, e)) < posE k), g k
      = ∑ k ∈ colsE e, g (some (false, k)) := by
  rw [colsE_eq he]
  symm
  refine Finset.sum_nbij' (fun k => some (false, k))
    (fun x => match x with | some (_, a) => a | none => e) (fun k hk => ?_) (fun x hx => ?_)
    (fun k hk => rfl) (fun x hx => ?_) (fun k hk => rfl)
  · have hk' := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨fe_mem_SdE (Finset.mem_filter.mp hk'.1).2, ?_⟩
    rw [posE_false, posE_false, ordE_ge_N e he, ordE_ge_N k (Finset.mem_filter.mp hk'.1).2]
    have := Fin.lt_def.mp hk'.2
    omega
  · have hx' := Finset.mem_filter.mp hx
    obtain ⟨a, rfl, ha⟩ := mem_SdE.mp hx'.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, ?_⟩
    have h2 := hx'.2
    rw [posE_false, posE_false, ordE_ge_N e he, ordE_ge_N a ha] at h2
    show e < a
    exact Fin.lt_def.mpr (by omega)
  · obtain ⟨a, rfl, _⟩ := mem_SdE.mp (Finset.mem_filter.mp hx).1
    rfl

/-! ### Commutation with the Casimir operators -/

/-- `ThFE x y` commutes with `CasE S` when the two entries of `FM E_{x,y}` do not leave `S`. -/
theorem commute_ThFE_CasE (lam : Idx N M → K) (S : Finset (IdxO N M)) (x y : IdxO N M)
    (h1 : x ∈ S ↔ y ∈ S) (h2 : barO y ∈ S ↔ barO x ∈ S) :
    Commute (ThFE lam x y) (CasE lam S) := by
  refine CasE_comm lam S (pvV x y) (FM K (Matrix.single x y 1)) (FM_single_parity x y)
    (starM_FM _) fun a b hne => ?_
  rw [FM_single_apply] at hne
  by_cases e1 : x = a ∧ y = b
  · obtain ⟨rfl, rfl⟩ := e1
    exact h1
  · by_cases e2 : barO y = a ∧ barO x = b
    · obtain ⟨rfl, rfl⟩ := e2
      exact h2
    · rw [ite_neg' e1, ite_neg' e2, mul_zero, add_zero] at hne
      exact absurd rfl hne

theorem barO_not_mem_SeE_of_SdE {i : IdxO N M} (h : i ∈ (SdE : Finset (IdxO N M))) :
    barO i ∉ (SeE : Finset (IdxO N M)) := fun h' => by
  have := barO_mem_SeE h'
  rw [barO_barO] at this
  exact SeE_ne_SdE this h rfl

theorem not_mem_SeE_of_SdE {i : IdxO N M} (h : i ∈ (SdE : Finset (IdxO N M))) :
    i ∉ (SeE : Finset (IdxO N M)) := fun h' => SeE_ne_SdE h' h rfl

theorem not_mem_SdE_of_SeE {i : IdxO N M} (h : i ∈ (SeE : Finset (IdxO N M))) :
    i ∉ (SdE : Finset (IdxO N M)) := fun h' => SeE_ne_SdE h h' rfl

/-- An inner letter commutes with the Casimir operator of the inner block. -/
theorem commute_inner_CasE_SeE (lam : Idx N M → K) {x y : IdxO N M}
    (hx : x ∈ (SeE : Finset (IdxO N M))) (hy : y ∈ (SeE : Finset (IdxO N M))) :
    Commute (ThFE lam x y) (CasE lam SeE) :=
  commute_ThFE_CasE lam SeE x y (iff_of_true hx hy)
    (iff_of_true (barO_mem_SeE hy) (barO_mem_SeE hx))

/-- An inner letter commutes with the Casimir operator of the outer block. -/
theorem commute_inner_CasE_SdE (lam : Idx N M → K) {x y : IdxO N M}
    (hx : x ∈ (SeE : Finset (IdxO N M))) (hy : y ∈ (SeE : Finset (IdxO N M))) :
    Commute (ThFE lam x y) (CasE lam SdE) :=
  commute_ThFE_CasE lam SdE x y (iff_of_false (not_mem_SdE_of_SeE hx) (not_mem_SdE_of_SeE hy))
    (iff_of_false (not_mem_SdE_of_SeE (barO_mem_SeE hy))
      (not_mem_SdE_of_SeE (barO_mem_SeE hx)))

/-- An outer letter commutes with the Casimir operator of the outer block. -/
theorem commute_outer_CasE_SdE (lam : Idx N M → K) {x y : IdxO N M}
    (hx : x ∈ (SdE : Finset (IdxO N M))) (hy : y ∈ (SdE : Finset (IdxO N M))) :
    Commute (ThFE lam x y) (CasE lam SdE) :=
  commute_ThFE_CasE lam SdE x y (iff_of_true hx hy)
    (iff_of_false (barO_not_mem_SdE hy) (barO_not_mem_SdE hx))

/-- An outer letter commutes with the Casimir operator of the inner block. -/
theorem commute_outer_CasE_SeE (lam : Idx N M → K) {x y : IdxO N M}
    (hx : x ∈ (SdE : Finset (IdxO N M))) (hy : y ∈ (SdE : Finset (IdxO N M))) :
    Commute (ThFE lam x y) (CasE lam SeE) :=
  commute_ThFE_CasE lam SeE x y (iff_of_false (not_mem_SeE_of_SdE hx) (not_mem_SeE_of_SdE hy))
    (iff_of_false (barO_not_mem_SeE_of_SdE hy) (barO_not_mem_SeE_of_SdE hx))

/-- The two Casimir operators commute. -/
theorem commute_CasE_SdE_SeE (lam : Idx N M → K) :
    Commute (CasE lam SdE) (CasE lam SeE) := by
  unfold CasE
  refine Commute.sum_left _ _ _ fun i hi => Commute.sum_left _ _ _ fun j hj => ?_
  exact ((commute_outer_CasE_SeE lam hi hj).mul_left
    (commute_outer_CasE_SeE lam hj hi)).smul_left _

/-! ### The element `FO x y` acts as `ThFE x y` -/

theorem repE_FO (lam : Idx N M → K) {x y : IdxO N M} (hx : x ≠ none) (hy : y ≠ none) :
    repE lam (FO K false x y) = ThFE lam x y := by
  unfold ThFE
  rcases x with _ | ⟨_ | _, a⟩
  · exact absurd rfl hx
  all_goals rcases y with _ | ⟨_ | _, b⟩
  · exact absurd rfl hy
  · show repE lam (gen K false (.T a b)) = _
    rw [repE_gen, FM_ff false]
  · show repE lam (gen K false (.P a b)) = _
    rw [repE_gen, FM_ft false]
  · exact absurd rfl hy
  · show repE lam (gen K false (.Q a b)) = _
    rw [repE_gen, FM_tf false]
  · show repE lam (sigT K b a • gen K false (.T b a)) = _
    rw [map_smul, repE_gen, FM_tt false, map_smul]

/-! ### Chains as actions of elements of the enveloping algebra -/

/-- A chain of the inner block is the action of the product `chainDownE`. -/
theorem chainVec_spE (lam : Idx N M → K) (E : ℕ → Fock K (DVE N M) 0) :
    ∀ (l : List ℕ) (n : ℕ), n ∈ SeNE N M → (∀ x ∈ l, x ∈ SeNE N M) →
      chainVec (fun n l => ThFE lam (atE n) (atE l)) E n l
        = repE lam (chainDownE K (n :: l)) (E (l.getLastD n))
  | [], n, _, _ => by
    show E n = repE lam 1 (E n)
    rw [map_one, Module.End.one_apply]
  | x :: xs, n, hn, hl => by
    have hx := hl x List.mem_cons_self
    show ThFE lam (atE n) (atE x) (chainVec (fun n l => ThFE lam (atE n) (atE l)) E x xs)
      = repE lam (FO K false (atE n) (atE x) * chainDownE K (x :: xs))
          (E ((x :: xs).getLastD n))
    rw [chainVec_spE lam E xs x hx (fun y hy => hl y (List.mem_cons_of_mem _ hy)), map_mul,
      Module.End.mul_apply, repE_FO lam (SeE_ne_none (atE_mem_SeE hn))
        (SeE_ne_none (atE_mem_SeE hx)), List.getLastD_cons]

/-- A chain of the outer block is the action of the product `chainUpO`. -/
theorem chainVec_glE (lam : Idx N M → K) (E : Idx N M → Fock K (DVE N M) 0) :
    ∀ (l : List (Idx N M)) (p : Idx N M),
      chainVec (fun k k' => ThFE lam (some (false, k')) (some (false, k))) E p l
        = repE lam (chainUpO K false (p :: l)) (E (l.getLastD p))
  | [], p => by
    show E p = repE lam 1 (E p)
    rw [map_one, Module.End.one_apply]
  | k :: ks, p => by
    show ThFE lam (some (false, k)) (some (false, p))
        (chainVec (fun k k' => ThFE lam (some (false, k')) (some (false, k))) E k ks)
      = repE lam (gen K false (.T k p) * chainUpO K false (k :: ks)) (E ((k :: ks).getLastD p))
    rw [chainVec_glE lam E ks k, map_mul, Module.End.mul_apply, repE_gen, List.getLastD_cons]
    unfold ThFE
    rw [FM_ff false]

/-! ### The two products of Casimir factors as chain sums -/

/-- The product of the factors of the Casimir operator of `sp(2N)` over the rows before `i₀`. -/
noncomputable def PspE (lam : Idx N M → K) (i₀ : IdxO N M) : Polynomial K :=
  ∏ n ∈ rowsE M (posE i₀), (Polynomial.X - Polynomial.C (cspE lam (atE n)))

/-- The product of the factors of the Casimir operator of `gl(M)` over the columns after `e`. -/
noncomputable def PglE (lam : Idx N M → K) (e : Idx N M) : Polynomial K :=
  ∏ k ∈ colsE e, (Polynomial.X - Polynomial.C (cglE lam (some (false, k))))

/-- **The Casimir candidate of (II).** -/
noncomputable def WE (lam : Idx N M → K) (i₀ : IdxO N M) (e : Idx N M) : Fock K (DVE N M) 0 :=
  Polynomial.aeval (CasE lam SdE) (PglE lam e)
    (Polynomial.aeval (CasE lam SeE) (PspE lam i₀) (ThFE lam i₀ (some (false, e)) vac))

theorem aeval_PspE_chain (lam : Idx N M → K) {i₀ j : IdxO N M}
    (hi : i₀ ∈ (SeE : Finset (IdxO N M))) (hj : j ∈ (SdE : Finset (IdxO N M))) :
    Polynomial.aeval (CasE lam SeE) (PspE lam i₀) (ThFE lam i₀ j vac)
      = ∑ I ∈ (rowsE M (posE i₀)).powerset,
          ((-4 : K) ^ I.card * ∏ x ∈ rowsE M (posE i₀) \ I,
              (cspE lam i₀ - cspE lam (atE x)))
            • chainVec (fun n l => ThFE lam (atE n) (atE l)) (fun n => ThFE lam (atE n) j vac)
                (posE i₀) (I.sort (· ≥ ·)) := by
  classical
  have hcomm : ∀ n ∈ SeNE N M, ∀ l ∈ SeNE N M,
      Commute (ThFE lam (atE n) (atE l)) (CasE lam SeE) := fun n hn l hl =>
    commute_inner_CasE_SeE lam (atE_mem_SeE hn) (atE_mem_SeE hl)
  have hT : ∀ n ∈ SeNE N M, CasE lam SeE (ThFE lam (atE n) j vac)
      = cspE lam (atE n) • ThFE lam (atE n) j vac
        + (-4 : K) • ∑ l ∈ (SeNE N M).filter (· < n),
            ThFE lam (atE n) (atE l) (ThFE lam (atE l) j vac) := by
    intro n hn
    rw [CasE_SeE_vac' lam (atE_mem_SeE hn) hj,
      sum_SeE_filter (fun l => ThFE lam (atE n) l (ThFE lam l j vac)), posE_atE_SeN hn]
  have key := chainSum_eq_aeval (SeNE N M) (fun n => cspE lam (atE n)) (-4)
    (CasE lam SeE) (fun n l => ThFE lam (atE n) (atE l)) (fun n => ThFE lam (atE n) j vac)
    hcomm hT (posE_mem_SeN hi)
  rw [← rowsE_eq hi] at key
  simp only [atE_posE] at key
  unfold PspE
  exact key

theorem aeval_PglE_chain (lam : Idx N M → K) {i : IdxO N M}
    (hi : i ∈ (SeE : Finset (IdxO N M))) {e : Idx N M} (he : N ≤ (e : ℕ)) :
    Polynomial.aeval (CasE lam SdE) (PglE lam e) (ThFE lam i (some (false, e)) vac)
      = ∑ J ∈ (colsE e).powerset,
          ((-2 : K) ^ J.card * ∏ k ∈ colsE e \ J,
              (cglE lam (some (false, e)) - cglE lam (some (false, k))))
            • chainVec (fun k k' => ThFE lam (some (false, k')) (some (false, k)))
                (fun k => ThFE lam i (some (false, k)) vac) e (J.sort (· ≤ ·)) := by
  classical
  have hmem : ∀ k ∈ SdIE N M, (some (false, k) : IdxO N M) ∈ (SdE : Finset (IdxO N M)) :=
    fun k hk => fe_mem_SdE (Finset.mem_filter.mp hk).2
  have hcomm : ∀ k ∈ SdIE N M, ∀ k' ∈ SdIE N M,
      Commute (ThFE lam (some (false, k')) (some (false, k))) (CasE lam SdE) :=
    fun k hk k' hk' => commute_outer_CasE_SdE lam (hmem k' hk') (hmem k hk)
  have hT : ∀ k ∈ SdIE N M, CasE lam SdE (ThFE lam i (some (false, k)) vac)
      = cglE lam (some (false, k)) • ThFE lam i (some (false, k)) vac
        + (-2 : K) • ∑ k' ∈ (SdIE N M).filter (k < ·),
            ThFE lam (some (false, k')) (some (false, k)) (ThFE lam i (some (false, k')) vac) := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    rw [CasE_SdE_vac' lam hi (hmem k hk),
      sum_SdE_filter (fun k' => ThFE lam k' (some (false, k)) (ThFE lam i k' vac)) hk',
      colsE_eq hk']
  have key := chainSum_eq_aeval_gt (SdIE N M) (fun k => cglE lam (some (false, k))) (-2)
    (CasE lam SdE) (fun k k' => ThFE lam (some (false, k')) (some (false, k)))
    (fun k => ThFE lam i (some (false, k)) vac) hcomm hT
    (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)
  rw [← colsE_eq he] at key
  unfold PglE
  exact key

/-! ### The candidate as a double sum over chains -/

theorem getLastD_indE {α : Type*} (P : α → Prop) :
    ∀ (l : List α) (a : α), P a → (∀ x ∈ l, P x) → P (l.getLastD a)
  | [], _, ha, _ => ha
  | x :: xs, a, _, hl => by
    rw [List.getLastD_cons]
    exact getLastD_indE P xs x (hl x List.mem_cons_self)
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

/-- The vector of a pair of chains: the action on the vacuum of a term of `chainE`. -/
noncomputable def chainPairVecE (lam : Idx N M → K) (i₀ : IdxO N M) (e : Idx N M)
    (I : Finset ℕ) (J : Finset (Idx N M)) : Fock K (DVE N M) 0 :=
  repE lam (chainDownE K (posE i₀ :: I.sort (· ≥ ·)) * chainUpO K false (e :: J.sort (· ≤ ·))
    * FO K false (atE ((I.sort (· ≥ ·)).getLastD (posE i₀)))
        (some (false, (J.sort (· ≤ ·)).getLastD e))) vac

/-- **The Casimir candidate is a sum over the pairs of chains**, with the coefficients given by the
Casimir scalars. -/
theorem WE_eq_sum (lam : Idx N M → K) {i₀ : IdxO N M} (hi : i₀ ∈ (SeE : Finset (IdxO N M)))
    {e : Idx N M} (he : N ≤ (e : ℕ)) :
    WE lam i₀ e
      = ∑ I ∈ (rowsE M (posE i₀)).powerset, ∑ J ∈ (colsE e).powerset,
          (((-4 : K) ^ I.card * ∏ x ∈ rowsE M (posE i₀) \ I,
              (cspE lam i₀ - cspE lam (atE x)))
            * ((-2 : K) ^ J.card * ∏ k ∈ colsE e \ J,
              (cglE lam (some (false, e)) - cglE lam (some (false, k)))))
          • chainPairVecE lam i₀ e I J := by
  classical
  unfold WE
  rw [aeval_PspE_chain lam hi (fe_mem_SdE he), map_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hn₀ : posE i₀ ∈ SeNE N M := posE_mem_SeN hi
  have hIS : ∀ x ∈ I.sort (· ≥ ·), x ∈ SeNE N M := by
    intro x hx
    have h1 : x ∈ rowsE M (posE i₀) :=
      Finset.mem_powerset.mp hI ((Finset.mem_sort _).mp hx)
    rw [rowsE_eq hi] at h1
    exact (Finset.mem_filter.mp h1).1
  have hTL : ∀ a b : ℕ, a ∈ SeNE N M → b ∈ SeNE N M →
      Polynomial.aeval (CasE lam SdE) (PglE lam e) * ThFE lam (atE a) (atE b)
      = ThFE lam (atE a) (atE b) * Polynomial.aeval (CasE lam SdE) (PglE lam e) := by
    intro a b ha hb
    exact (commute_aeval_right
      (commute_inner_CasE_SdE lam (atE_mem_SeE ha) (atE_mem_SeE hb)) _).eq.symm
  have h1 := apply_chainVec _ (fun n l => ThFE lam (atE n) (atE l))
    (fun n => ThFE lam (atE n) (some (false, e)) vac) (fun n => n ∈ SeNE N M) hTL
    (I.sort (· ≥ ·)) (posE i₀) hn₀ hIS
  have hlast : (atE ((I.sort (· ≥ ·)).getLastD (posE i₀)) : IdxO N M) ∈ (SeE : Finset (IdxO N M)) :=
    atE_mem_SeE (getLastD_indE (fun n => n ∈ SeNE N M) _ _ hn₀ hIS)
  rw [map_smul, h1, chainVec_spE lam _ (I.sort (· ≥ ·)) (posE i₀) hn₀ hIS]
  rw [aeval_PglE_chain lam hlast he, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, smul_smul, chainVec_glE lam _ (J.sort (· ≤ ·)) e]
  unfold chainPairVecE
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    repE_FO lam (SeE_ne_none hlast) (Option.some_ne_none _)]

end OddSingularVector
