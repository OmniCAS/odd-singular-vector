/-
The element `S2` and the hyperplane `Atypical2` of the second Borel subalgebra of `gl(m|n)`
(`Defs/GLSecond.lean`) under `φ = phiGl2 K m n` (`GlSecond/Iso.lean`), for `p < m ≤ q`, `σ = finAddFlip`,
`λ' = λ ∘ σ⁻¹`, `p' = σ q < n ≤ q' = σ p`:

* `phiGl2_chainProd`: `φ` maps the product along a list to the product along its image;
* `sort_map_finAddFlip_Gl2`: `σ(J)` in decreasing order is `σ` of the even positions of `J` (decreasing),
  then `σ` of the odd positions of `J` (decreasing), since `σ` maps the even positions increasingly onto
  `[n, n + m)` and the odd positions increasingly onto `[0, n)`; so `φ(E_J) = E_{σ(J)}` (`phiGl2_EJ2`);
* `Ioo_finAddFlip_Gl2`: the positions strictly between `p'` and `q'` are the images of the odd
  positions `> q` and the even positions `< p`;
* `cCoeff_finAddFlip_Gl2`: `c'_{σ r} = c_r` (`cCoeff` of `gl(n|m)`, `cCoeff2` of `gl(m|n)`);
* `phiGl2_S2`: **`φ(S2 λ p q) = S λ' p' q'`**;
* `atypical2_iff_Gl2`: `Atypical2 λ p q ↔ Atypical λ' p' q'`.
-/
import OddSingularVector.GlSecond.Iso

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {m n : ℕ}

theorem phiGl2_chainProd : ∀ l : List (Idx m n),
    phiGl2 K m n (chainProd K l) = chainProd K (l.map finAddFlip)
  | [] => map_one _
  | [_] => map_one _
  | a :: b :: l => by
    show phiGl2 K m n (E K a b * chainProd K (b :: l))
      = E K (finAddFlip a) (finAddFlip b) * chainProd K ((b :: l).map finAddFlip)
    rw [map_mul, phiGl2_E, phiGl2_chainProd (b :: l)]

theorem le_finAddFlip_even_Gl2 {a b : Idx m n} (ha : (a : ℕ) < m) (hb : (b : ℕ) < m) (h : a ≥ b) :
    (finAddFlip a : Idx n m) ≥ finAddFlip b := by
  rw [ge_iff_le, Fin.le_def, val_finAddFlip_Gl2, val_finAddFlip_Gl2, ite_eq_left ha, ite_eq_left hb]
  rw [ge_iff_le, Fin.le_def] at h
  omega

theorem le_finAddFlip_odd_Gl2 {a b : Idx m n} (ha : m ≤ (a : ℕ)) (hb : m ≤ (b : ℕ)) (h : a ≥ b) :
    (finAddFlip a : Idx n m) ≥ finAddFlip b := by
  rw [ge_iff_le, Fin.le_def, val_finAddFlip_Gl2, val_finAddFlip_Gl2, ite_eq_right (not_lt.mpr ha),
    ite_eq_right (not_lt.mpr hb)]
  rw [ge_iff_le, Fin.le_def] at h
  omega

theorem le_finAddFlip_even_odd_Gl2 {a b : Idx m n} (ha : (a : ℕ) < m) (hb : m ≤ (b : ℕ)) :
    (finAddFlip a : Idx n m) ≥ finAddFlip b := by
  have := b.isLt
  rw [ge_iff_le, Fin.le_def, val_finAddFlip_Gl2, val_finAddFlip_Gl2, ite_eq_left ha,
    ite_eq_right (not_lt.mpr hb)]
  omega

/-- `σ(J)` in decreasing order: first the images of the even positions, then those of the odd
positions, each decreasing. -/
theorem sort_map_finAddFlip_Gl2 (J : Finset (Idx m n)) :
    (J.map (finAddFlip : Idx m n ≃ Idx n m).toEmbedding).sort (· ≥ ·)
      = ((J.filter fun r : Idx m n => (r : ℕ) < m).sort (· ≥ ·)).map finAddFlip
        ++ ((J.filter fun r : Idx m n => m ≤ (r : ℕ)).sort (· ≥ ·)).map finAddFlip := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
  · exact pairwise_sort _ _
  · rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨?_, ?_, ?_⟩
    · refine (pairwise_sort _ _).imp_of_mem fun ha hb hab => ?_
      rw [mem_sort, mem_filter] at ha hb
      exact le_finAddFlip_even_Gl2 ha.2 hb.2 hab
    · refine (pairwise_sort _ _).imp_of_mem fun ha hb hab => ?_
      rw [mem_sort, mem_filter] at ha hb
      exact le_finAddFlip_odd_Gl2 ha.2 hb.2 hab
    · intro a ha b hb
      rw [List.mem_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      rw [mem_sort, mem_filter] at hx hy
      exact le_finAddFlip_even_odd_Gl2 hx.2 hy.2
  · apply List.perm_of_nodup_nodup_toFinset_eq (sort_nodup _ _)
    · rw [List.nodup_append]
      refine ⟨(sort_nodup _ _).map finAddFlip.injective, (sort_nodup _ _).map finAddFlip.injective,
        ?_⟩
      intro a ha b hb hab
      rw [List.mem_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      rw [mem_sort, mem_filter] at hx hy
      have e := finAddFlip.injective hab
      subst e
      omega
    · ext x
      simp only [List.mem_toFinset, List.mem_append, List.mem_map, mem_sort, mem_filter, mem_map,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases h : (y : ℕ) < m
        · exact Or.inl ⟨y, ⟨hy, h⟩, rfl⟩
        · exact Or.inr ⟨y, ⟨hy, not_lt.mp h⟩, rfl⟩
      · rintro (⟨y, ⟨hy, _⟩, rfl⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
        · exact ⟨y, hy, rfl⟩
        · exact ⟨y, hy, rfl⟩

/-- `φ(E_J) = E_{σ(J)}`. -/
theorem phiGl2_EJ2 (p q : Idx m n) (J : Finset (Idx m n)) :
    phiGl2 K m n (EJ2 K p q J)
      = EJ K (finAddFlip q) (finAddFlip p) (J.map (finAddFlip : Idx m n ≃ Idx n m).toEmbedding) := by
  unfold EJ2 EJ
  rw [phiGl2_chainProd, sort_map_finAddFlip_Gl2]
  simp only [List.map_cons, List.map_append, List.map_nil, List.append_assoc]

/-- The positions strictly between `σ q` and `σ p`. -/
theorem Ioo_finAddFlip_Gl2 {p q : Idx m n} (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ)) :
    Ioo (finAddFlip q : Idx n m) (finAddFlip p)
      = (Ioi q ∪ Iio p).map (finAddFlip : Idx m n ≃ Idx n m).toEmbedding := by
  have hq' := q.isLt
  ext r
  simp only [mem_Ioo, mem_map, mem_union, mem_Ioi, mem_Iio, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨finAddFlip r, ?_, finAddFlip_finAddFlip_Gl2 r⟩
    have hr := r.isLt
    rw [Fin.lt_def, val_finAddFlip_Gl2, ite_eq_right (not_lt.mpr hq)] at h1
    rw [Fin.lt_def, val_finAddFlip_Gl2, ite_eq_left hp] at h2
    rw [Fin.lt_def, Fin.lt_def, val_finAddFlip_Gl2]
    split_ifs with h <;> omega
  · rintro ⟨s, hs, rfl⟩
    have hs' := s.isLt
    rw [Fin.lt_def, Fin.lt_def] at hs
    rw [Fin.lt_def, Fin.lt_def, val_finAddFlip_Gl2, val_finAddFlip_Gl2, val_finAddFlip_Gl2,
      ite_eq_right (not_lt.mpr hq), ite_eq_left hp]
    split_ifs with h <;> omega

/-- `c'_{σ r} = c_r`. -/
theorem cCoeff_finAddFlip_Gl2 (lam : Idx m n → K) {p q : Idx m n} (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) (r : Idx m n) :
    cCoeff (fun i : Idx n m => lam (finAddFlip i)) (finAddFlip q) (finAddFlip p) (finAddFlip r)
      = cCoeff2 lam p q r := by
  unfold cCoeff cCoeff2
  simp only [finAddFlip_finAddFlip_Gl2, finAddFlip_lt_Gl2]
  by_cases hr : (r : ℕ) < m
  · rw [ite_eq_right (not_not.mpr hr), ite_eq_left hr, val_finAddFlip_Gl2, val_finAddFlip_Gl2, ite_eq_left hp,
      ite_eq_left hr]
    push_cast
    ring
  · rw [ite_eq_left hr, ite_eq_right hr, val_finAddFlip_Gl2, val_finAddFlip_Gl2, ite_eq_right hr,
      ite_eq_right (not_lt.mpr hq), Nat.cast_sub (not_lt.mp hr), Nat.cast_sub hq]
    ring

/-- **`φ(S2 λ p q) = S λ' p' q'`.** -/
theorem phiGl2_S2 (lam : Idx m n → K) {p q : Idx m n} (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ)) :
    phiGl2 K m n (S2 lam p q)
      = S (fun i : Idx n m => lam (finAddFlip i)) (finAddFlip q) (finAddFlip p) := by
  unfold S2 S
  rw [map_sum]
  refine sum_equiv (Equiv.finsetCongr finAddFlip) ?_ ?_
  · intro J
    rw [Equiv.finsetCongr_apply, Ioo_finAddFlip_Gl2 hp hq, mem_powerset, mem_powerset,
      map_subset_map]
  · intro J _
    rw [map_smul, phiGl2_EJ2, Equiv.finsetCongr_apply]
    congr 1
    unfold dJ
    rw [Ioo_finAddFlip_Gl2 hp hq, ← Finset.map_sdiff, prod_map]
    refine prod_congr rfl fun r _ => ?_
    rw [Equiv.coe_toEmbedding, cCoeff_finAddFlip_Gl2 lam hp hq]

/-- The hyperplanes correspond. -/
theorem atypical2_iff_Gl2 (lam : Idx m n → K) {p q : Idx m n} (hp : (p : ℕ) < m)
    (hq : m ≤ (q : ℕ)) :
    Atypical2 lam p q
      ↔ Atypical (fun i : Idx n m => lam (finAddFlip i)) (finAddFlip q) (finAddFlip p) := by
  unfold Atypical2 Atypical
  simp only [finAddFlip_finAddFlip_Gl2]
  rw [val_finAddFlip_Gl2, val_finAddFlip_Gl2, ite_eq_right (not_lt.mpr hq), ite_eq_left hp, Nat.cast_sub hq]
  push_cast
  constructor <;> intro h <;> linear_combination h

end OddSingularVector
