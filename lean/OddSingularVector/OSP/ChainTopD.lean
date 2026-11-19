/-
The top term of the candidate for `osp(2M|2N)` and `β = δ_s + ε_t`.

The positions of the block of the `ε`'s are `N, …, r-1` and `r+1, …, 2r-N` (`r = N + M`): there is
a gap at `r`, and the positions `r-1` and `r+1` (the vectors of weights `ε_M` and `-ε_M`) form a
fork, because the root vector between them is zero.

* `chainSum_fork_start`, `chainSum_fork`: the top term of a chain sum through a fork, in a filtered
  module.
* `ThF_bar_eq_zero`, `FM_so_opp`, `ellM_so_fork`, `cso_sub_fork`: the operators and the scalars at
  the fork.
* `wCas_top_D1`, `wCas_top_D2`, `wCas_top_D3`: the top term of the candidate in the three cases
  `M = 1`; `M ≥ 2` and `t = M`; `M ≥ 2` and `t < M`.
* `wCas_top_D`: in all cases the top term is a non-zero constant times `ellO false lam i₀` times a
  fixed vector.
-/
import OddSingularVector.OSP.ChainTop

namespace OddSingularVector

open Finset

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### A chain sum through a fork, in a filtered module -/

/-- The chain sum over one element `a` that starts at `b`, when `L b a = 0`. -/
theorem chainSum_singleton_of_zero {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}
    [LinearOrder ι] (c : ι → K) (κ γ : K) (L : ι → ι → Module.End K V) (E : ι → V) {a b : ι}
    (hzero : L b a = 0) :
    chainSum c κ L E γ (insert a ∅) b = (γ - c a) • E b := by
  rw [chainSum_insert c κ L E γ (fun x hx => absurd hx (Finset.notMem_empty x)), chainSum_empty,
    chainSum_empty, hzero, LinearMap.zero_apply, smul_zero, add_zero]

/-- **The chain sum that starts at the upper element of a fork.** The elements `f 0 < ⋯ < f (n+1)`
are followed by `b`, and `L b (f (n+1)) = 0`: the chain sum over `f 0, …, f (n+1)` that starts at
`b` has one degree less than expected, and its top term goes through `f n`. -/
theorem chainSum_fork_start {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*} [LinearOrder ι]
    (F : ℤ → Submodule K V) (hF : Monotone F)
    (c : ι → K) (κ γ : K) (L L' : ι → ι → Module.End K V) (E : ι → V)
    (Q : ι → Prop) (f : ℕ → ι) (n : ℕ) (d : ℤ) (t₀ : V) (b : ι)
    (hf : ∀ j k, j < k → k ≤ n + 1 → f j < f k)
    (hQ : ∀ k, k ≤ n + 1 → Q (f k)) (hb : Q b)
    (hL : ∀ i x (e : ℤ) (u : V), u ∈ F e → L i x u ∈ F (e + 1))
    (hL' : ∀ i x (e : ℤ) (u : V), u ∈ F e → L' i x u ∈ F (e + 1))
    (hLL' : ∀ i x, Q i → Q x → x < i → ∀ (e : ℤ) (u : V), u ∈ F e → L i x u - L' i x u ∈ F e)
    (h0 : ∀ i, Q i → E i ∈ F d) (ht₀ : t₀ ∈ F d) (h1 : E (f 0) - t₀ ∈ F (d - 1))
    (hfb : f (n + 1) < b) (hzero : L b (f (n + 1)) = 0) :
    chainSum c κ L E γ ((Finset.range (n + 2)).image f) b ∈ F (d + n + 1)
      ∧ chainSum c κ L E γ ((Finset.range (n + 2)).image f) b
          - ((γ - c (f (n + 1))) * κ ^ (n + 1)) • L' b (f n) (chainTop L' f t₀ n)
        ∈ F (d + n) := by
  have hT : ∀ x ∈ (∅ : Finset ι), x < f 0 := fun x hx => absurd hx (Finset.notMem_empty x)
  have hfn : f n < f (n + 1) := hf n (n + 1) (Nat.lt_succ_self n) (le_refl _)
  have key := chainSum_top F hF c κ γ L L' E Q ∅ f (n + 1) d t₀ hf hQ hT
    (fun i _ k _ e u hu => hL i (f k) e u hu) (fun k _ e u hu => hL' _ _ e u hu)
    (fun k hk e u hu => hLL' _ _ (hQ (k + 1) (by omega)) (hQ k (by omega))
      (hf k (k + 1) (Nat.lt_succ_self k) (by omega)) e u hu)
    (fun i hi => by
      rw [chainSum_empty]
      exact h0 i hi)
    ht₀
    (by
      rw [chainSum_empty]
      exact h1)
    (n + 1) (le_refl _)
  have st := chainSum_top_start F hF c κ γ L L' E Q ∅ f (n + 1) d t₀ hf hQ hT
    (fun i _ k _ e u hu => hL i (f k) e u hu) (fun k _ e u hu => hL' _ _ e u hu)
    (fun k hk e u hu => hLL' _ _ (hQ (k + 1) (by omega)) (hQ k (by omega))
      (hf k (k + 1) (Nat.lt_succ_self k) (by omega)) e u hu)
    (fun i hi => by
      rw [chainSum_empty]
      exact h0 i hi)
    ht₀
    (by
      rw [chainSum_empty]
      exact h1)
    (Nat.lt_succ_self n) hb (hLL' b (f n) hb (hQ n (by omega)) (hfn.trans hfb))
  have hrec : chainSum c κ L E γ (∅ ∪ (Finset.range (n + 2)).image f) b
      = (γ - c (f (n + 1))) • chainSum c κ L E γ (∅ ∪ (Finset.range (n + 1)).image f) b
        + κ • L b (f (n + 1))
            (chainSum c κ L E γ (∅ ∪ (Finset.range (n + 1)).image f) (f (n + 1))) :=
    chainSum_union_image_range_succ c κ γ L E hf hT (le_refl (n + 1)) b
  rw [hzero, LinearMap.zero_apply, smul_zero, add_zero, Finset.empty_union,
    Finset.empty_union] at hrec
  rw [Finset.empty_union] at st
  have h2 := key.1 b hb
  have e : d + ((n + 1 : ℕ) : ℤ) = d + n + 1 := by
    push_cast
    ring
  rw [Finset.empty_union, e] at h2
  rw [hrec]
  refine ⟨(F _).smul_mem _ h2, ?_⟩
  rw [mul_smul, ← smul_sub]
  exact (F _).smul_mem _ st

/-- **The top term of a chain sum through a fork.** The elements `f 0 < ⋯ < f (n+1) < b` are
followed by `g 0 < ⋯ < g n₂`; `L b (f (n+1)) = 0`, and the two paths of top operators from `f n`
to `g 0`, through `b` and through `f (n+1)`, agree. Then the chain sum that starts at `g n₂` is
`κ ^ n₂` times the top vector along `g`, which starts from the top vector along `f` multiplied by
`(γ - c b) + (γ - c (f (n+1)))`. -/
theorem chainSum_fork {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*} [LinearOrder ι]
    (F : ℤ → Submodule K V) (hF : Monotone F)
    (c : ι → K) (κ γ : K) (L L' : ι → ι → Module.End K V) (E : ι → V)
    (Q : ι → Prop) (f : ℕ → ι) (n : ℕ) (d : ℤ) (t₀ : V) (b : ι) (g : ℕ → ι) (n₂ : ℕ)
    (hf : ∀ j k, j < k → k ≤ n + 1 → f j < f k)
    (hQ : ∀ k, k ≤ n + 1 → Q (f k)) (hb : Q b)
    (hL : ∀ i x (e : ℤ) (u : V), u ∈ F e → L i x u ∈ F (e + 1))
    (hL' : ∀ i x (e : ℤ) (u : V), u ∈ F e → L' i x u ∈ F (e + 1))
    (hLL' : ∀ i x, Q i → Q x → x < i → ∀ (e : ℤ) (u : V), u ∈ F e → L i x u - L' i x u ∈ F e)
    (h0 : ∀ i, Q i → E i ∈ F d) (ht₀ : t₀ ∈ F d) (h1 : E (f 0) - t₀ ∈ F (d - 1))
    (hfb : f (n + 1) < b) (hzero : L b (f (n + 1)) = 0)
    (hg : ∀ j k, j < k → k ≤ n₂ → g j < g k) (hQg : ∀ k, k ≤ n₂ → Q (g k)) (hbg : b < g 0)
    (hfork : ∀ u : V,
      L' (g 0) b (L' b (f n) u) = L' (g 0) (f (n + 1)) (L' (f (n + 1)) (f n) u)) :
    chainSum c κ L E γ
        (insert b ((Finset.range (n + 2)).image f) ∪ (Finset.range n₂).image g) (g n₂)
      - κ ^ n₂ • chainTop L' g
          (((γ - c b + (γ - c (f (n + 1)))) * κ ^ (n + 2))
            • L' (g 0) (f (n + 1)) (chainTop L' f t₀ (n + 1))) n₂
      ∈ F (d + n + 2 + n₂ - 1) := by
  have hT : ∀ x ∈ (∅ : Finset ι), x < f 0 := fun x hx => absurd hx (Finset.notMem_empty x)
  have hg0 : Q (g 0) := hQg 0 (Nat.zero_le _)
  have hfg : f (n + 1) < g 0 := hfb.trans hbg
  -- stage 1
  have key := chainSum_top F hF c κ γ L L' E Q ∅ f (n + 1) d t₀ hf hQ hT
    (fun i _ k _ e u hu => hL i (f k) e u hu) (fun k _ e u hu => hL' _ _ e u hu)
    (fun k hk e u hu => hLL' _ _ (hQ (k + 1) (by omega)) (hQ k (by omega))
      (hf k (k + 1) (Nat.lt_succ_self k) (by omega)) e u hu)
    (fun i hi => by
      rw [chainSum_empty]
      exact h0 i hi)
    ht₀
    (by
      rw [chainSum_empty]
      exact h1)
  obtain ⟨-, kn2, -⟩ := key n (Nat.le_succ n)
  obtain ⟨a1, b1, c1⟩ := key (n + 1) (le_refl _)
  have e1 : d + ((n + 1 : ℕ) : ℤ) = d + n + 1 := by
    push_cast
    ring
  rw [Finset.empty_union, e1] at a1 c1
  rw [e1] at b1
  have hrec : ∀ i, chainSum c κ L E γ ((Finset.range (n + 2)).image f) i
      = (γ - c (f (n + 1))) • chainSum c κ L E γ ((Finset.range (n + 1)).image f) i
        + κ • L i (f (n + 1))
            (chainSum c κ L E γ ((Finset.range (n + 1)).image f) (f (n + 1))) := by
    intro i
    have h := chainSum_union_image_range_succ c κ γ L E hf hT (le_refl (n + 1)) i
    rwa [Finset.empty_union, Finset.empty_union] at h
  have e2 : d + (n : ℤ) + 1 + 1 = d + n + 2 := by ring
  have e3 : d + (n : ℤ) + 2 - 1 = d + n + 1 := by ring
  have e4 : d + (n : ℤ) + 1 - 1 = d + n := by ring
  -- the chain sums over `f 0, …, f (n+1)`
  have a2 : ∀ i, Q i → chainSum c κ L E γ ((Finset.range (n + 2)).image f) i ∈ F (d + n + 2) := by
    intro i hi
    rw [hrec i, ← e2]
    exact (F _).add_mem ((F _).smul_mem _ (hF (lt_add_one _).le (a1 i hi)))
      ((F _).smul_mem _ (hL i _ _ _ (a1 _ (hQ (n + 1) (le_refl _)))))
  have c2 : chainSum c κ L E γ ((Finset.range (n + 2)).image f) (g 0)
      - (κ * κ ^ (n + 1)) • L' (g 0) (f (n + 1)) (chainTop L' f t₀ (n + 1)) ∈ F (d + n + 1) := by
    rw [hrec (g 0)]
    exact sub_smul_mem_of_filtered F (hL (g 0) (f (n + 1)))
      (hLL' (g 0) (f (n + 1)) hg0 (hQ (n + 1) (le_refl _)) hfg) (a1 (g 0) hg0) b1 c1
  obtain ⟨b2, d2⟩ := chainSum_fork_start F hF c κ γ L L' E Q f n d t₀ b hf hQ hb hL hL' hLL' h0
    ht₀ h1 hfb hzero
  -- the element `b` is added
  have hV : ∀ x ∈ (Finset.range (n + 2)).image f, x < b := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hj' := Finset.mem_range.mp hj
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact (hf j (n + 1) h (le_refl _)).trans hfb
    · have e : j = n + 1 := by omega
      rw [e]
      exact hfb
  have hins := chainSum_insert c κ L E γ hV
  have a3 : ∀ i, Q i →
      chainSum c κ L E γ (insert b ((Finset.range (n + 2)).image f)) i ∈ F (d + n + 2) := by
    intro i hi
    rw [hins i, ← e2]
    refine (F _).add_mem ((F _).smul_mem _ ?_) ((F _).smul_mem _ (hL i b _ _ b2))
    rw [e2]
    exact a2 i hi
  have ht : L' b (f n) (chainTop L' f t₀ n) ∈ F (d + n + 1) := hL' b (f n) _ _ kn2
  have hW : L' (g 0) (f (n + 1)) (chainTop L' f t₀ (n + 1)) ∈ F (d + n + 2) := by
    rw [← e2]
    exact hL' _ _ _ _ b1
  have d3 : (0 : K) • (0 : V)
      + κ • L (g 0) b (chainSum c κ L E γ ((Finset.range (n + 2)).image f) b)
      - (κ * ((γ - c (f (n + 1))) * κ ^ (n + 1)))
        • L' (g 0) (f (n + 1)) (chainTop L' f t₀ (n + 1)) ∈ F (d + n + 1) := by
    rw [chainTop_succ, ← hfork]
    refine sub_smul_mem_of_filtered F (hL (g 0) b) (hLL' (g 0) b hg0 hb hbg)
      (Submodule.zero_mem _) ht ?_
    rw [e4]
    exact d2
  have c3 : chainSum c κ L E γ (insert b ((Finset.range (n + 2)).image f)) (g 0)
      - ((γ - c b + (γ - c (f (n + 1)))) * κ ^ (n + 2))
        • L' (g 0) (f (n + 1)) (chainTop L' f t₀ (n + 1)) ∈ F (d + n + 2 - 1) := by
    have e : chainSum c κ L E γ (insert b ((Finset.range (n + 2)).image f)) (g 0)
        - ((γ - c b + (γ - c (f (n + 1)))) * κ ^ (n + 2))
          • L' (g 0) (f (n + 1)) (chainTop L' f t₀ (n + 1))
        = (γ - c b) • (chainSum c κ L E γ ((Finset.range (n + 2)).image f) (g 0)
            - (κ * κ ^ (n + 1)) • L' (g 0) (f (n + 1)) (chainTop L' f t₀ (n + 1)))
          + ((0 : K) • (0 : V)
            + κ • L (g 0) b (chainSum c κ L E γ ((Finset.range (n + 2)).image f) b)
            - (κ * ((γ - c (f (n + 1))) * κ ^ (n + 1)))
              • L' (g 0) (f (n + 1)) (chainTop L' f t₀ (n + 1))) := by
      rw [hins (g 0), pow_succ' κ (n + 1)]
      module
    rw [e, e3]
    exact (F _).add_mem ((F _).smul_mem _ c2) d3
  -- stage 2
  have hV0 : ∀ x ∈ insert b ((Finset.range (n + 2)).image f), x < g 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hbg
    · exact (hV x hx).trans hbg
  exact (chainSum_top F hF c κ γ L L' E Q (insert b ((Finset.range (n + 2)).image f)) g n₂
    (d + n + 2) _ hg hQg hV0
    (fun i _ k _ e u hu => hL i (g k) e u hu) (fun k _ e u hu => hL' _ _ e u hu)
    (fun k hk e u hu => hLL' _ _ (hQg (k + 1) (by omega)) (hQg k (by omega))
      (hg k (k + 1) (Nat.lt_succ_self k) (by omega)) e u hu)
    a3 ((F _).smul_mem _ hW) c3 n₂ (le_refl _)).2.2

/-! ### The fork of the block of the `ε`'s -/

/-- The positions of the block of the `ε`'s of `osp(2M|2N)`. -/
theorem mem_SeN_false {k : ℕ} (h1 : N ≤ k) (h2 : k ≤ 2 * (N + M) - N) (h3 : k ≠ N + M) :
    k ∈ SeN false N M :=
  mem_SeN_iff.mpr ⟨h1, h2, fun h => absurd h h3⟩

/-- The vector at the opposite position. -/
theorem atO_opp {odd : Bool} {a a' : ℕ} (ha : a ∈ SeN odd N M) (h : a + a' = 2 * (N + M)) :
    (atO a' : IdxO N M) = barO (atO a) := by
  have h1 := atO_posO (barO (atO a : IdxO N M))
  have e : a' = 2 * (N + M) - a := by omega
  rwa [posO_barO, posO_atO ha, ← e] at h1

/-- The root vector between two opposite vectors of the block of the `ε`'s is zero. -/
theorem ThF_bar_eq_zero {odd : Bool} (lam : Idx N M → K) {x : IdxO N M} (hx : x ∈ Se odd) :
    ThF lam x (barO x) = 0 := by
  unfold ThF
  rw [FM_single, barO_barO, thO_Se hx (barO_mem_Se hx), neg_smul, one_smul, add_neg_cancel,
    map_zero]

/-- The same in terms of positions. -/
theorem ThF_so_opp_eq_zero {odd : Bool} (lam : Idx N M → K) {a a' : ℕ} (ha : a ∈ SeN odd N M)
    (h : a + a' = 2 * (N + M)) : ThF lam (atO a' : IdxO N M) (atO a) = 0 := by
  have h1 := ThF_bar_eq_zero lam (barO_mem_Se (atO_mem_Se ha))
  rwa [barO_barO, ← atO_opp ha h] at h1

/-- The letter between the opposite positions is the opposite of the letter. -/
theorem FM_so_opp {odd : Bool} {a b a' b' : ℕ} (ha : a ∈ SeN odd N M) (hb : b ∈ SeN odd N M)
    (haa' : a + a' = 2 * (N + M)) (hbb' : b + b' = 2 * (N + M)) :
    FM K (Matrix.single (atO b' : IdxO N M) (atO a') 1)
      = -FM K (Matrix.single (atO a) (atO b) 1) := by
  rw [atO_opp ha haa', atO_opp hb hbb', FM_single_barbar,
    thO_Se (atO_mem_Se ha) (atO_mem_Se hb), neg_smul, one_smul]

/-- The creation part of the opposite matrix. -/
theorem ellM_neg (X : Matrix (IdxO N M) (IdxO N M) K) : ellM (-X) = -ellM X := by
  unfold ellM
  simp only [Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]

/-- **The two paths of the fork agree.** For opposite positions `a`, `a'` and `b`, `b'`, the top
operators from `b` to `b'` through `a'` and through `a` are equal. -/
theorem ellM_so_fork {odd : Bool} {a b a' b' : ℕ} (ha : a ∈ SeN odd N M) (hb : b ∈ SeN odd N M)
    (hb' : b' ∈ SeN odd N M) (haa' : a + a' = 2 * (N + M)) (hbb' : b + b' = 2 * (N + M))
    (u : Fock K (DV N M) 0) :
    ellM (FM K (Matrix.single (atO b' : IdxO N M) (atO a') 1))
        (ellM (FM K (Matrix.single (atO a' : IdxO N M) (atO b) 1)) u)
      = ellM (FM K (Matrix.single (atO b' : IdxO N M) (atO a) 1))
          (ellM (FM K (Matrix.single (atO a : IdxO N M) (atO b) 1)) u) := by
  rw [FM_so_opp ha hb haa' hbb', FM_so_opp hb' ha (by omega : b' + b = 2 * (N + M)) haa',
    ellM_neg, ellM_neg, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg,
    ellM_comm_even_apply (even_so ha hb)]

/-- A top operator of an even letter applied to a top vector. -/
theorem ellM_smul_ellM_ftm {X : Matrix (IdxO N M) (IdxO N M) K}
    (hX : ∀ i j, X i j ≠ 0 → pvV i j = false) (Y : Matrix (IdxO N M) (IdxO N M) K) (c : K)
    (P : MvPolynomial (BVar (DV N M) 0) K) :
    ellM X (c • ellM Y (ftm P 1)) = c • ellM Y (ftm (lpolM X * P) 1) := by
  rw [map_smul, ellM_comm_even_apply hX, ellM_ftm hX]

/-! ### The scalars at the fork -/

/-- The scalar `ℓ` changes sign at the opposite vector. -/
theorem ellO_barO (lam : Idx N M → K) {x : IdxO N M} (hx : x ≠ none) :
    ellO false lam (barO x) = -ellO false lam x := by
  rcases x with _ | ⟨_ | _, a⟩
  · exact absurd rfl hx
  · rfl
  · exact (neg_neg _).symm

/-- The difference of the scalars of `Cas Se` at a vector and at its opposite. -/
theorem cso_sub_bar [CharZero K] (lam : Idx N M → K) {i : IdxO N M} (hi : i ∈ Se false) :
    cso false lam i - cso false lam (barO i) = 8 * ellO false lam i := by
  rw [cso_sub false lam hi (barO_mem_Se hi), ellO_barO lam (Se_ne_none hi rfl)]
  ring

/-- The sum of the two differences of the scalars of `Cas Se` at the fork. -/
theorem cso_sub_fork [CharZero K] (lam : Idx N M → K) {i x : IdxO N M} (hi : i ∈ Se false)
    (hx : x ∈ Se false) :
    cso false lam i - cso false lam (barO x) + (cso false lam i - cso false lam x)
      = 8 * ellO false lam i := by
  rw [cso_sub false lam hi (barO_mem_Se hx), cso_sub false lam hi hx,
    ellO_barO lam (Se_ne_none hx rfl)]
  ring

/-! ### The positions before the starting vector -/

/-- The positions before the upper element `r + 1` of the fork. -/
theorem rowsO_fork_start :
    rowsO false N M (N + M + 1) = (Finset.range M).image (fun k => N + k) := by
  ext k
  unfold rowsO
  rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : k ≠ N + M := fun h => Bool.false_ne_true (h3 h)
    exact ⟨k - N, Finset.mem_range.mpr (by omega), by omega⟩
  · rintro ⟨j, hj, rfl⟩
    have hj' := Finset.mem_range.mp hj
    exact ⟨⟨by omega, by omega⟩, fun h => absurd h (by omega)⟩

/-- The positions before a position after the fork: the positions `N, …, r - 1`, the upper
element `r + 1` of the fork, and the positions from `r + 2`. -/
theorem rowsO_fork (n₂ : ℕ) :
    rowsO false N M (N + M + 2 + n₂)
      = insert (N + M + 1) ((Finset.range M).image (fun k => N + k))
        ∪ (Finset.range n₂).image (fun k => N + M + 2 + k) := by
  ext k
  unfold rowsO
  rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : k ≠ N + M := fun h => Bool.false_ne_true (h3 h)
    rcases Nat.lt_or_ge k (N + M) with h | h
    · exact Or.inl (Or.inr ⟨k - N, Finset.mem_range.mpr (by omega), by omega⟩)
    · rcases Nat.lt_or_ge k (N + M + 2) with h' | h'
      · exact Or.inl (Or.inl (by omega))
      · exact Or.inr ⟨k - (N + M + 2), Finset.mem_range.mpr (by omega), by omega⟩
  · rintro ((rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact ⟨⟨by omega, by omega⟩, fun h => absurd h (by omega)⟩
    · have hj' := Finset.mem_range.mp hj
      exact ⟨⟨by omega, by omega⟩, fun h => absurd h (by omega)⟩
    · have hj' := Finset.mem_range.mp hj
      exact ⟨⟨by omega, by omega⟩, fun h => absurd h (by omega)⟩

/-- The letters of the top chain of the block of the `ε`'s after the fork, along consecutive
positions from `N + M + 2`. -/
noncomputable def soXD (k : ℕ) : Matrix (IdxO N M) (IdxO N M) K :=
  FM K (Matrix.single (atO (N + M + 2 + (k + 1))) (atO (N + M + 2 + k)) 1)

/-! ### The three cases -/

/-- **The top term of the candidate, case `M = 1`**: the starting vector is at the position
`N + 2`, and the only position before it is `N`, opposite to it. -/
theorem wCas_top_D1 [CharZero K] (lam : Idx N M → K) (hN : 0 < N) {m₀ : ℕ} (hm : m₀ < N)
    {q : Idx N M} (hq : N ≤ (q : ℕ)) (hM : M = 1) :
    wCas false lam (some (true, q)) (some (false, glE hN m₀))
        - ((8 * (2 : K) ^ m₀) * ellO false lam (some (true, q)))
          • ellM (FM K (Matrix.single (some (true, q)) (some (false, glE hN 0)) 1))
              (ftm (polyTop (glX hN) 1 m₀) 1)
      ∈ Fle K (DV N M) 0 ((m₀ : ℕ) : ℤ) := by
  classical
  subst hM
  have hqlt := q.isLt
  have hi : (some (true, q) : IdxO N 1) ∈ Se false := q_mem_Se false true hq
  have hpos : posO (some (true, q) : IdxO N 1) = N + 1 + 1 := by
    show 2 * (N + 1) - (q : ℕ) = N + 1 + 1
    omega
  have hNmem : N ∈ SeN false N 1 := mem_SeN_false (le_refl _) (by omega) (by omega)
  have hrows : rowsO false N 1 (N + 1 + 1) = insert N ∅ := by
    rw [rowsO_fork_start, Finset.range_one, Finset.image_singleton]
    rfl
  have hzero : ThF lam (atO (N + 1 + 1) : IdxO N 1) (atO N) = 0 :=
    ThF_so_opp_eq_zero lam hNmem (by omega)
  have hbar : (atO N : IdxO N 1) = barO (some (true, q)) := by
    have h := atO_posO (some (false, q) : IdxO N 1)
    have e : posO (some (false, q) : IdxO N 1) = N := by
      show (q : ℕ) = N
      omega
    rwa [e] at h
  have g := (gl_top false lam hi hN hm).2
  have e : (1 : ℤ) + (m₀ : ℤ) - 1 = ((m₀ : ℕ) : ℤ) := by ring
  rw [e] at g
  have h := Submodule.smul_mem _ (8 * ellO false lam (some (true, q))) g
  rw [wCas_eq_chainSum false lam hi (glE_lt_N hN m₀), hpos, hrows,
    chainSum_singleton_of_zero (fun x => cso false lam (atO x)) 4 (cso false lam (some (true, q)))
      (fun x l => ThF lam (atO x) (atO l))
      (fun x => Polynomial.aeval (Cas lam Sd)
        (Pgl lam ((posV (some (false, glE hN m₀) : IdxO N 1) : Idx (DV N 1) 0) : ℕ))
        (ThF lam (atO x) (some (false, glE hN m₀)) vac)) (a := N) (b := N + 1 + 1) hzero,
    hbar, cso_sub_bar lam hi, ← hpos, atO_posO]
  rw [smul_sub, smul_smul] at h
  have es : 8 * ellO false lam (some (true, q) : IdxO N 1) * (2 : K) ^ m₀
      = 8 * (2 : K) ^ m₀ * ellO false lam (some (true, q)) := by ring
  rw [es] at h
  exact h

/-- **The top term of the candidate, case `M ≥ 2` and `t = M`**: the starting vector is at the
position `r + 1`, the upper element of the fork (`M = n + 2`). -/
theorem wCas_top_D2 [CharZero K] (lam : Idx N M → K) (hN : 0 < N) {m₀ : ℕ} (hm : m₀ < N)
    {q : Idx N M} {n : ℕ} (hM : M = n + 2) (hq : (q : ℕ) = N + (n + 1)) :
    wCas false lam (some (true, q)) (some (false, glE hN m₀))
        - ((8 * (4 : K) ^ (n + 1) * (2 : K) ^ m₀) * ellO false lam (some (true, q)))
          • ellM (FM K (Matrix.single (atO N) (some (false, glE hN 0)) 1))
              (ftm (lpolM (FM K (Matrix.single (atO (N + M + 1)) (atO (N + n)) 1))
                * polyTop soX (polyTop (glX hN) 1 m₀) n) 1)
      ∈ Fle K (DV N M) 0 ((m₀ + (n + 1) : ℕ) : ℤ) := by
  classical
  subst hM
  have hi : (some (true, q) : IdxO N (n + 2)) ∈ Se false := q_mem_Se false true (by omega)
  have hpos : posO (some (true, q) : IdxO N (n + 2)) = N + (n + 2) + 1 := by
    show 2 * (N + (n + 2)) - (q : ℕ) = N + (n + 2) + 1
    omega
  have hQf : ∀ k, k ≤ n + 1 → N + k ∈ SeN false N (n + 2) :=
    fun k hk => mem_SeN_false (by omega) (by omega) (by omega)
  have hQb : N + (n + 2) + 1 ∈ SeN false N (n + 2) :=
    mem_SeN_false (by omega) (by omega) (by omega)
  have hNmem : N ∈ SeN false N (n + 2) := hQf 0 (Nat.zero_le _)
  have hfb : N + (n + 1) < N + (n + 2) + 1 := by omega
  have g := gl_top false lam (atO_mem_Se hNmem) hN hm
  have key := (chainSum_fork_start (Fle K (DV N (n + 2)) 0) (fun a b h => Fle_mono h)
    (fun x => cso false lam (atO x)) 4 (cso false lam (some (true, q)))
    (fun x l => ThF lam (atO x) (atO l))
    (fun x l => ellM (FM K (Matrix.single (atO x : IdxO N (n + 2)) (atO l) 1)))
    (fun x => Polynomial.aeval (Cas lam Sd)
      (Pgl lam ((posV (some (false, glE hN m₀) : IdxO N (n + 2)) : Idx (DV N (n + 2)) 0) : ℕ))
      (ThF lam (atO x) (some (false, glE hN m₀)) vac))
    (fun i => i ∈ SeN false N (n + 2)) (fun k => N + k) n (1 + (m₀ : ℤ))
    ((2 : K) ^ m₀ • ellM (FM K (Matrix.single (atO N) (some (false, glE hN 0)) 1))
      (ftm (polyTop (glX hN) 1 m₀) 1))
    (N + (n + 2) + 1)
    (fun j k hjk _ => Nat.add_lt_add_left hjk N) hQf hQb
    (fun i x e u hu => opLe_Theta lam _ e u hu)
    (fun i x e u hu => opLe_ellM _ e u hu)
    (fun i x hi' hx hlt e u hu => by
      have h := opLe_Theta_sub_ellM lam (lowM_so hi' hx hlt) e u hu
      rwa [LinearMap.sub_apply, add_zero] at h)
    (fun i hi' => (gl_top false lam (atO_mem_Se hi') hN hm).1)
    (by
      have h := Submodule.sub_mem _ g.1 (Fle_mono (by omega) g.2)
      rwa [sub_sub_cancel] at h)
    g.2 hfb (ThF_so_opp_eq_zero lam (hQf (n + 1) (le_refl _)) (by omega))).2
  have htop := chainTop_ellM
    (fun x l => ellM (FM K (Matrix.single (atO x : IdxO N (n + 2)) (atO l) 1)))
    (fun k => N + k) soX n
    (fun k hk => even_so (hQf (k + 1) (by omega)) (hQf k (by omega))) (fun k _ => rfl)
    (FM K (Matrix.single (atO N) (some (false, glE hN 0)) 1)) ((2 : K) ^ m₀)
    (polyTop (glX hN) 1 m₀) n (le_refl _)
  have hbar : (atO (N + (n + 1)) : IdxO N (n + 2)) = barO (some (true, q)) := by
    rw [← hq]
    exact atO_posO (some (false, q))
  have e : (1 : ℤ) + (m₀ : ℤ) + (n : ℤ) = ((m₀ + (n + 1) : ℕ) : ℤ) := by
    push_cast
    ring
  have es : 8 * ellO false lam (some (true, q) : IdxO N (n + 2)) * (4 : K) ^ (n + 1)
        * (2 : K) ^ m₀
      = 8 * (4 : K) ^ (n + 1) * (2 : K) ^ m₀ * ellO false lam (some (true, q)) := by ring
  rw [htop, hbar, cso_sub_bar lam hi, ellM_smul_ellM_ftm (even_so hQb (hQf n (by omega))),
    smul_smul, e, es] at key
  rw [wCas_eq_chainSum false lam hi (glE_lt_N hN m₀), hpos, rowsO_fork_start]
  exact key

/-- **The top term of the candidate, case `M ≥ 2` and `t < M`**: the starting vector is at the
position `r + 2 + n₂`, after the fork (`M = n + 2`). -/
theorem wCas_top_D3 [CharZero K] (lam : Idx N M → K) (hN : 0 < N) {m₀ : ℕ} (hm : m₀ < N)
    {q : Idx N M} (hq : N ≤ (q : ℕ)) {n n₂ : ℕ} (hM : M = n + 2)
    (hn₂ : (q : ℕ) + 2 + n₂ = N + M) :
    wCas false lam (some (true, q)) (some (false, glE hN m₀))
        - (((4 : K) ^ n₂ * (4 : K) ^ (n + 2) * 8 * (2 : K) ^ m₀)
            * ellO false lam (some (true, q)))
          • ellM (FM K (Matrix.single (atO N) (some (false, glE hN 0)) 1))
              (ftm (polyTop soXD
                (lpolM (FM K (Matrix.single (atO (N + M + 2)) (atO (N + (n + 1))) 1))
                  * polyTop soX (polyTop (glX hN) 1 m₀) (n + 1)) n₂) 1)
      ∈ Fle K (DV N M) 0 ((m₀ + (n + 2) + n₂ : ℕ) : ℤ) := by
  classical
  subst hM
  have hi : (some (true, q) : IdxO N (n + 2)) ∈ Se false := q_mem_Se false true hq
  have hpos : posO (some (true, q) : IdxO N (n + 2)) = N + (n + 2) + 2 + n₂ := by
    show 2 * (N + (n + 2)) - (q : ℕ) = N + (n + 2) + 2 + n₂
    omega
  have hQf : ∀ k, k ≤ n + 1 → N + k ∈ SeN false N (n + 2) :=
    fun k hk => mem_SeN_false (by omega) (by omega) (by omega)
  have hQb : N + (n + 2) + 1 ∈ SeN false N (n + 2) :=
    mem_SeN_false (by omega) (by omega) (by omega)
  have hQg : ∀ k, k ≤ n₂ → N + (n + 2) + 2 + k ∈ SeN false N (n + 2) :=
    fun k hk => mem_SeN_false (by omega) (by omega) (by omega)
  have hQg0 : N + (n + 2) + 2 ∈ SeN false N (n + 2) := hQg 0 (Nat.zero_le _)
  have hNmem : N ∈ SeN false N (n + 2) := hQf 0 (Nat.zero_le _)
  have hfb : N + (n + 1) < N + (n + 2) + 1 := by omega
  have hbg : N + (n + 2) + 1 < N + (n + 2) + 2 + 0 := by omega
  have g := gl_top false lam (atO_mem_Se hNmem) hN hm
  have key := chainSum_fork (Fle K (DV N (n + 2)) 0) (fun a b h => Fle_mono h)
    (fun x => cso false lam (atO x)) 4 (cso false lam (some (true, q)))
    (fun x l => ThF lam (atO x) (atO l))
    (fun x l => ellM (FM K (Matrix.single (atO x : IdxO N (n + 2)) (atO l) 1)))
    (fun x => Polynomial.aeval (Cas lam Sd)
      (Pgl lam ((posV (some (false, glE hN m₀) : IdxO N (n + 2)) : Idx (DV N (n + 2)) 0) : ℕ))
      (ThF lam (atO x) (some (false, glE hN m₀)) vac))
    (fun i => i ∈ SeN false N (n + 2)) (fun k => N + k) n (1 + (m₀ : ℤ))
    ((2 : K) ^ m₀ • ellM (FM K (Matrix.single (atO N) (some (false, glE hN 0)) 1))
      (ftm (polyTop (glX hN) 1 m₀) 1))
    (N + (n + 2) + 1) (fun k => N + (n + 2) + 2 + k) n₂
    (fun j k hjk _ => Nat.add_lt_add_left hjk N) hQf hQb
    (fun i x e u hu => opLe_Theta lam _ e u hu)
    (fun i x e u hu => opLe_ellM _ e u hu)
    (fun i x hi' hx hlt e u hu => by
      have h := opLe_Theta_sub_ellM lam (lowM_so hi' hx hlt) e u hu
      rwa [LinearMap.sub_apply, add_zero] at h)
    (fun i hi' => (gl_top false lam (atO_mem_Se hi') hN hm).1)
    (by
      have h := Submodule.sub_mem _ g.1 (Fle_mono (by omega) g.2)
      rwa [sub_sub_cancel] at h)
    g.2 hfb (ThF_so_opp_eq_zero lam (hQf (n + 1) (le_refl _)) (by omega))
    (fun j k hjk _ => Nat.add_lt_add_left hjk _) hQg hbg
    (fun u => ellM_so_fork (hQf (n + 1) (le_refl _)) (hQf n (by omega)) (hQg 0 (Nat.zero_le _))
      (by omega) (by omega) u)
  have htop := chainTop_ellM
    (fun x l => ellM (FM K (Matrix.single (atO x : IdxO N (n + 2)) (atO l) 1)))
    (fun k => N + k) soX (n + 1)
    (fun k hk => even_so (hQf (k + 1) (by omega)) (hQf k (by omega))) (fun k _ => rfl)
    (FM K (Matrix.single (atO N) (some (false, glE hN 0)) 1)) ((2 : K) ^ m₀)
    (polyTop (glX hN) 1 m₀) (n + 1) (le_refl _)
  have e : (1 : ℤ) + (m₀ : ℤ) + (n : ℤ) + 2 + (n₂ : ℤ) - 1 = ((m₀ + (n + 2) + n₂ : ℕ) : ℤ) := by
    push_cast
    ring
  have es : (4 : K) ^ n₂ * (8 * ellO false lam (some (true, q) : IdxO N (n + 2))
        * (4 : K) ^ (n + 2) * (2 : K) ^ m₀)
      = (4 : K) ^ n₂ * (4 : K) ^ (n + 2) * 8 * (2 : K) ^ m₀
        * ellO false lam (some (true, q)) := by ring
  rw [htop, Nat.add_zero (N + (n + 2) + 2), atO_opp (hQf (n + 1) (le_refl _)) (by omega :
      N + (n + 1) + (N + (n + 2) + 1) = 2 * (N + (n + 2))),
    cso_sub_fork lam hi (atO_mem_Se (hQf (n + 1) (le_refl _))),
    ellM_smul_ellM_ftm (even_so hQg0 (hQf (n + 1) (le_refl _))), smul_smul,
    chainTop_ellM
      (fun x l => ellM (FM K (Matrix.single (atO x : IdxO N (n + 2)) (atO l) 1)))
      (fun k => N + (n + 2) + 2 + k) soXD n₂
      (fun k hk => even_so (hQg (k + 1) (by omega)) (hQg k (by omega))) (fun k _ => rfl)
      _ _ _ n₂ (le_refl _),
    smul_smul, e, es] at key
  rw [wCas_eq_chainSum false lam hi (glE_lt_N hN m₀), hpos, rowsO_fork]
  exact key

/-! ### The top term in all cases -/

/-- **The top term of the candidate for `osp(2M|2N)` and `β = δ_s + ε_t`**: a non-zero constant
times `ellO false lam i₀` times a fixed vector of degree `k + 1`, modulo degree `k`. -/
theorem wCas_top_D [CharZero K] (hN : 0 < N) {m₀ : ℕ} (hm : m₀ < N) {q : Idx N M}
    (hq : N ≤ (q : ℕ)) :
    ∃ (c : K) (Y : Matrix (IdxO N M) (IdxO N M) K) (x₀ y₀ : IdxO N M)
      (Pt : MvPolynomial (BVar (DV N M) 0) K) (k : ℕ),
      c ≠ 0 ∧ pv ((posV x₀, posV y₀) : Var (DV N M) 0) = true ∧ Y x₀ y₀ = 1 ∧
      Pt.IsHomogeneous k ∧ Pt ≠ 0 ∧
      ∀ lam : Idx N M → K,
        wCas false lam (some (true, q)) (some (false, glE hN m₀))
          - (c * ellO false lam (some (true, q))) • ellM Y (ftm Pt 1)
            ∈ Fle K (DV N M) 0 (k : ℤ) := by
  have hqlt := q.isLt
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h4 : (4 : K) ≠ 0 := by norm_num
  have h8 : (8 : K) ≠ 0 := by norm_num
  have hP : (polyTop (glX (K := K) (M := M) hN) 1 m₀).IsHomogeneous m₀ := by
    have h1 := polyTop_isHomogeneous (glX (K := K) (M := M) hN)
      (MvPolynomial.isHomogeneous_one _ _) m₀
    rwa [Nat.zero_add] at h1
  have hP0 : polyTop (glX (K := K) (M := M) hN) 1 m₀ ≠ 0 :=
    polyTop_ne_zero (glX hN) one_ne_zero m₀ (fun k _ => lpolM_glX_ne_zero hN k) m₀ (le_refl _)
  rcases Nat.lt_or_ge M 2 with hM | hM
  · have hi : (some (true, q) : IdxO N M) ∈ Se false := q_mem_Se false true hq
    have hol := odd_letter (K := K) hi (glE_lt_N (M := M) hN 0)
    exact ⟨8 * 2 ^ m₀, _, _, _, _, m₀, mul_ne_zero h8 (pow_ne_zero _ h2), hol.2, hol.1, hP, hP0,
      fun lam => wCas_top_D1 lam hN hm hq (by omega)⟩
  · obtain ⟨n, hn⟩ : ∃ n, M = n + 2 := ⟨M - 2, by omega⟩
    have hQf : ∀ k, k ≤ n + 1 → N + k ∈ SeN false N M :=
      fun k hk => mem_SeN_false (by omega) (by omega) (by omega)
    have hNmem : N ∈ SeN false N M := hQf 0 (Nat.zero_le _)
    have hol := odd_letter (K := K) (atO_mem_Se hNmem) (glE_lt_N (M := M) hN 0)
    have hS : ∀ j, j ≤ n + 1 →
        (polyTop (K := K) (M := M) soX (polyTop (glX hN) 1 m₀) j).IsHomogeneous (m₀ + j) :=
      fun j _ => polyTop_isHomogeneous soX hP j
    have hS0 : ∀ j, j ≤ n + 1 → polyTop (K := K) (M := M) soX (polyTop (glX hN) 1 m₀) j ≠ 0 :=
      fun j hj => polyTop_ne_zero soX hP0 j
        (fun k hk => lpolM_so_ne_zero (hQf (k + 1) (by omega)) (hQf k (by omega)) (by omega))
        j (le_refl _)
    rcases Nat.lt_or_ge (q : ℕ) (N + (n + 1)) with hq2 | hq2
    · obtain ⟨n₂, hn₂⟩ : ∃ n₂, (q : ℕ) + 2 + n₂ = N + M := ⟨N + M - 2 - q, by omega⟩
      have hQg : ∀ k, k ≤ n₂ → N + M + 2 + k ∈ SeN false N M :=
        fun k hk => mem_SeN_false (by omega) (by omega) (by omega)
      have hl0 : lpolM (FM K (Matrix.single (atO (N + M + 2) : IdxO N M) (atO (N + (n + 1))) 1))
          ≠ 0 :=
        lpolM_so_ne_zero (hQg 0 (Nat.zero_le _)) (hQf (n + 1) (le_refl _)) (by omega)
      refine ⟨4 ^ n₂ * 4 ^ (n + 2) * 8 * 2 ^ m₀, _, _, _, _, m₀ + (n + 2) + n₂,
        mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h4) (pow_ne_zero _ h4)) h8)
          (pow_ne_zero _ h2), hol.2, hol.1, ?_, ?_,
        fun lam => wCas_top_D3 lam hN hm hq hn hn₂⟩
      · have h1 := polyTop_isHomogeneous (K := K) (M := M) soXD
          ((lpolM_isHomogeneous (FM K (Matrix.single (atO (N + M + 2) : IdxO N M)
            (atO (N + (n + 1))) 1))).mul (hS (n + 1) (le_refl _))) n₂
        rwa [show 1 + (m₀ + (n + 1)) + n₂ = m₀ + (n + 2) + n₂ by omega] at h1
      · exact polyTop_ne_zero soXD (mul_ne_zero hl0 (hS0 (n + 1) (le_refl _))) n₂
          (fun k hk => lpolM_so_ne_zero (hQg (k + 1) (by omega)) (hQg k (by omega)) (by omega))
          n₂ (le_refl _)
    · have hq' : (q : ℕ) = N + (n + 1) := by omega
      have hQb : N + M + 1 ∈ SeN false N M := mem_SeN_false (by omega) (by omega) (by omega)
      have hl0 : lpolM (FM K (Matrix.single (atO (N + M + 1) : IdxO N M) (atO (N + n)) 1)) ≠ 0 :=
        lpolM_so_ne_zero hQb (hQf n (by omega)) (by omega)
      refine ⟨8 * 4 ^ (n + 1) * 2 ^ m₀, _, _, _, _, m₀ + (n + 1),
        mul_ne_zero (mul_ne_zero h8 (pow_ne_zero _ h4)) (pow_ne_zero _ h2), hol.2, hol.1, ?_, ?_,
        fun lam => wCas_top_D2 lam hN hm hn hq'⟩
      · have h1 := (lpolM_isHomogeneous (FM K (Matrix.single (atO (N + M + 1) : IdxO N M)
          (atO (N + n)) 1))).mul (hS n (by omega))
        rwa [show 1 + (m₀ + n) = m₀ + (n + 1) by omega] at h1
      · exact mul_ne_zero hl0 (hS0 n (by omega))

end OddSingularVector
