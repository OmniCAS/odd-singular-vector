/-
The top term of a chain sum in a filtered module.

Let `F` be an increasing filtration of `V` by submodules. Suppose that the operators `L i l`
of a chain sum raise the degree by at most one, and that along an enumeration `f 0 < f 1 < ⋯`
they agree with operators `L'` up to operators that do not raise the degree. When the elements
`f 0`, `f 1`, … are added one at a time to a finite set `T₀` below `f 0`, the chain sum that
starts at `f k` is `κ ^ k` times the top vector `L' (f k) (f (k-1)) (⋯ (L' (f 1) (f 0) t₀))`,
modulo one degree less.

* `chainTop`: the top vector along the enumeration `f`.
* `chainSum_union_image_range_succ`: the recursion for the chain sum when `f k` is added.
* `sub_smul_mem_of_filtered`: the step of the computation, in a filtered module.
* `chainSum_top`: the degree bounds and the top term of the chain sum that starts at `f k`.
* `chainSum_top_start`: the top term of the chain sum that starts at a general element.
-/
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Order.Monotone.Basic
import OddSingularVector.OSP.ChainAbs

namespace OddSingularVector

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}

/-! ### The top vector -/

/-- The top vector along an enumeration `f`: `t₀`, then `L' (f 1) (f 0) t₀`, and so on. -/
def chainTop (L' : ι → ι → Module.End K V) (f : ℕ → ι) (t₀ : V) : ℕ → V
  | 0 => t₀
  | k + 1 => L' (f (k + 1)) (f k) (chainTop L' f t₀ k)

/-- The top vector at `0`. -/
theorem chainTop_zero (L' : ι → ι → Module.End K V) (f : ℕ → ι) (t₀ : V) :
    chainTop L' f t₀ 0 = t₀ :=
  rfl

/-- The top vector at `k + 1`. -/
theorem chainTop_succ (L' : ι → ι → Module.End K V) (f : ℕ → ι) (t₀ : V) (k : ℕ) :
    chainTop L' f t₀ (k + 1) = L' (f (k + 1)) (f k) (chainTop L' f t₀ k) :=
  rfl

/-! ### The step in a filtered module -/

/-- **The step of the top-term computation.** `F` is a family of submodules indexed by `ℤ`; the
operator `A` raises the degree by at most one and `A - A'` does not raise it. If `S` and `t`
have degree `e` and `G` is `p • t` modulo degree `e - 1`, then `a • S + κ • A G` is
`(κ * p) • A' t` modulo degree `e`. -/
theorem sub_smul_mem_of_filtered (F : ℤ → Submodule K V) {a κ p : K} {A A' : Module.End K V}
    {S G t : V} {e : ℤ}
    (hA : ∀ (e : ℤ) (u : V), u ∈ F e → A u ∈ F (e + 1))
    (hAA' : ∀ (e : ℤ) (u : V), u ∈ F e → A u - A' u ∈ F e)
    (hS : S ∈ F e) (ht : t ∈ F e) (hG : G - p • t ∈ F (e - 1)) :
    a • S + κ • A G - (κ * p) • A' t ∈ F e := by
  have e1 : a • S + κ • A G - (κ * p) • A' t
      = a • S + κ • (A (G - p • t) + (A (p • t) - A' (p • t))) := by
    rw [map_sub, sub_add_sub_cancel, smul_sub, map_smul A' p t, smul_smul, add_sub_assoc]
  rw [e1]
  refine (F e).add_mem ((F e).smul_mem a hS) ((F e).smul_mem κ ((F e).add_mem ?_ ?_))
  · have h := hA (e - 1) _ hG
    rwa [sub_add_cancel] at h
  · exact hAA' e _ ((F e).smul_mem p ht)

/-! ### Adding the elements of an enumeration one at a time -/

variable [LinearOrder ι]

/-- The set `T₀ ∪ (Finset.range (k + 1)).image f` is `T₀ ∪ (Finset.range k).image f` with the
element `f k` added. -/
theorem union_image_range_succ (T₀ : Finset ι) (f : ℕ → ι) (k : ℕ) :
    T₀ ∪ (Finset.range (k + 1)).image f = insert (f k) (T₀ ∪ (Finset.range k).image f) := by
  rw [Finset.range_add_one, Finset.image_insert, Finset.union_insert]

/-- The elements of `T₀ ∪ (Finset.range k).image f` are below `f k`. -/
theorem lt_of_mem_union_image_range {T₀ : Finset ι} {f : ℕ → ι} {n : ℕ}
    (hf : ∀ j k, j < k → k ≤ n → f j < f k) (hT₀ : ∀ x ∈ T₀, x < f 0) {k : ℕ} (hk : k ≤ n) :
    ∀ x ∈ T₀ ∪ (Finset.range k).image f, x < f k := by
  intro x hx
  rcases Finset.mem_union.1 hx with h | h
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact hT₀ x h
    · exact (hT₀ x h).trans (hf 0 k hk0 hk)
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
    exact hf j k (Finset.mem_range.1 hj) hk

/-- The chain sum when the element `f k` is added to `T₀ ∪ (Finset.range k).image f`. -/
theorem chainSum_union_image_range_succ (c : ι → K) (κ γ : K) (L : ι → ι → Module.End K V)
    (E : ι → V) {T₀ : Finset ι} {f : ℕ → ι} {n : ℕ}
    (hf : ∀ j k, j < k → k ≤ n → f j < f k) (hT₀ : ∀ x ∈ T₀, x < f 0) {k : ℕ} (hk : k ≤ n)
    (i : ι) :
    chainSum c κ L E γ (T₀ ∪ (Finset.range (k + 1)).image f) i
      = (γ - c (f k)) • chainSum c κ L E γ (T₀ ∪ (Finset.range k).image f) i
        + κ • L i (f k) (chainSum c κ L E γ (T₀ ∪ (Finset.range k).image f) (f k)) := by
  rw [union_image_range_succ,
    chainSum_insert c κ L E γ (lt_of_mem_union_image_range hf hT₀ hk) i]

/-! ### The top term -/

/-- **The top term of a chain sum.** `F` is an increasing filtration; the operators `L i (f k)`
raise the degree by at most one and agree with `L'` up to operators that do not raise the degree.
When the elements `f 0 < f 1 < ⋯` are added to `T₀` one at a time, the chain sum that starts at
`f k` is `κ ^ k` times the top vector, modulo one degree less. -/
theorem chainSum_top (F : ℤ → Submodule K V) (hF : Monotone F)
    (c : ι → K) (κ γ : K) (L L' : ι → ι → Module.End K V) (E : ι → V)
    (Q : ι → Prop) (T₀ : Finset ι) (f : ℕ → ι) (n : ℕ) (d : ℤ) (t₀ : V)
    (hf : ∀ j k, j < k → k ≤ n → f j < f k)
    (hQ : ∀ k, k ≤ n → Q (f k))
    (hT₀ : ∀ x ∈ T₀, x < f 0)
    (hL : ∀ i, Q i → ∀ k, k < n → ∀ (e : ℤ) (u : V), u ∈ F e → L i (f k) u ∈ F (e + 1))
    (hL' : ∀ k, k < n → ∀ (e : ℤ) (u : V), u ∈ F e → L' (f (k + 1)) (f k) u ∈ F (e + 1))
    (hLL' : ∀ k, k < n → ∀ (e : ℤ) (u : V), u ∈ F e →
      L (f (k + 1)) (f k) u - L' (f (k + 1)) (f k) u ∈ F e)
    (h0 : ∀ i, Q i → chainSum c κ L E γ T₀ i ∈ F d)
    (ht₀ : t₀ ∈ F d)
    (h1 : chainSum c κ L E γ T₀ (f 0) - t₀ ∈ F (d - 1)) :
    ∀ k, k ≤ n →
      (∀ i, Q i → chainSum c κ L E γ (T₀ ∪ (Finset.range k).image f) i ∈ F (d + k)) ∧
      chainTop L' f t₀ k ∈ F (d + k) ∧
      chainSum c κ L E γ (T₀ ∪ (Finset.range k).image f) (f k) - κ ^ k • chainTop L' f t₀ k
        ∈ F (d + k - 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.range_zero, Finset.image_empty, Finset.union_empty, Nat.cast_zero, add_zero,
      pow_zero, one_smul, chainTop_zero]
    exact ⟨h0, ht₀, h1⟩
  | succ k ih =>
    intro hk
    have hk' : k < n := hk
    obtain ⟨ih1, ih2, ih3⟩ := ih hk'.le
    have hrec := chainSum_union_image_range_succ c κ γ L E hf hT₀ hk'.le
    have hd : d + ((k + 1 : ℕ) : ℤ) = d + k + 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
    rw [hd, add_sub_cancel_right, chainTop_succ]
    refine ⟨fun i hi => ?_, hL' k hk' _ _ ih2, ?_⟩
    · rw [hrec i]
      refine (F _).add_mem ((F _).smul_mem _ (hF (lt_add_one _).le (ih1 i hi)))
        ((F _).smul_mem _ ?_)
      exact hL i hi k hk' _ _ (ih1 (f k) (hQ k hk'.le))
    · rw [hrec (f (k + 1)), pow_succ']
      exact sub_smul_mem_of_filtered F (hL (f (k + 1)) (hQ (k + 1) hk) k hk') (hLL' k hk')
        (ih1 (f (k + 1)) (hQ (k + 1) hk)) ih2 ih3

/-- The same for a chain sum that starts at any `i` compatible with the last element `f k`. -/
theorem chainSum_top_start (F : ℤ → Submodule K V) (hF : Monotone F)
    (c : ι → K) (κ γ : K) (L L' : ι → ι → Module.End K V) (E : ι → V)
    (Q : ι → Prop) (T₀ : Finset ι) (f : ℕ → ι) (n : ℕ) (d : ℤ) (t₀ : V)
    (hf : ∀ j k, j < k → k ≤ n → f j < f k)
    (hQ : ∀ k, k ≤ n → Q (f k))
    (hT₀ : ∀ x ∈ T₀, x < f 0)
    (hL : ∀ i, Q i → ∀ k, k < n → ∀ (e : ℤ) (u : V), u ∈ F e → L i (f k) u ∈ F (e + 1))
    (hL' : ∀ k, k < n → ∀ (e : ℤ) (u : V), u ∈ F e → L' (f (k + 1)) (f k) u ∈ F (e + 1))
    (hLL' : ∀ k, k < n → ∀ (e : ℤ) (u : V), u ∈ F e →
      L (f (k + 1)) (f k) u - L' (f (k + 1)) (f k) u ∈ F e)
    (h0 : ∀ i, Q i → chainSum c κ L E γ T₀ i ∈ F d)
    (ht₀ : t₀ ∈ F d)
    (h1 : chainSum c κ L E γ T₀ (f 0) - t₀ ∈ F (d - 1))
    {k : ℕ} (hk : k < n) {i : ι} (hi : Q i)
    (hLi : ∀ (e : ℤ) (u : V), u ∈ F e → L i (f k) u - L' i (f k) u ∈ F e) :
    chainSum c κ L E γ (T₀ ∪ (Finset.range (k + 1)).image f) i
        - κ ^ (k + 1) • L' i (f k) (chainTop L' f t₀ k)
      ∈ F (d + k) := by
  obtain ⟨ih1, ih2, ih3⟩ := chainSum_top F hF c κ γ L L' E Q T₀ f n d t₀ hf hQ hT₀ hL hL' hLL'
    h0 ht₀ h1 k hk.le
  rw [chainSum_union_image_range_succ c κ γ L E hf hT₀ hk.le i, pow_succ']
  exact sub_smul_mem_of_filtered F (hL i hi k hk) hLi (ih1 i hi) ih2 ih3

end OddSingularVector
