/-
Uniqueness for the non-isotropic root `β = δ_s` of `osp(2M+1|2N)` for every `M ≥ 0`.

`OSP/ChainUnique.lean` proves it for `M ≥ 1` through `OSP/UniqueB.lean`, whose highest odd
generator `T N (N-1)` exists only when `M ≥ 1`. For `M = 0`, the Lie superalgebra `osp(1|2N)`,
`g_0 = gl(N)` and the odd lowering generators are the `Rm a` (weight `-δ`), with `V_0` the line of
the vector `none`. The eliminations of `OSP/Invariant.lean` still apply:

* `hc_zero_of_ne_cZero`: in the row `none` of the matrix of the symbols the entries in the columns
  `(0, b)`, `b + 1 < N`, vanish (`col_elim`), and by the symmetry of the matrix these entries are
  the symbols at `Rm b`; so only the symbol at `cZero = Rm (N-1)`, the root vector of the simple
  odd root `-δ_1`, survives;
* `top_support_zero`: that symbol is an invariant polynomial, so it involves only the simple
  generators `T (b + 1) b` of `gl(N)` (`pderiv_eq_zero_of_invB`, which has no hypothesis on `M`),
  and its monomials have a prescribed weight;
* `topData_zero`: the data of `OSP/UniqueGen.lean`, so two families are proportional
  (`singFam_unique_gen`).

`chainO_zero_unique_all` and `hom_zero_all` are then the statements of `OSP/ChainUnique.lean`
without `M ≥ 1`.
-/
import OddSingularVector.OSP.ChainUnique
import OddSingularVector.OSP.UniqueGen

namespace OddSingularVector

open Finset

open scoped Matrix

universe u

variable {K : Type u} [Field K] {N M : ℕ}

/-! ### The highest odd generator of `osp(1|2N)` -/

/-- The odd lowering generator `Rm (N-1)`, the root vector of `-δ_1`. -/
def cZero (hN : 0 < N) : LO true N M :=
  ⟨.Rm ⟨N - 1, by omega⟩, ⟨rfl, Nat.sub_lt hN Nat.one_pos⟩⟩

/-- For `M = 0` only the symbol at `cZero` survives in the top degree. -/
theorem hc_zero_of_ne_cZero [CharZero K] (hN : 0 < N) (hM : M = 0) {lam mu : Idx N M → K}
    {p : LO true N M → MvPolynomial (LE true N M) K} (hs : IsSingFam true lam mu p) (k : ℕ)
    (hp : ∀ c, (p c).totalDegree ≤ k) (c : LO true N M) (hc : c ≠ cZero hN) :
    MvPolynomial.homogeneousComponent k (p c) = 0 := by
  have hsym := hs.hsym k hp
  rcases c with ⟨g, hg⟩
  cases g with
  | T x a =>
    exfalso
    have h1 : N ≤ (x : ℕ) := hg.2
    have h2 := x.isLt
    omega
  | Q a x =>
    exfalso
    have h1 : N ≤ (x : ℕ) := hg.2
    have h2 := x.isLt
    omega
  | Rm a =>
    have h1 : (a : ℕ) < N := hg.2
    have ha : (a : ℕ) + 1 < N := by
      by_contra h
      apply hc
      apply Subtype.ext
      show (Gen.Rm a : Gen N M) = Gen.Rm ⟨N - 1, _⟩
      rw [Gen.Rm.injEq]
      exact Fin.ext (by
        show (a : ℕ) = N - 1
        omega)
    have e := PhiM_lead true (fun c => MvPolynomial.homogeneousComponent k (p c))
      (⟨.Rm a, hg⟩ : LO true N M)
    have e' : PhiM true (fun c => MvPolynomial.homogeneousComponent k (p c))
        (some (true, a)) none = MvPolynomial.homogeneousComponent k (p ⟨.Rm a, hg⟩) := e
    rw [← e']
    have hm := PhiM_mirror true (fun c => MvPolynomial.homogeneousComponent k (p c))
      (some (true, a) : IdxO N M) none
    have hz : PhiM true (fun c => MvPolynomial.homogeneousComponent k (p c)) none
        (some (false, a)) = 0 :=
      col_elim true (fun c => MvPolynomial.homogeneousComponent k (p c)) hsym none rfl _ a rfl ha
    have hm' : PhiM true (fun c => MvPolynomial.homogeneousComponent k (p c)) none
        (some (false, a))
        = (-thO K (some (true, a) : IdxO N M) none)
          • PhiM true (fun c => MvPolynomial.homogeneousComponent k (p c))
              (some (true, a)) none := hm
    rw [hz] at hm'
    exact (smul_eq_zero.mp hm'.symm).resolve_left (neg_ne_zero.mpr (thO_ne_zero _ _))
  | P a b => exact hg.elim
  | Rp a => exact hg.elim

/-- The monomials of the top component at `cZero` involve only simple generators and have a
prescribed weight. -/
theorem top_support_zero [CharZero K] (hN : 0 < N) (hM : M = 0) {lam mu : Idx N M → K}
    {p : LO true N M → MvPolynomial (LE true N M) K} (hs : IsSingFam true lam mu p) (k : ℕ)
    (hp : ∀ c, (p c).totalDegree ≤ k) {e : LE true N M →₀ ℕ}
    (he : e ∈ (MvPolynomial.homogeneousComponent k (p (cZero hN))).support) :
    (∀ g : LE true N M, ¬ IsSimpleB g.1 → e g = 0) ∧
      ∀ a, wtE K true e a = mu a - lam a - wtG K (cZero (M := M) hN).1 a := by
  classical
  have hinv : ∀ h : LE true N M, DE true (mat K true h.1)ᵀ
      (MvPolynomial.homogeneousComponent k (p (cZero hN))) = 0 := by
    intro h
    have h1 := hs.hsym k hp h (cZero hN)
    rw [Finset.sum_eq_single (cZero hN)] at h1
    · rwa [aE_transpose_self, zero_smul, add_zero] at h1
    · intro c' _ hne
      rw [hc_zero_of_ne_cZero hN hM hs k hp c' hne, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨fun g hg => support_of_pderiv_zero _ g (pderiv_eq_zero_of_invB _ hinv g hg) he,
    fun a => ?_⟩
  exact wtE_of_eigen true a (hs.hwt k hp a (cZero hN)) he

/-- The data of the uniqueness argument for `osp(1|2N)`. -/
theorem topData_zero [CharZero K] (hN : 0 < N) (hM : M = 0) (lam mu : Idx N M → K) :
    TopData true lam mu (cZero hN) IsSimpleB where
  zero := fun _ hs k hp c hc => hc_zero_of_ne_cZero hN hM hs k hp c hc
  supp := fun _ hs k hp _ he => top_support_zero hN hM hs k hp he
  uniq := simple_exp_unique

/-! ### The chain-sum vector spans, for every `M` -/

/-- **Uniqueness for the non-isotropic root `β = δ_s` of `osp(2M+1|2N)`**, every `M ≥ 0`: when
`2 (λ + ρ, δ_s) = (δ_s, δ_s)`, every vector of weight `λ - δ_s` annihilated by `n⁺` is a multiple
of the chain-sum vector. -/
theorem chainO_zero_unique_all [CharZero K] (lam : Idx N M → K) {p : Idx N M}
    (hp : (p : ℕ) < N) (hat : AtypicalZero lam p) (w : VermaO true lam)
    (hw : IsPrimitiveO K true N M w) (hwt : HasWeightO K true (shiftZero lam p) w) :
    ∃ c : K, w = c • (chainO true lam none p • hwvO true lam) := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · have hN : 0 < N := by omega
    obtain ⟨hWt, hPr⟩ := chainO_zero lam hp
    have hmu := lamD_shiftZero lam hp
    obtain ⟨Py, hPy, hsy⟩ :=
      singFam_of_primitive_gen true lam (shiftZero lam p) hmu (hPr hat) hWt
    obtain ⟨Pw, hPw, hsw⟩ := singFam_of_primitive_gen true lam (shiftZero lam p) hmu hw hwt
    have hPy0 : Py ≠ 0 := by
      intro h0
      apply chainO_ne_zero_odd lam none_mem_Se_true hp
      rw [hPy, h0]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Pi.zero_apply, map_zero, mul_zero, zero_smul]
    obtain ⟨s, hs⟩ := singFam_unique_gen (topData_zero hN hM lam (shiftZero lam p)) hsy hsw hPy0
    refine ⟨s, ?_⟩
    rw [hPw, hs, hPy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, mul_smul_comm, smul_assoc]
  · exact chainO_zero_unique hM lam hp hat w hw hwt

/-- **`Hom(M(λ - δ_s), M(λ))` is one-dimensional** for `osp(2M+1|2N)`, every `M ≥ 0`, when
`2 (λ + ρ, δ_s) = (δ_s, δ_s)`. -/
theorem hom_zero_all [CharZero K] (lam : Idx N M → K) {p : Idx N M}
    (hp : (p : ℕ) < N) (hat : AtypicalZero lam p) :
    ∃ f : VermaO true (shiftZero lam p) →ₗ[UO K true N M] VermaO true lam, f ≠ 0 ∧
      ∀ g : VermaO true (shiftZero lam p) →ₗ[UO K true N M] VermaO true lam,
        ∃ c : K, ∀ x, g x = c • f x := by
  obtain ⟨hWt, hPr⟩ := chainO_zero lam hp
  refine ⟨vermaLiftO true (shiftZero lam p) _ (hPr hat) hWt, ?_, ?_⟩
  · intro h
    have e := vermaLiftO_hwvO true (shiftZero lam p) _ (hPr hat) hWt
    rw [h, LinearMap.zero_apply] at e
    exact chainO_ne_zero_odd lam none_mem_Se_true hp e.symm
  · intro g
    have hgP : IsPrimitiveO K true N M (g (hwvO true (shiftZero lam p))) := by
      intro x hx
      rw [← map_smul, isPrimitiveO_hwvO true _ x hx, map_zero]
    have hgW : HasWeightO K true (shiftZero lam p) (g (hwvO true (shiftZero lam p))) := by
      intro a
      rw [← map_smul, hasWeightO_hwvO true _ a, map_smul]
    obtain ⟨c, hc⟩ := chainO_zero_unique_all lam hp hat _ hgP hgW
    refine ⟨c, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have e : (Submodule.Quotient.mk a : VermaO true (shiftZero lam p))
        = a • hwvO true (shiftZero lam p) := by
      unfold hwvO
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, hc, vermaLiftO_hwvO]
    exact smul_alg_comm c a (chainO true lam none p • hwvO true lam)

end OddSingularVector
