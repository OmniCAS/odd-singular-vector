/-
Corollary 3 of Liu–Luo–Wang, existence half: the odd Shapovalov element `θ_β = ∑_J E_J ∏_{k ∉ J} C_k`
(`thetaGL`, `Defs/GLShapovalov.lean`) satisfies `θ_β v_λ⁺ = S_{-β} v_λ⁺` for every weight `λ`.

* `cCart_smul_hwv`: `C_k v_λ⁺ = c_k(λ) v_λ⁺` (the Cartan elements act on `v_λ⁺` by `λ`);
* `listProd_cCart_smul_hwv`: the same for a product of `C_k` along a list;
* `thetaGL_smul_hwv`: `θ_β v_λ⁺ = S_{-β} v_λ⁺`; with Theorem 1 (`isPrimitive_S_smul`, `hasWeight_S_smul`,
  `S_smul_hwv_ne_zero'`) it is a singular vector of weight `λ - β` for `β`-atypical `λ`.
-/
import OddSingularVector.Defs.GLShapovalov
import OddSingularVector.Singular
import OddSingularVector.Model.Rep

namespace OddSingularVector

universe u

variable {K : Type u} [Field K] {m n : ℕ}

/-- `C_k v_λ⁺ = c_k(λ) v_λ⁺`. -/
theorem cCart_smul_hwv (lam : Idx m n → K) (p q k : Idx m n) :
    cCart K p q k • hwv lam = cCoeff lam p q k • hwv lam := by
  unfold cCart cCoeff
  split_ifs with hk
  · rw [add_smul, sub_smul, E_diag_smul_hwv, E_diag_smul_hwv, algebraMap_smul, algebraMap_smul,
      algebraMap_smul]
    module
  · rw [sub_smul, sub_smul, E_diag_smul_hwv, E_diag_smul_hwv, algebraMap_smul, algebraMap_smul,
      algebraMap_smul]
    module

/-- A product of the `C_k` along a list acts on `v_λ⁺` by the product of the `c_k(λ)`. -/
theorem listProd_cCart_smul_hwv (lam : Idx m n → K) (p q : Idx m n) :
    ∀ l : List (Idx m n),
      (l.map (cCart K p q)).prod • hwv lam = (l.map (cCoeff lam p q)).prod • hwv lam
  | [] => by simp
  | k :: l => by
    rw [List.map_cons, List.prod_cons, mul_smul, listProd_cCart_smul_hwv lam p q l,
      smul_algebra_smul_comm, cCart_smul_hwv, smul_smul, List.map_cons, List.prod_cons, mul_comm]

theorem listProd_sort_map (s : Finset (Idx m n)) (f : Idx m n → K) :
    ((s.sort (· ≤ ·)).map f).prod = ∏ x ∈ s, f x := by
  rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq (s := s) (r := (· ≤ ·)), Multiset.map_coe,
    Multiset.prod_coe]

/-- **Corollary 3, existence.** `θ_β v_λ⁺ = S_{-β} v_λ⁺` for every weight `λ`. -/
theorem thetaGL_smul_hwv (lam : Idx m n → K) (p q : Idx m n) :
    thetaGL K p q • hwv lam = S lam p q • hwv lam := by
  unfold thetaGL S
  rw [Finset.sum_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [mul_smul, listProd_cCart_smul_hwv, smul_algebra_smul_comm, smul_assoc]
  congr 1
  unfold dJ
  exact listProd_sort_map _ _

/-- `θ_β` is a Shapovalov element: for a `β`-atypical weight, `θ_β v_λ⁺` is a singular vector of weight
`λ - β`. -/
theorem thetaGL_singular [CharZero K] (p q : Idx m n) (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → K) (hlam : Atypical lam p q) :
    IsSingular K m n (thetaGL K p q • hwv lam) ∧
      HasWeight K (shift lam p q) (thetaGL K p q • hwv lam) := by
  rw [thetaGL_smul_hwv]
  exact ⟨⟨S_smul_hwv_ne_zero' lam (lt_of_lt_of_le hp hq),
      isPrimitive_S_smul hp hq hlam (isPrimitive_hwv lam) (hasWeight_hwv lam)⟩,
    hasWeight_S_smul hp hq (hasWeight_hwv lam)⟩

end OddSingularVector
