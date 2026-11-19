/-
Solution file for `comparator`: the statements of `Challenge/OspChain.lean`, proved by the
development in `OddSingularVector/` (`OSP/ChainFormula.lean`).
-/
import OddSingularVector.OSP.ChainFormula
import Mathlib.Basic.Complex.Basic

namespace OddSingularVector

/-! ### The roots `δ_s + ε_t` -/

/-- **The chain sum for `β = δ_s + ε_t` has weight `λ - β`** (positions `p < N ≤ q`, `s = N - p`,
`t = q - N + 1`; every weight `λ`). -/
theorem chain_plus_weight {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    HasWeightO ℂ odd (shiftPlus lam p q)
      (chainO odd lam (some (true, q)) p • hwvO odd lam) :=
  (chainO_plus odd lam hp hq).1

/-- **The chain sum for `β = δ_s + ε_t` is annihilated by `n⁺`** when `λ` is `β`-atypical. -/
theorem chain_plus_primitive {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus odd lam p q) :
    IsPrimitiveO ℂ odd N M (chainO odd lam (some (true, q)) p • hwvO odd lam) :=
  (chainO_plus odd lam hp hq).2 hlam

/-- **The chain sum for `β = δ_s + ε_t` is a singular vector** when `λ` is `β`-atypical and none
of the linear forms `A(x)`, `B(k)` of the formula vanishes at `λ`. -/
theorem chain_plus_singular {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : AtypicalPlus odd lam p q)
    (hA : ∀ n ∈ rowsO odd N M (posO (some (true, q) : IdxO N M)),
      ellO odd lam (some (true, q)) - ellO odd lam (atO n) ≠ 0)
    (hB : ∀ k ∈ colsO p, lam p - lam k + (((k : ℕ) : ℂ) - ((p : ℕ) : ℂ)) ≠ 0) :
    IsSingularO ℂ odd N M (chainO odd lam (some (true, q)) p • hwvO odd lam) :=
  ⟨chainO_ne_zero odd lam (q_mem_Se odd true hq) hp hA hB, (chainO_plus odd lam hp hq).2 hlam⟩

/-! ### The roots `δ_s - ε_t` -/

/-- **The chain sum for `β = δ_s - ε_t` has weight `λ - β`** (every weight `λ`). -/
theorem chain_minus_weight {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) :
    HasWeightO ℂ odd (shift lam p q)
      (chainO odd lam (some (false, q)) p • hwvO odd lam) :=
  (chainO_minus odd lam hp hq).1

/-- **The chain sum for `β = δ_s - ε_t` is annihilated by `n⁺`** when `λ` is `β`-atypical. -/
theorem chain_minus_primitive {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : Atypical lam p q) :
    IsPrimitiveO ℂ odd N M (chainO odd lam (some (false, q)) p • hwvO odd lam) :=
  (chainO_minus odd lam hp hq).2 hlam

/-- **The chain sum for `β = δ_s - ε_t` is a singular vector** when `λ` is `β`-atypical and none
of the linear forms of the formula vanishes at `λ`. -/
theorem chain_minus_singular {N M : ℕ} (odd : Bool) (p q : Idx N M) (hp : (p : ℕ) < N)
    (hq : N ≤ (q : ℕ)) (lam : Idx N M → ℂ) (hlam : Atypical lam p q)
    (hA : ∀ n ∈ rowsO odd N M (posO (some (false, q) : IdxO N M)),
      ellO odd lam (some (false, q)) - ellO odd lam (atO n) ≠ 0)
    (hB : ∀ k ∈ colsO p, lam p - lam k + (((k : ℕ) : ℂ) - ((p : ℕ) : ℂ)) ≠ 0) :
    IsSingularO ℂ odd N M (chainO odd lam (some (false, q)) p • hwvO odd lam) :=
  ⟨chainO_ne_zero odd lam (q_mem_Se odd false hq) hp hA hB, (chainO_minus odd lam hp hq).2 hlam⟩

/-! ### The non-isotropic roots `δ_s` of `osp(2M+1|2N)` -/

/-- **The chain sum for `β = δ_s` has weight `λ - β`** (position `p < N`, `s = N - p`; every
weight `λ`). -/
theorem chain_zero_weight {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N) (lam : Idx N M → ℂ) :
    HasWeightO ℂ true (shiftZero lam p) (chainO true lam none p • hwvO true lam) :=
  (chainO_zero lam hp).1

/-- **The chain sum for `β = δ_s` is annihilated by `n⁺`** when `2 (λ + ρ, β) = (β, β)`. -/
theorem chain_zero_primitive {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N) (lam : Idx N M → ℂ)
    (hlam : AtypicalZero lam p) :
    IsPrimitiveO ℂ true N M (chainO true lam none p • hwvO true lam) :=
  (chainO_zero lam hp).2 hlam

/-- **The chain sum for `β = δ_s` is a singular vector** when `2 (λ + ρ, β) = (β, β)` and none of
the linear forms of the formula vanishes at `λ`. -/
theorem chain_zero_singular {N M : ℕ} (p : Idx N M) (hp : (p : ℕ) < N) (lam : Idx N M → ℂ)
    (hlam : AtypicalZero lam p)
    (hA : ∀ n ∈ rowsO true N M (posO (none : IdxO N M)),
      ellO true lam (none : IdxO N M) - ellO true lam (atO n) ≠ 0)
    (hB : ∀ k ∈ colsO p, lam p - lam k + (((k : ℕ) : ℂ) - ((p : ℕ) : ℂ)) ≠ 0) :
    IsSingularO ℂ true N M (chainO true lam none p • hwvO true lam) :=
  ⟨chainO_ne_zero true lam none_mem_Se_true hp hA hB, (chainO_zero lam hp).2 hlam⟩

end OddSingularVector
