/-
LLW Example 10 (osp(6|2), `β = δ_1 + ε_1`), with the two misprinted monomials corrected (`ex10O`,
`Defs/OSPExample10.lean`): the statements of `Challenge/OspExample10.lean` over `ℂ`.

* `chainO_ex10_smul`, `dchainO_ex10_smul` (`OSP/Example10Br.lean`, generated): the chain-sum element is
  `-2 l_1 • ex10O` (`l_1 = λ_1 + 2`), and `dchainO = -2 • ex10O` where `l_1 = 0`.
* Where `l_1 ≠ 0`, the properties of `ex10O • v_λ⁺` follow from those of the chain-sum vector (`chainO_plus`,
  `chainO_plus_eq_zero_iff_D`, `chainO_plus_unique`); where `l_1 = 0`, from those of `dchainO • v_λ⁺`
  (`dchainO_ne_zero`, `dchainO_spec`, `dchainO_unique`). The weight is computed word by word.
-/
import OddSingularVector.OSP.Example10Br
import OddSingularVector.OSP.ChainZero
import OddSingularVector.OSP.ChainTopD

namespace OddSingularVector

variable (lam : Idx 1 3 → ℂ)

theorem hpEx10 : ((0 : Idx 1 3) : ℕ) < 1 := by decide

theorem hqEx10 : 1 ≤ ((1 : Idx 1 3) : ℕ) := by decide

theorem ltEx10 : lam (1 : Idx 1 3) + (((1 : ℕ) : ℂ) + ((3 : ℕ) : ℂ) - 1 - (((1 : Idx 1 3) : ℕ) : ℂ))
    = lam 1 + 2 := by
  norm_num

/-- `T c c` acts on `gen g • Y` by `μ(c) + wt(g)(c)`. -/
theorem hasWeightO_gen_smulEx10 {lam mu : Idx 1 3 → ℂ} {Y : VermaO false lam}
    (h : HasWeightO ℂ false mu Y) (g : Gen 1 3) :
    HasWeightO ℂ false (fun c => mu c + wtG ℂ g c) (gen ℂ false g • Y) := by
  intro a
  have ha := h a
  rw [algebraMap_smul] at ha
  show _ = algebraMap ℂ (UO ℂ false 1 3) (mu a + wtG ℂ g a) • _
  rw [algebraMap_smul, ← mul_smul, gen_Tdiag_comm, add_smul, mul_smul, ha, smul_algebra_smul_comm,
    smul_assoc, add_smul]

theorem HasWeightO.congrEx10 {lam mu nu : Idx 1 3 → ℂ} {Y : VermaO false lam}
    (h : HasWeightO ℂ false mu Y) (e : mu = nu) : HasWeightO ℂ false nu Y := e ▸ h

theorem HasWeightO.addEx10 {lam mu : Idx 1 3 → ℂ} {Y Z : VermaO false lam}
    (h : HasWeightO ℂ false mu Y) (h' : HasWeightO ℂ false mu Z) : HasWeightO ℂ false mu (Y + Z) := by
  intro a; rw [smul_add, smul_add, h a, h' a]

theorem HasWeightO.smulEx10 {lam mu : Idx 1 3 → ℂ} {Y : VermaO false lam}
    (h : HasWeightO ℂ false mu Y) (c : ℂ) : HasWeightO ℂ false mu (c • Y) := by
  intro a; rw [smul_algebra_smul_comm, h a, smul_algebra_smul_comm]

set_option maxHeartbeats 4000000 in
/-- **The vector of Example 10 has weight `λ - β`**, for every `λ`. -/
theorem ex10_weight : HasWeightO ℂ false (shiftPlus lam 0 1) (ex10O ℂ lam • hwvO false lam) := by
  have w0 := (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_hwvO (K := ℂ) false lam) (Gen.T (1 : Idx 1 3) 0)) (Gen.T (2 : Idx 1 3) 1)) (Gen.T (2 : Idx 1 3) 1)) (Gen.Q (3 : Idx 1 3) 2)) (Gen.T (3 : Idx 1 3) 2)).congrEx10 (nu := shiftPlus lam 0 1) (by funext c; fin_cases c <;> simp [wtG, leadI, ec, shiftPlus] <;> ring)
  have w1 := (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_hwvO (K := ℂ) false lam) (Gen.T (1 : Idx 1 3) 0)) (Gen.T (2 : Idx 1 3) 1)) (Gen.Q (3 : Idx 1 3) 1)) (Gen.T (3 : Idx 1 3) 2)).congrEx10 (nu := shiftPlus lam 0 1) (by funext c; fin_cases c <;> simp [wtG, leadI, ec, shiftPlus] <;> ring)
  have w2 := (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_hwvO (K := ℂ) false lam) (Gen.T (1 : Idx 1 3) 0)) (Gen.T (2 : Idx 1 3) 1)) (Gen.T (3 : Idx 1 3) 1)) (Gen.Q (3 : Idx 1 3) 2)).congrEx10 (nu := shiftPlus lam 0 1) (by funext c; fin_cases c <;> simp [wtG, leadI, ec, shiftPlus] <;> ring)
  have w3 := (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_hwvO (K := ℂ) false lam) (Gen.T (2 : Idx 1 3) 0)) (Gen.T (2 : Idx 1 3) 1)) (Gen.Q (3 : Idx 1 3) 2)) (Gen.T (3 : Idx 1 3) 2)).congrEx10 (nu := shiftPlus lam 0 1) (by funext c; fin_cases c <;> simp [wtG, leadI, ec, shiftPlus] <;> ring)
  have w4 := (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_hwvO (K := ℂ) false lam) (Gen.T (1 : Idx 1 3) 0)) (Gen.T (2 : Idx 1 3) 1)) (Gen.Q (2 : Idx 1 3) 1)).congrEx10 (nu := shiftPlus lam 0 1) (by funext c; fin_cases c <;> simp [wtG, leadI, ec, shiftPlus] <;> ring)
  have w5 := (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_hwvO (K := ℂ) false lam) (Gen.T (1 : Idx 1 3) 0)) (Gen.T (3 : Idx 1 3) 1)) (Gen.Q (3 : Idx 1 3) 1)).congrEx10 (nu := shiftPlus lam 0 1) (by funext c; fin_cases c <;> simp [wtG, leadI, ec, shiftPlus] <;> ring)
  have w6 := (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_hwvO (K := ℂ) false lam) (Gen.Q (3 : Idx 1 3) 0)) (Gen.T (2 : Idx 1 3) 1)) (Gen.T (3 : Idx 1 3) 2)).congrEx10 (nu := shiftPlus lam 0 1) (by funext c; fin_cases c <;> simp [wtG, leadI, ec, shiftPlus] <;> ring)
  have w7 := (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_hwvO (K := ℂ) false lam) (Gen.T (3 : Idx 1 3) 0)) (Gen.T (2 : Idx 1 3) 1)) (Gen.Q (3 : Idx 1 3) 2)).congrEx10 (nu := shiftPlus lam 0 1) (by funext c; fin_cases c <;> simp [wtG, leadI, ec, shiftPlus] <;> ring)
  have w8 := (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_hwvO (K := ℂ) false lam) (Gen.T (2 : Idx 1 3) 0)) (Gen.Q (3 : Idx 1 3) 1)) (Gen.T (3 : Idx 1 3) 2)).congrEx10 (nu := shiftPlus lam 0 1) (by funext c; fin_cases c <;> simp [wtG, leadI, ec, shiftPlus] <;> ring)
  have w9 := (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_hwvO (K := ℂ) false lam) (Gen.T (2 : Idx 1 3) 0)) (Gen.T (3 : Idx 1 3) 1)) (Gen.Q (3 : Idx 1 3) 2)).congrEx10 (nu := shiftPlus lam 0 1) (by funext c; fin_cases c <;> simp [wtG, leadI, ec, shiftPlus] <;> ring)
  have w10 := (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_hwvO (K := ℂ) false lam) (Gen.T (2 : Idx 1 3) 0)) (Gen.Q (2 : Idx 1 3) 1)).congrEx10 (nu := shiftPlus lam 0 1) (by funext c; fin_cases c <;> simp [wtG, leadI, ec, shiftPlus] <;> ring)
  have w11 := (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_hwvO (K := ℂ) false lam) (Gen.Q (2 : Idx 1 3) 0)) (Gen.T (2 : Idx 1 3) 1)).congrEx10 (nu := shiftPlus lam 0 1) (by funext c; fin_cases c <;> simp [wtG, leadI, ec, shiftPlus] <;> ring)
  have w12 := (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_hwvO (K := ℂ) false lam) (Gen.Q (3 : Idx 1 3) 0)) (Gen.T (3 : Idx 1 3) 1)).congrEx10 (nu := shiftPlus lam 0 1) (by funext c; fin_cases c <;> simp [wtG, leadI, ec, shiftPlus] <;> ring)
  have w13 := (hasWeightO_gen_smulEx10 (hasWeightO_gen_smulEx10 (hasWeightO_hwvO (K := ℂ) false lam) (Gen.T (3 : Idx 1 3) 0)) (Gen.Q (3 : Idx 1 3) 1)).congrEx10 (nu := shiftPlus lam 0 1) (by funext c; fin_cases c <;> simp [wtG, leadI, ec, shiftPlus] <;> ring)
  have w14 := (hasWeightO_gen_smulEx10 (hasWeightO_hwvO (K := ℂ) false lam) (Gen.Q (1 : Idx 1 3) 0)).congrEx10 (nu := shiftPlus lam 0 1) (by funext c; fin_cases c <;> simp [wtG, leadI, ec, shiftPlus] <;> ring)
  unfold ex10O genO10
  simp only [add_smul, smul_assoc, mul_smul]
  repeat' (first | apply HasWeightO.addEx10 | apply HasWeightO.smulEx10 | assumption)

theorem ex10_chain :
    chainO false lam (some (true, 1)) 0 • hwvO false lam
      = algebraMap ℂ (UO ℂ false 1 3) (-(2 * (lam 1 + 2))) • (ex10O ℂ lam • hwvO false lam) := by
  rw [algebraMap_smul]
  exact chainO_ex10_smul lam _

theorem ex10_dchain (h : lam 1 + 2 = 0) :
    dchainO false lam 0 1 • hwvO false lam = (-2 : ℂ) • (ex10O ℂ lam • hwvO false lam) :=
  dchainO_ex10_smul lam h _

theorem ex10_ne_zero : ex10O ℂ lam • hwvO false lam ≠ 0 := by
  intro h0
  by_cases hl : lam 1 + 2 = 0
  · apply dchainO_ne_zero lam hpEx10 hqEx10
    rw [ex10_dchain lam hl, h0, smul_zero]
  · apply hl
    rw [← ltEx10 lam]
    refine (chainO_plus_eq_zero_iff_D lam hpEx10 hqEx10
      (fun hN _ hm => wCas_top_D hN hm hqEx10)).mp ?_
    rw [ex10_chain, h0, smul_zero]

theorem ex10_primitive (hlam : AtypicalPlus false lam 0 1) :
    IsPrimitiveO ℂ false 1 3 (ex10O ℂ lam • hwvO false lam) := by
  intro g hg
  by_cases hl : lam 1 + 2 = 0
  · have hP := (dchainO_spec lam hpEx10 hqEx10 hlam (by rw [ltEx10]; exact hl)).2 g hg
    rw [ex10_dchain lam hl, smul_algebra_smul_comm] at hP
    exact (smul_eq_zero.mp hP).resolve_left (by norm_num)
  · have hP := (chainO_plus false lam hpEx10 hqEx10).2 hlam g hg
    rw [ex10_chain, algebraMap_smul, smul_algebra_smul_comm] at hP
    refine (smul_eq_zero.mp hP).resolve_left ?_
    intro h2; apply hl; linear_combination -h2 / 2

theorem ex10_unique (hlam : AtypicalPlus false lam 0 1)
    (w : VermaO false lam) (hw : IsPrimitiveO ℂ false 1 3 w)
    (hwt : HasWeightO ℂ false (shiftPlus lam 0 1) w) :
    ∃ c : ℂ, w = algebraMap ℂ (UO ℂ false 1 3) c • (ex10O ℂ lam • hwvO false lam) := by
  by_cases hl : lam 1 + 2 = 0
  · obtain ⟨c, hc⟩ := dchainO_unique lam hpEx10 hqEx10 hlam (by rw [ltEx10]; exact hl) w hw hwt
    refine ⟨c * -2, ?_⟩
    rw [hc, ex10_dchain lam hl, algebraMap_smul, smul_smul]
  · have hne : chainO false lam (some (true, 1)) 0 • hwvO false lam ≠ 0 := by
      intro h0
      apply hl
      rw [← ltEx10 lam]
      exact (chainO_plus_eq_zero_iff_D lam hpEx10 hqEx10
        (fun hN _ hm => wCas_top_D hN hm hqEx10)).mp h0
    obtain ⟨c, hc⟩ := chainO_plus_unique false lam hpEx10 hqEx10 hlam hne w hw hwt
    refine ⟨c * -(2 * (lam 1 + 2)), ?_⟩
    rw [hc, ex10_chain, algebraMap_smul, algebraMap_smul, smul_smul]

end OddSingularVector
