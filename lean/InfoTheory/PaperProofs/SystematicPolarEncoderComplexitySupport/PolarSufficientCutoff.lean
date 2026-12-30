import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarRoundedDepthBounds
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarWarmupLogDepth

/-! The actual good and bad prefix masses beyond their two sufficient cutoffs. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Beyond the respective sharp cutoffs, at most (4η) of the capacity
    or its complement is missing from the corresponding pure-prefix mass. -/
theorem mixture_purity_beyond_sufficient_cutoffs (U : InteriorBms) {η : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ s : ℕ, ∀ n t : ℕ, ∀ {f : ℝ}, 1 ≤ f → 2 ≤ s + n + t → 64 ≤ η ^ 3 * (n : ℝ) →
      let m : ℕ := s + n + t
      let A := Real.logb 2 (m : ℝ)
      let B := Real.logb 2 ((m : ℝ) + f)
      (((s : ℝ) ≤ η * B / 4) → ⌈(2 + η) * B⌉₊ ≤ s + n →
        mixtureCapacity U.val - 4 * η ≤ purePrefixFraction (s := s+n) (t := t)
          (mixtureThresholdInformation U.val f)) ∧
      (((s : ℝ) ≤ η * A / 4) → ⌈(2 + η) * A⌉₊ ≤ s + n →
        1 - mixtureCapacity U.val - 4 * η ≤ purePrefixFraction (s := s+n) (t := t)
          (fun z => ¬mixtureThresholdInformation U.val f z)) := by
  obtain ⟨s,hWarmup⟩ := mixturePurePrefix_warmup_bounds U hη
  refine ⟨s,?_⟩
  intro n t f hf hm hv
  dsimp only
  let m : ℕ := s + n + t
  let A := Real.logb 2 (m : ℝ)
  let B := Real.logb 2 ((m : ℝ) + f)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith only [hmR]
  have hmf₀ : 0 < (m : ℝ) + f := by linarith only [hmR,hf]
  have hA : 0 < A := Real.logb_pos (by norm_num) (by linarith only [hmR])
  have hB : 0 < B := Real.logb_pos (by norm_num) (by linarith only [hmR,hf])
  have ht : (t : ℝ) ≤ m := by exact_mod_cast (Nat.le_add_left t (s+n))
  constructor
  · intro hWarm hDepth
    obtain ⟨hd,hVariance,hMargin⟩ := polar_sufficient_window_margin hB hη hη₁ hWarm hDepth hv
    refine (hWarmup n t hd hf hVariance).1 ?_
    have hpow : (2 : ℝ) ^ B = (m : ℝ) + f :=
      Real.rpow_logb (by norm_num) (by norm_num) hmf₀
    have h := hMargin
    rw [hpow] at h
    linarith only [h, ht, hm₀, hf]
  · intro hWarm hDepth
    obtain ⟨hd,hVariance,hMargin⟩ := polar_sufficient_window_margin hA hη hη₁ hWarm hDepth hv
    refine (hWarmup n t hd hf hVariance).2 ?_
    have hpow : (2 : ℝ) ^ A = (m : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hm₀
    have h := hMargin
    rw [hpow] at h
    linarith only [h, ht, hm₀]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
