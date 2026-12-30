import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelPrefixMass
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelWarmupMass

/-! The MDS warmup delivers the capacity weights at a fixed depth. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem mdsEndpointLogDepth_of_small {l : ℕ} (hl : 2 ≤ l) (z : MdsInterior)
    {D : ℝ} (hz : z.val ≤ (l : ℝ) ^ (-(D + 2)) / 2 ^ l) : D + 2 ≤ mdsEndpointLogDepth l z := by
  have hL₁ : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hL₀ := zero_lt_one.trans hL₁
  have hL := Real.log_pos hL₁
  have hPower : (2 : ℝ) ^ l * z.val ≤ (l : ℝ) ^ (-(D + 2)) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hz
  have h := Real.log_le_log (mul_pos (by positivity) z.property.1) hPower
  rw [Real.log_rpow hL₀] at h
  unfold mdsEndpointLogDepth
  change D + 2 ≤ -(Real.log ((2 : ℝ) ^ l * z.val) / Real.log (l : ℝ))
  rw [← neg_div, le_div_iff₀ hL]
  linarith only [h]

private theorem kernelWordFraction_nonneg {l n : ℕ} (p : KernelWord l n → Prop) : 0 ≤ kernelWordFraction p := by
  unfold kernelWordFraction
  positivity

/-- A single fixed warmup depth gives both purity estimates for all
    subsequent depths that meet their finite growth condition. -/
theorem mdsKernel_sufficient_pure_masses {l : ℕ} (hl : 2 ≤ l) (z : MdsInterior) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ {n t : ℕ} {d f : ℝ}, 0 < d → 1 ≤ f → (n : ℝ) * mdsDigitVariance l / d ^ 2 ≤ η →
      let p := mdsThresholdSet (l := l) (m := s + n + t) z.val f
      ((t : ℝ) + f < 2 * (l : ℝ) ^ (n * mdsKernelExponent l - d) →
        1 - z.val - 4 * η ≤ kernelPureFraction p (Nat.le_add_right (s + n) t)) ∧
      ((t : ℝ) + 1 < 2 * (l : ℝ) ^ (n * mdsKernelExponent l - d) →
        z.val - 4 * η ≤ kernelPureFraction (fun w => ¬p w) (Nat.le_add_right (s + n) t)) := by
  let D := (2 * (l : ℝ)) / η
  let δ := min η (min (1 / 4) ((l : ℝ) ^ (-(D + 2)) / 2 ^ l))
  have hL : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hδ : 0 < δ := lt_min hη (lt_min (by norm_num) (div_pos (Real.rpow_pos_of_pos hL _) (by positivity)))
  have hδ₁ : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η := min_le_left _ _
  have hδD : δ ≤ (l : ℝ) ^ (-(D + 2)) / 2 ^ l := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s, hGoodMass, hBadMass⟩ := mdsKernel_warmup_masses hl
    (show z.val ∈ Set.Icc (0 : ℝ) 1 from ⟨z.property.1.le, z.property.2.le⟩) hδ hδ₁ hη
  let good (w : KernelWord l s) := D + 2 ≤ mdsEndpointLogDepth l (mdsInteriorPath z w)
  let bad (w : KernelWord l s) := D + 2 ≤ mdsEndpointLogDepth l (mdsInteriorReflect (mdsInteriorPath z w))
  have hGood : 1 - z.val - 2 * η ≤ kernelWordFraction good := by
    apply (show 1 - z.val - 2 * η ≤ 1 - z.val - δ - η by linarith only [hδη]).trans
    apply hGoodMass.trans (kernelWordFraction_mono ?_)
    intro w hw
    apply mdsEndpointLogDepth_of_small hl
    rw [mdsInteriorPath_val]
    exact hw.trans hδD
  have hBad : z.val - 2 * η ≤ kernelWordFraction bad := by
    apply (show z.val - 2 * η ≤ z.val - δ - η by linarith only [hδη]).trans
    apply hBadMass.trans (kernelWordFraction_mono ?_)
    intro w hw
    apply mdsEndpointLogDepth_of_small hl
    change 1 - (mdsInteriorPath z w).val ≤ _
    rw [mdsInteriorPath_val]
    exact hw.trans hδD
  refine ⟨s, ?_⟩
  intro n t d f hd hf hVariance
  have hFactor : 1 - 2 * η ≤ 1 - η - (n : ℝ) * mdsDigitVariance l / d ^ 2 := by linarith only [hVariance]
  have hMass (p : KernelWord l s → Prop) : kernelWordFraction p - 2 * η ≤
      (1 - η - (n : ℝ) * mdsDigitVariance l / d ^ 2) * kernelWordFraction p := by
    have h₁ := mul_le_mul_of_nonneg_right hFactor (kernelWordFraction_nonneg p)
    have h₂ := mul_le_mul_of_nonneg_left (kernelWordFraction_le_one (show 0 < l by omega) p) (show 0 ≤ 2 * η by positivity)
    linarith only [h₁, h₂, show (1 - 2 * η) * kernelWordFraction p = kernelWordFraction p - 2 * η * kernelWordFraction p by ring]
  obtain ⟨hSGood, hSBad⟩ := mdsKernel_pure_mass (s := s) (n := n) (t := t) hl z hf hη hd
  exact ⟨fun h => (show 1 - z.val - 4 * η ≤ kernelWordFraction good - 2 * η by linarith only [hGood]).trans
      ((hMass good).trans (hSGood h)),
    fun h => (show z.val - 4 * η ≤ kernelWordFraction bad - 2 * η by linarith only [hBad]).trans
      ((hMass bad).trans (hSBad h))⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
