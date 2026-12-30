import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelPurePrefix
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MixedPrefixDepthWindows

/-! The two pure prefix transitions reduce the kernel depth sum to five samples. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem kernelPureFraction_nonneg {l s m : ℕ} (p : KernelWord l m → Prop) (h : s ≤ m) :
    0 ≤ kernelPureFraction p h := by
  unfold kernelPureFraction kernelWordFraction
  positivity

/-- Both depth bounds use only the two necessary cuts, the two sufficient
    cuts and a tail sample. Monotonicity supplies the intervening levels. -/
theorem kernelMixed_sum_windows {l m e₀ e₁ s₀ s₁ tail : ℕ} (hl : 0 < l)
    (p : KernelWord l m → Prop) {I δ τ : ℝ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (he : e₀ ≤ e₁) (he₁ : e₁ ≤ m) (hs : s₀ ≤ s₁) (ht : tail ≤ m) (hs₁ : s₁ ≤ tail)
    (hNEarly : kernelPureFraction (fun w => ¬p w) (he.trans he₁) ≤ δ)
    (hNLate : kernelPureFraction p he₁ ≤ δ)
    (hSEarly : 1 - I - δ ≤ kernelPureFraction (fun w => ¬p w) (hs.trans (hs₁.trans ht)))
    (hSLate : I - δ ≤ kernelPureFraction p (hs₁.trans ht))
    (hTail : kernelMixedDensity p tail ≤ τ) :
    (e₀ : ℝ) * (1 - I) + (e₁ : ℝ) * I - (e₁ : ℝ) * (2 * δ) ≤ ∑ j ∈ Finset.range m, kernelMixedDensity p j ∧
      (∑ j ∈ Finset.range m, kernelMixedDensity p j) ≤
        (s₀ : ℝ) * (1 - I) + (s₁ : ℝ) * I + (tail : ℝ) * (2 * δ) + (m : ℝ) * τ := by
  have hmGood := hSLate.trans (kernelPureFraction_monotone hl p (hs₁.trans ht) (le_refl m))
  have hmBad : kernelPureFraction (fun w => ¬p w) (le_refl m) ≤ 1 - I + δ := by
    have hmPartition := kernelPureMixed_partition hl p (le_refl m)
    have hNonneg : 0 ≤ kernelMixedDensity p m := by unfold kernelMixedDensity; positivity
    linarith only [hmPartition, hmGood, hNonneg]
  refine ⟨mixedPrefix_depth_window_lower he he₁ (kernelMixedDensity p) I (2 * δ)
    (fun j => by unfold kernelMixedDensity; positivity) ?_ ?_,
    mixedPrefix_depth_window_upper hs hs₁ ht (kernelMixedDensity p) I (2 * δ) τ
      (by positivity) hτ (fun j _ => kernelMixedDensity_le_one hl p j) ?_ ?_ ?_⟩
  · intro j hj
    have hEarly := (kernelPureFraction_monotone hl (fun w => ¬p w) hj.le (he.trans he₁)).trans hNEarly
    have hLate := (kernelPureFraction_monotone hl p (hj.le.trans he) he₁).trans hNLate
    linarith only [kernelPureMixed_partition hl p (hj.le.trans (he.trans he₁)), hEarly, hLate]
  · intro j _ hj
    have hLate := (kernelPureFraction_monotone hl p hj.le he₁).trans hNLate
    have hBad := (kernelPureFraction_monotone hl (fun w => ¬p w) (hj.le.trans he₁) (le_refl m)).trans hmBad
    linarith only [kernelPureMixed_partition hl p (hj.le.trans he₁), hLate, hBad]
  · intro j h₀ h₁
    have hj := h₁.le.trans (hs₁.trans ht)
    have hBad := hSEarly.trans (kernelPureFraction_monotone hl (fun w => ¬p w) h₀ hj)
    have hGood := kernelPureFraction_nonneg p hj
    linarith only [kernelPureMixed_partition hl p hj, hBad, hGood, hδ]
  · intro j h₀ h₁
    have hj := h₁.le.trans ht
    have hBad := hSEarly.trans (kernelPureFraction_monotone hl (fun w => ¬p w) (hs.trans h₀) hj)
    have hGood := hSLate.trans (kernelPureFraction_monotone hl p h₀ hj)
    linarith only [kernelPureMixed_partition hl p hj, hBad, hGood]
  · intro j hj _
    exact (kernelMixedDensity_antitone hl p hj).trans hTail

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
