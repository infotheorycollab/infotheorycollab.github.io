import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BhattacharyyaPath
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MixedPrefixes

/-! Transferring an endpoint tail estimate to the mixed prefix count. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The two transforms can amplify a nonnegative measure by at most a uniform
factor per step. No positivity assumption is needed at absorbing endpoints. -/
theorem syntheticPrefix_growth_upper {Channel : Type*} (minus plus : Channel → Channel)
    (q : Channel → ℝ) {factor : ℝ} (hf : 0 ≤ factor)
    (hm : ∀ U, q (minus U) ≤ factor * q U) (hp : ∀ U, q (plus U) ≤ factor * q U)
    (U : Channel) (w : List Bool) :
    q (syntheticPrefix minus plus U w) ≤ factor ^ w.length * q U := by
  induction w generalizing U with
  | nil => simp [syntheticPrefix]
  | cons b w ih =>
    have hpow : 0 ≤ factor ^ w.length := pow_nonneg hf _
    cases b
    · have h := (ih (minus U)).trans (mul_le_mul_of_nonneg_left (hm U) hpow)
      simpa [syntheticPrefix, pow_succ, mul_assoc] using h
    · have h := (ih (plus U)).trans (mul_le_mul_of_nonneg_left (hp U) hpow)
      simpa [syntheticPrefix, pow_succ, mul_assoc] using h

/-- A certificate that a prefix is wholly selected or wholly excluded removes it
from the mixed set. Therefore any endpoint-tail failure probability bounds the
mixed-prefix density. -/
theorem mixedDensity_le_uncertified {s t : ℕ} (p : Word (s + t) → Prop)
    (good bad : Word s → Prop) [DecidablePred good] [DecidablePred bad]
    (hgood : ∀ w, good w → ∀ u, suffixSlice p w u)
    (hbad : ∀ w, bad w → ∀ u, ¬suffixSlice p w u) :
    mixedDensity p s ≤ ((Finset.univ.filter fun w => ¬(good w ∨ bad w)).card : ℚ) / 2 ^ s := by
  classical
  have hc : mixedCount p s ≤ (Finset.univ.filter fun w => ¬(good w ∨ bad w)).card := by
    rw [mixedCount_card p (Nat.le_add_right s t)]
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hsel, hnot⟩ := (mixedPrefix_suffix w p).mp (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro (hg | hb)
    · obtain ⟨u, hu⟩ := hnot
      exact hu (hgood w hg u)
    · obtain ⟨u, hu⟩ := hsel
      exact hbad w hb u hu
  apply div_le_div_of_nonneg_right (Nat.cast_le.mpr hc)
  positivity

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
