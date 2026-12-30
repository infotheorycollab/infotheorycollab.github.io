import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedAsymptotics
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedBmsRate

/-! The asymptotic rate guarantee for the truncated-prefix BMS polar subcode. -/

open Filter InfoTheory MeasureTheory
open scoped Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def truncatedBmsRate (μ : ProbabilityMeasure OverlapLabel) (m s : ℕ) (f : ℝ) : ℝ := by
  classical
  let p : Word (s + (m - s)) → Prop := mixtureThresholdInformation μ f
  exact ((Finset.univ.filter (goodPrefix p)).card : ℝ) / 2 ^ s

/-- The retained rate is at least the symmetric BMS capacity minus an explicit
constant times the prescribed inverse power of block depth. -/
theorem truncatedPrefix_rate_asymptotic {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ, (∀ᶠ m in atTop, 1 ≤ f m) →
      Tendsto (fun m : ℕ => log2 (f m) / m) atTop (𝓝 0) →
      ∀ μ : ProbabilityMeasure OverlapLabel, ∀ᶠ m in atTop,
        let s := truncationDepth C f m
        s < m ∧ mixtureCapacity μ - (1 + 2 * Real.log 2) * (m : ℝ) ^ (-c) ≤ truncatedBmsRate μ m s (f m) := by
  obtain ⟨C, hC, hdepth⟩ := mixture_truncatedDepth hc
  refine ⟨C, hC, fun f hf hGrowth μ => ?_⟩
  have hS := (truncationDepth_div_tendsto_zero hC.le f hf hGrowth).2
  have hD := (truncatedRateDeficit_isLittleO hC.le f hf hGrowth c).bound zero_lt_one
  filter_upwards [hS, hD, hf, eventually_ge_atTop 2] with m hs hdef hfm hm
  let s := truncationDepth C f m
  let t := m - s
  let p : Word (s + t) → Prop := mixtureThresholdInformation μ (f m)
  refine ⟨hs, ?_⟩
  have hlen : s + t = m := Nat.add_sub_of_le hs.le
  have hmix := hdepth μ m (f m) hm hfm hs
  have hmix' : (mixedDensity p s : ℝ) ≤ (m : ℝ) ^ (-c) :=
    Eq.ndrec (motive := fun n =>
      (mixedDensity (mixtureThresholdInformation μ (f m) : Word n → Prop) s : ℝ) ≤ (m : ℝ) ^ (-c)) hmix hlen.symm
  have hdef' : f m / (2 : ℝ) ^ t ≤ (m : ℝ) ^ (-c) := by
    change ‖f m / (2 : ℝ) ^ t‖ ≤ 1 * ‖(m : ℝ) ^ (-c)‖ at hdef
    rw [one_mul, Real.norm_of_nonneg (div_nonneg (zero_le_one.trans hfm) (by positivity)),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hdef
    exact hdef
  have hrate : mixtureCapacity μ ≤ truncatedBmsRate μ m s (f m) + (mixedDensity p s : ℝ) +
      (2 * Real.log 2) * (f m / (2 : ℝ) ^ t) := by
    simpa only [truncatedBmsRate, mixedDensity, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_ofNat, mul_div_assoc] using truncatedBmsRate_bound (s := s) (t := t) μ (f m) (zero_le_one.trans hfm)
  have hscale := mul_le_mul_of_nonneg_left hdef' (show 0 ≤ 2 * Real.log 2 by positivity)
  linarith only [hrate, hmix', hscale]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
