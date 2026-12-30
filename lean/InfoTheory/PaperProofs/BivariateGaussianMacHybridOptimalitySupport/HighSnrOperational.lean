import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridRateTests
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HighSnrConsequences
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.OperationalConverse
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.OperationalPowerConvexity
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.OperationalUnits

/-! Exact matched-bandwidth Gaussian MAC distortion in the hybrid regime. -/

noncomputable section

open Filter

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

theorem mac_exact_highSnr
    (hCorrelation : GaussianTensorizedMaximalCorrelation.{0})
    (hCoding : GaussianHybridCodingAchievable)
    (hTimeSharing : GaussianMacPowerTimeSharing)
    {ρ p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hp : hybridThreshold ρ ≤ p) :
    macOptimalDistortion ρ p = Φ ρ p := by
  apply mac_exact_highSnr_of_rate_tests hρ hρ₁ hCoding
    (macOptimalDistortion_convex hTimeSharing hρ hρ₁) _ _ _ p hp
  · intro q hq
    have hPositive := (hybridThreshold_pos hρ hρ₁).trans_le hq
    rw [← (outer_value_high hρ hρ₁ hPositive.le hq).2]
    exact macOperational_converse hCorrelation hρ hρ₁ hPositive.le
  · intro q hq hh
    obtain ⟨h₁, hs₁⟩ := optimalHybrid_role_rate_tests hρ hρ₁ hq hh
    obtain ⟨h₂, hs₂⟩ := optimalHybrid_swapped_rate_tests hρ hρ₁ hq hh
    exact ⟨h₁, hs₁, h₂, hs₂⟩
  · intro η q hη hSlack
    exact repairHybrid_rate_tests hρ hρ₁ hη hSlack

/-- The high-SNR threshold can be written without a square root. -/
theorem hybridThreshold_iff_polynomial {ρ p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    hybridThreshold ρ ≤ p ↔ 4 ≤ (1 + ρ) ^ 2 * (1 - ρ) * (1 + 2 * p) := by
  have hDen : 0 < (1 + ρ) ^ 2 * (1 - ρ) :=
    mul_pos (by positivity) (sub_pos.mpr hρ₁)
  unfold hybridThreshold a b
  rw [sub_le_iff_le_add, div_le_iff₀ hDen]
  constructor <;> intro h <;> nlinarith only [h]

/-- The exact formula with source variance `σsq` and channel noise variance `N`. -/
theorem mac_exact_highSnr_original_units
    (hCorrelation : GaussianTensorizedMaximalCorrelation.{0})
    (hCoding : GaussianHybridCodingAchievable)
    (hTimeSharing : GaussianMacPowerTimeSharing)
    {σsq N ρ P : ℝ} (hσ : 0 < σsq) (hN : 0 < N) (hP : 0 ≤ P)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hp : 4 ≤ (1 + ρ) ^ 2 * (1 - ρ) * (1 + 2 * (P / N))) :
    macScaledOptimalDistortion (Real.sqrt σsq) (Real.sqrt N) ρ P = σsq * Φ ρ (P / N) := by
  rw [macScaledOptimalDistortion_eq (Real.sqrt_pos.mpr hσ) (Real.sqrt_pos.mpr hN) hρ.le hρ₁.le hP,
    Real.sq_sqrt hσ.le, Real.sq_sqrt hN.le,
    mac_exact_highSnr hCorrelation hCoding hTimeSharing hρ hρ₁ ((hybridThreshold_iff_polynomial hρ hρ₁).mpr hp)]

theorem mac_highSnr_benchmark_and_expansion
    (hCorrelation : GaussianTensorizedMaximalCorrelation.{0})
    (hCoding : GaussianHybridCodingAchievable)
    (hTimeSharing : GaussianMacPowerTimeSharing) :
    macOptimalDistortion (1 / 2) 5 = 1 / Real.sqrt 22 + 1 / 132 ∧
    ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 →
      (∀ {p : ℝ}, hybridThreshold ρ ≤ p →
        macOptimalDistortion ρ p =
          Real.sqrt ((1 - ρ) / (2 * p)) / Real.sqrt (1 + 1 / (2 * p)) +
            ρ * (1 - ρ) / (2 * (1 + ρ) * (1 + 2 * p))) ∧
      (fun p : ℝ => macOptimalDistortion ρ p -
        (leadingCoefficient ρ / Real.sqrt p + secondCoefficient ρ / p))
        =O[atTop] (fun p : ℝ => p ^ (-(3 / 2) : ℝ)) :=
  mac_highSnr_consequences (mac_exact_highSnr hCorrelation hCoding hTimeSharing)

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
