import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedRate
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MixturePolarTail
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarMixedTail

/-! The finite BMS rate-loss bound for the truncated-prefix polar subcode. -/

open scoped BigOperators
open MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem mixtureCapacity_prefix_average (μ : ProbabilityMeasure OverlapLabel) (s : ℕ) :
    ∑ w : Word s, mixtureCapacity (mixturePath μ w) = (2 : ℝ) ^ s * mixtureCapacity μ := by
  have hc (U : ProbabilityMeasure OverlapLabel) :
      mixtureCapacity (minusOverlapMixture U) + mixtureCapacity (plusOverlapMixture U) =
        2 * mixtureCapacity U := by
    rw [← plusMixtureCapacity_eq]
    exact mixtureCapacity_child_conservation U
  have hupper := polarPotential_sum_le minusOverlapMixture plusOverlapMixture mixtureCapacity
    (by norm_num : 0 ≤ (1 : ℝ)) (fun U => by simpa using (hc U).le) s μ
  have hlower := polarPotential_sum_le minusOverlapMixture plusOverlapMixture (fun U => -mixtureCapacity U)
    (by norm_num : 0 ≤ (1 : ℝ)) (fun U => by nlinarith only [hc U]) s μ
  exact le_antisymm (by simpa [mixturePath] using hupper)
    (by simpa [mixturePath, Finset.sum_neg_distrib] using hlower)

theorem mixtureCapacity_le_twice_overlapDeficit (μ : ProbabilityMeasure OverlapLabel) :
    mixtureCapacity μ ≤ 2 * (1 - mixtureOverlap μ) := by
  nlinarith only [(mixtureEntropy_overlapBounds μ).1, mixtureEntropy_complement_capacity μ,
    sq_nonneg (1 - mixtureOverlap μ)]

/-- The all-plus completion bounds the capacity of every Rate-0 prefix. -/
theorem mixtureCapacity_badPrefix_le {s t : ℕ} (μ : ProbabilityMeasure OverlapLabel) (f : ℝ)
    (w : Word s) (hbad : ∀ u : Word t, ¬mixtureThresholdInformation μ f (joinWords s t (w, u))) :
    mixtureCapacity (mixturePath μ w) ≤ 2 * Real.log 2 * f / (2 : ℝ) ^ t := by
  let U := mixturePath μ w
  have hb := hbad (fun _ => true)
  change ¬mixtureOverlap (mixturePath μ (joinWords s t (w, fun _ => true))) < Real.exp (-f * Real.log 2) at hb
  rw [mixturePath_join, not_lt] at hb
  have hplus : mixtureOverlap (mixturePath U (fun _ : Fin t => true)) =
      mixtureOverlap U ^ (2 ^ t : ℕ) := by
    unfold mixturePath
    rw [List.ofFn_const, mixtureOverlap_allPlus]
  rw [hplus] at hb
  have hdef := deficit_le_of_allPlus_bad hb ⟨mixtureOverlap_nonneg U, mixtureOverlap_le_one U⟩
  calc
    _ ≤ 2 * (1 - mixtureOverlap U) := mixtureCapacity_le_twice_overlapDeficit U
    _ ≤ 2 * (Real.log 2 * f / (2 : ℝ) ^ t) := mul_le_mul_of_nonneg_left hdef (by norm_num)
    _ = _ := by ring

/-- A finite form of the rate bound in Theorem 3(b). The depth estimate is used
separately to make the mixed fraction and the last term small. -/
theorem truncatedBmsRate_bound {s t : ℕ} (μ : ProbabilityMeasure OverlapLabel) (f : ℝ) (hf : 0 ≤ f) :
    let p : Word (s + t) → Prop := mixtureThresholdInformation μ f
    letI := Classical.decPred (goodPrefix p)
    mixtureCapacity μ ≤ ((Finset.univ.filter (goodPrefix p)).card : ℝ) / 2 ^ s +
      (mixedCount p s : ℝ) / 2 ^ s + 2 * Real.log 2 * f / (2 : ℝ) ^ t := by
  classical
  exact truncatedRate_bound (s := s) (t := t) (mixtureThresholdInformation μ f)
    (fun w => mixtureCapacity (mixturePath μ w)) (mixtureCapacity μ) _
    (by positivity) (mixtureCapacity_prefix_average μ s)
    (fun w => by linarith only [(mixtureEntropy_mem (mixturePath μ w)).1,
      mixtureEntropy_complement_capacity (mixturePath μ w)])
    (mixtureCapacity_badPrefix_le μ f)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
