import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarMinusAmplification
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarMixedTail
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedRate

/-! Necessary prefix weight conditions for the lower half of the sharp law. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem mixturePath_allMinus_iterate (μ : ProbabilityMeasure OverlapLabel) (t : ℕ) :
    mixturePath μ (fun _ : Fin t => false) = minusOverlapMixture^[t] μ := by
  induction t generalizing μ with
  | zero => simp [mixturePath, syntheticPrefix]
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    unfold mixturePath at ih ⊢
    rw [List.ofFn_const, List.replicate_succ, syntheticPrefix, ← List.ofFn_const, ih]

private theorem mixturePrefix_word_overlap_bounds {s : ℕ} (μ : ProbabilityMeasure OverlapLabel)
    (w : Word s) :
    (mixtureOverlap μ) ^ (2 ^ (List.ofFn w).count true : ℕ) ≤ mixtureOverlap (mixturePath μ w) ∧
    (1 - mixtureOverlap μ) ^ (2 ^ (List.ofFn w).count false : ℕ) ≤ 1 - mixtureOverlap (mixturePath μ w) :=
  bhattacharyya_path_bounds minusOverlapMixture plusOverlapMixture mixtureOverlap
    (fun U => ⟨mixtureOverlap_nonneg U, mixtureOverlap_le_one U⟩)
    mixtureOverlap_plus_sq mixtureOverlap_le_minus (fun U => (mixtureOverlap_minus_bounds U).2)
    μ (List.ofFn w)

/-- A Rate-1 prefix below threshold has enough plus steps to offset growth
    along its all-minus descendant. The stronger exponential growth bound
    holds along the whole path below overlap one half. -/
theorem mixtureRateOne_prefix_weight_necessary {s t : ℕ}
    (μ : ProbabilityMeasure OverlapLabel) {f : ℝ} (hf : 1 ≤ f)
    (hRoot : 0 < mixtureOverlap μ) (w : Word s)
    (hGood : goodPrefix (t := t) (mixtureThresholdInformation μ f) w) :
    f * Real.log 2 + (t : ℝ) * Real.log (5 / 4) <
      ((2 ^ (List.ofFn w).count true : ℕ) : ℝ) * (-Real.log (mixtureOverlap μ)) := by
  let Z := mixtureOverlap μ
  let U := mixturePath μ w
  let leaf := minusOverlapMixture^[t] U
  have hLeaf := hGood (fun _ : Fin t => false)
  change mixtureOverlap (mixturePath μ (joinWords s t (w, fun _ => false))) <
    Real.exp (-f * Real.log 2) at hLeaf
  rw [mixturePath_join, mixturePath_allMinus_iterate] at hLeaf
  change mixtureOverlap leaf < Real.exp (-f * Real.log 2) at hLeaf
  have hhalf : Real.exp (-f * Real.log 2) ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr
        (by
          have hProd := mul_le_mul_of_nonneg_right hf (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
          linarith only [hProd])
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hg := mixtureOverlap_allMinus_growth U t (hLeaf.le.trans hhalf)
  have hRootPath : Z ^ (2 ^ (List.ofFn w).count true : ℕ) ≤ mixtureOverlap U :=
    (mixturePrefix_word_overlap_bounds μ w).1
  have hleft : (5 / 4 : ℝ) ^ t * Z ^ (2 ^ (List.ofFn w).count true : ℕ) <
      Real.exp (-f * Real.log 2) :=
    ((mul_le_mul_of_nonneg_left hRootPath (by positivity)).trans hg).trans_lt hLeaf
  have hZ : 0 < Z := hRoot
  have hLog := Real.log_lt_log (by positivity) hleft
  rw [Real.log_mul (by positivity : ((5 / 4 : ℝ) ^ t) ≠ 0) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_exp] at hLog
  change _ < _ * (-Real.log Z)
  linarith only [hLog]

/-- A Rate-0 prefix has enough minus steps to keep its all-plus leaf above
    threshold. This is expressed directly in natural logarithms. -/
theorem mixtureRateZero_prefix_weight_necessary {s t : ℕ}
    (μ : ProbabilityMeasure OverlapLabel) {f : ℝ} (hf : 0 < f)
    (hRoot : mixtureOverlap μ < 1) (w : Word s)
    (hBad : goodPrefix (t := t) (fun v => ¬mixtureThresholdInformation μ f v) w) :
    (t : ℝ) * Real.log 2 - Real.log f - Real.log (Real.log 2) ≤
      ((2 ^ (List.ofFn w).count false : ℕ) : ℝ) * (-Real.log (1 - mixtureOverlap μ)) := by
  let Z := mixtureOverlap μ
  let U := mixturePath μ w
  have hLeaf := hBad (fun _ : Fin t => true)
  change ¬mixtureOverlap (mixturePath μ (joinWords s t (w, fun _ => true))) <
    Real.exp (-f * Real.log 2) at hLeaf
  rw [mixturePath_join, not_lt] at hLeaf
  have hPlus : mixtureOverlap (mixturePath U (fun _ : Fin t => true)) =
      mixtureOverlap U ^ (2 ^ t : ℕ) := by
    unfold mixturePath
    rw [List.ofFn_const, mixtureOverlap_allPlus]
  rw [hPlus] at hLeaf
  have hDef := deficit_le_of_allPlus_bad hLeaf ⟨mixtureOverlap_nonneg U, mixtureOverlap_le_one U⟩
  have hRootPath : (1 - Z) ^ (2 ^ (List.ofFn w).count false : ℕ) ≤ 1 - mixtureOverlap U :=
    (mixturePrefix_word_overlap_bounds μ w).2
  have hZ : 0 < 1 - Z := sub_pos.mpr hRoot
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog := Real.log_le_log (by positivity) (hRootPath.trans hDef)
  rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
    Real.log_mul hln.ne' hf.ne', Real.log_pow] at hLog
  change _ ≤ _ * (-Real.log (1 - Z))
  linarith only [hLog]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
