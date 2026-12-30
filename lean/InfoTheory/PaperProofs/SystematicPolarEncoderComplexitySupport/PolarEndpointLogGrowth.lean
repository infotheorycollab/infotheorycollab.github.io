import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarMixedTail
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Logarithmic endpoint drift for an interior BMS law and its descendants. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- An interior channel law has positive overlap strictly below one. -/
abbrev InteriorBms := {μ : ProbabilityMeasure OverlapLabel // mixtureOverlap μ ∈ Set.Ioo (0 : ℝ) 1}

theorem interiorBms_of_capacity {μ : ProbabilityMeasure OverlapLabel}
    (h : mixtureCapacity μ ∈ Set.Ioo (0 : ℝ) 1) : mixtureOverlap μ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hEnt := mixtureEntropy_complement_capacity μ
  have hZ := mixtureEntropy_overlapBounds μ
  refine ⟨by linarith only [h.2,hEnt,hZ.2], ?_⟩
  by_contra! hOne
  have he : mixtureOverlap μ = 1 := le_antisymm (mixtureOverlap_le_one μ) hOne
  rw [he, one_pow] at hZ
  linarith only [hZ.1,h.1,hEnt]

/-- Both branches remain interior, so subsequent real logarithms are valid. -/
noncomputable def interiorBms_step (U : InteriorBms) (b : Bool) : InteriorBms := by
  cases b
  · refine ⟨minusOverlapMixture U.val, ?_, ?_⟩
    · exact U.property.1.trans_le (mixtureOverlap_le_minus U.val)
    · apply (mixtureOverlap_minus_bounds U.val).2.trans_lt
      nlinarith only [sq_pos_of_pos (sub_pos.mpr U.property.2)]
  · refine ⟨plusOverlapMixture U.val, ?_, ?_⟩
    · rw [mixtureOverlap_plus_sq]
      exact sq_pos_of_pos U.property.1
    · rw [mixtureOverlap_plus_sq]
      have hProd := mul_pos U.property.1 (sub_pos.mpr U.property.2)
      linarith only [U.property.2, show mixtureOverlap U.val - mixtureOverlap U.val ^ 2 > 0 by
        nlinarith only [hProd]]

theorem interiorBms_capacity_pos (U : InteriorBms) : 0 < mixtureCapacity U.val := by
  linarith only [U.property.2, (mixtureEntropy_overlapBounds U.val).2,
    mixtureEntropy_complement_capacity U.val]

noncomputable def overlapLogDepth (U : InteriorBms) : ℝ := -Real.logb 2 (mixtureOverlap U.val)

noncomputable def capacityLogDepth (U : InteriorBms) : ℝ := -Real.logb 2 (2 * mixtureCapacity U.val)

/-- The favorable overlap branch doubles its log depth, while the other
    loses at most one unit. -/
theorem overlapLogDepth_step (U : InteriorBms) (b : Bool) :
    (if b then (2 : ℝ) else 1) * overlapLogDepth U - 1 ≤ overlapLogDepth (interiorBms_step U b) := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, one_mul, overlapLogDepth]
    change _ ≤ -Real.logb 2 (mixtureOverlap (minusOverlapMixture U.val))
    have h := (mixtureOverlap_minus_bounds U.val).2.trans (sub_le_self _ (sq_nonneg _))
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (U.property.1.trans_le (mixtureOverlap_le_minus U.val)) h
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) U.property.1.ne', Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
    linarith only [hlog]
  · simp only [ite_true, overlapLogDepth]
    change _ ≤ -Real.logb 2 (mixtureOverlap (plusOverlapMixture U.val))
    rw [mixtureOverlap_plus_sq, Real.logb_pow]
    push_cast
    linarith

/-- The favorable capacity branch at least doubles its log depth, while
    the other loses at most one unit. -/
theorem capacityLogDepth_step (U : InteriorBms) (b : Bool) :
    (if b then (1 : ℝ) else 2) * capacityLogDepth U - 1 ≤ capacityLogDepth (interiorBms_step U b) := by
  have hI := interiorBms_capacity_pos U
  have hDec := bms_quadratic_capacity_decay U.val
  cases b
  · simp only [Bool.false_eq_true, ite_false, capacityLogDepth]
    change _ ≤ -Real.logb 2 (2 * mixtureCapacity (minusOverlapMixture U.val))
    have hp : 0 < 2 * mixtureCapacity (minusOverlapMixture U.val) :=
      mul_pos (by norm_num) (interiorBms_capacity_pos (interiorBms_step U false))
    have h : 2 * mixtureCapacity (minusOverlapMixture U.val) ≤ (2 * mixtureCapacity U.val) ^ 2 := by
      nlinarith only [hDec.2.1.trans hDec.2.2.1]
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) hp h
    rw [Real.logb_pow] at hl
    push_cast at hl
    linarith only [hl]
  · simp only [ite_true, one_mul, capacityLogDepth]
    change _ ≤ -Real.logb 2 (2 * mixtureCapacity (plusOverlapMixture U.val))
    have hp : 0 < 2 * mixtureCapacity (plusOverlapMixture U.val) :=
      mul_pos (by norm_num) (interiorBms_capacity_pos (interiorBms_step U true))
    have h : 2 * mixtureCapacity (plusOverlapMixture U.val) ≤ 2 * (2 * mixtureCapacity U.val) := by
      linarith only [hDec.1]
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) hp h
    have hLogMul : Real.logb 2 (2 * (2 * mixtureCapacity U.val)) =
        1 + Real.logb 2 (2 * mixtureCapacity U.val) := by
      rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0)
        (mul_ne_zero (by norm_num) hI.ne'), Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    rw [hLogMul] at hl
    linarith only [hl]

/-- If the current overlap has sufficient log depth, all completions satisfy
    the printed strict information threshold. -/
theorem overlapLogDepth_all_completions_good (U : InteriorBms) {t : ℕ} {f : ℝ}
    (h : (t : ℝ) + f < overlapLogDepth U) (w : Word t) :
    mixtureThresholdInformation U.val f w := by
  let Z := mixtureOverlap U.val
  have hLn : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hStart : Z < Real.exp (-(t + f) * Real.log 2) := by
    apply (Real.log_lt_log_iff U.property.1 (Real.exp_pos _)).mp
    rw [Real.log_exp]
    have hh : (t : ℝ) + f < -Real.log Z / Real.log 2 := by
      simpa only [overlapLogDepth, Real.logb, neg_div, Z] using h
    linarith only [(lt_div_iff₀ hLn).mp hh]
  have hPlus (a : ProbabilityMeasure OverlapLabel) :
      mixtureOverlap (plusOverlapMixture a) ≤ 2 * mixtureOverlap a := by
    rw [mixtureOverlap_plus_sq]
    nlinarith only [mixtureOverlap_nonneg a,
      mul_nonneg (mixtureOverlap_nonneg a) (sub_nonneg.mpr (mixtureOverlap_le_one a))]
  have hGrow := syntheticPrefix_growth_upper minusOverlapMixture plusOverlapMixture mixtureOverlap
    (by norm_num : (0 : ℝ) ≤ 2)
    (fun a => (mixtureOverlap_minus_bounds a).2.trans (sub_le_self _ (sq_nonneg _)))
    hPlus U.val (List.ofFn w)
  change mixtureOverlap (mixturePath U.val w) < Real.exp (-f * Real.log 2)
  have hTail : mixtureOverlap (mixturePath U.val w) ≤ (2 : ℝ) ^ t * Z := by
    simpa only [mixturePath, List.length_ofFn, Z] using hGrow
  refine hTail.trans_lt ((mul_lt_mul_of_pos_left hStart (by positivity : (0 : ℝ) < 2 ^ t)).trans_eq ?_)
  have hPow : (2 : ℝ) ^ t = Real.exp ((t : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hPow, ← Real.exp_add]
  congr 1
  ring

/-- A capacity log depth of at least the suffix length already forces the
    last overlap to be at least one half for every continuation. -/
theorem capacityLogDepth_all_completions_bad (U : InteriorBms) {t : ℕ} {f : ℝ}
    (hf : 1 ≤ f) (h : (t : ℝ) ≤ capacityLogDepth U) (w : Word t) :
    ¬mixtureThresholdInformation U.val f w := by
  let c := mixtureCapacity U.val
  have hLn : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hStart : 2 * c ≤ Real.exp (-(t : ℝ) * Real.log 2) := by
    apply (Real.log_le_log_iff (mul_pos (by norm_num) (interiorBms_capacity_pos U)) (Real.exp_pos _)).mp
    rw [Real.log_exp]
    have hh : (t : ℝ) ≤ -Real.log (2 * c) / Real.log 2 := by
      simpa only [capacityLogDepth, Real.logb, neg_div, c] using h
    linarith only [(le_div_iff₀ hLn).mp hh]
  have hDef : 1 - mixtureOverlap U.val ≤ c := by
    linarith only [(mixtureEntropy_overlapBounds U.val).2, mixtureEntropy_complement_capacity U.val]
  have hGrow := syntheticPrefix_growth_upper minusOverlapMixture plusOverlapMixture
    (fun a => 1 - mixtureOverlap a) (by norm_num : (0 : ℝ) ≤ 2)
    (fun a => by linarith only [mixtureOverlap_le_minus a, mixtureOverlap_le_one a])
    (fun a => by rw [mixtureOverlap_plus_sq]; nlinarith only [sq_nonneg (1 - mixtureOverlap a)])
    U.val (List.ofFn w)
  have hTail : 1 - mixtureOverlap (mixturePath U.val w) ≤ (2 : ℝ) ^ t * (1 - mixtureOverlap U.val) := by
    simpa only [mixturePath, List.length_ofFn] using hGrow
  have hHalf : (2 : ℝ) ^ t * c ≤ 1 / 2 := by
    have hEq : (2 : ℝ) ^ t * Real.exp (-(t : ℝ) * Real.log 2) = 1 := by
      have hPow : (2 : ℝ) ^ t = Real.exp ((t : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [hPow, ← Real.exp_add]
      have hz : (t : ℝ) * Real.log 2 + -(t : ℝ) * Real.log 2 = 0 := by ring
      rw [hz, Real.exp_zero]
    have h := mul_le_mul_of_nonneg_left hStart (show 0 ≤ (2 : ℝ) ^ t by positivity)
    rw [hEq] at h
    linarith only [h, show (2 : ℝ) ^ t * (2 * c) = 2 * (2 ^ t * c) by ring]
  have hτ : Real.exp (-f * Real.log 2) ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr
        (by linarith only [mul_le_mul_of_nonneg_right hf hLn.le])
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  change ¬mixtureOverlap (mixturePath U.val w) < Real.exp (-f * Real.log 2)
  rw [not_lt]
  have hh := hTail.trans ((mul_le_mul_of_nonneg_left hDef (by positivity)).trans hHalf)
  linarith only [hh,hτ]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
