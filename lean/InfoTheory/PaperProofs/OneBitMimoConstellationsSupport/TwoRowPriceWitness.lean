import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCorrelation

/-! The scalar entropy argument for a strictly positive supporting power price. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open ProbabilityTheory Real Set
open scoped BigOperators

variable {n : ℕ}

private theorem negMulLog_merge_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    negMulLog (u + v) ≤ negMulLog u + negMulLog v := by
  have hsum := add_pos hu hv
  have h₁ := (log_le_log_iff hu hsum).mpr (le_add_of_nonneg_right hv.le)
  have h₂ := (log_le_log_iff hv hsum).mpr (le_add_of_nonneg_left hu.le)
  unfold negMulLog
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hu.le, mul_le_mul_of_nonneg_left h₂ hv.le]

/-- Entropy decreases when a pair of Gaussian output signs is mapped to its product. -/
theorem signProduct_entropy_le (a₁ a₂ x : Fin n → ℝ) :
    binEntropy ((1 + reconstructionMoments a₁ a₂ x 1) / 2) ≤ conditionalSignEntropy ![a₁, a₂] x := by
  let u := gaussianPlus (rowReadout a₁ x)
  let v := gaussianPlus (rowReadout a₂ x)
  have hplus (t : ℝ) : 0 < gaussianPlus t := by
    rw [gaussianPlus_eq_normalCdf]
    exact InfoTheory.PaperProofs.OpticalIntensityPeakPlateau.normalCdf_pos t
  have hminus (t : ℝ) : 0 < 1 - gaussianPlus t := by rw [← gaussianPlus_neg]; exact hplus _
  have hsame := negMulLog_merge_le (mul_pos (hplus (rowReadout a₁ x)) (hplus (rowReadout a₂ x)))
    (mul_pos (hminus (rowReadout a₁ x)) (hminus (rowReadout a₂ x)))
  have hdiff := negMulLog_merge_le (mul_pos (hplus (rowReadout a₁ x)) (hminus (rowReadout a₂ x)))
    (mul_pos (hminus (rowReadout a₁ x)) (hplus (rowReadout a₂ x)))
  change negMulLog (u * v + (1 - u) * (1 - v)) ≤ _ at hsame
  change negMulLog (u * (1 - v) + (1 - u) * v) ≤ _ at hdiff
  rw [conditionalSignEntropy_twoRows, twoRowCorrelation_eq]
  change binEntropy ((1 + (2 * u - 1) * (2 * v - 1)) / 2) ≤ binEntropy u + binEntropy v
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [show (1 + (2 * u - 1) * (2 * v - 1)) / 2 = u * v + (1 - u) * (1 - v) by ring,
    show 1 - (u * v + (1 - u) * (1 - v)) = u * (1 - v) + (1 - u) * v by ring]
  calc
    _ ≤ (negMulLog (u * v) + negMulLog ((1 - u) * (1 - v))) +
        (negMulLog (u * (1 - v)) + negMulLog ((1 - u) * v)) := add_le_add hsame hdiff
    _ = _ := by simp only [negMulLog_mul]; ring

/-- The binary entropy estimate in the manuscript's price lower bound. -/
theorem signCorrelation_entropy_lower {q : ℝ} (hq₀ : -1 < q) (hq₁ : q < 1) :
    (1 - q) * (logOdds q + 1 / 2) ≤ binEntropy ((1 + q) / 2) := by
  have hp : 0 < (1 + q) / 2 := by linarith only [hq₀]
  have hm : 0 < (1 - q) / 2 := by linarith only [hq₁]
  have hlog := log_le_sub_one_of_pos hp
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1 - (1 + q) / 2 = (1 - q) / 2 by ring]
  unfold logOdds negMulLog
  rw [log_div (by linarith only [hq₀] : 1 + q ≠ 0) (by norm_num)] at hlog ⊢
  rw [log_div (by linarith only [hq₁] : 1 - q ≠ 0) (by norm_num)]
  nlinarith only [hlog]

/-- The low-power witness and the high-amplitude test point force the printed price bound. -/
theorem twoDualPayoff_price_lower_of_points (a₁ a₂ x w : Fin n → ℝ) {b price M δ : ℝ}
    (hb : 0 ≤ b) (hprice : 0 ≤ price) (hw : 0 < inputPower w)
    (hmax : twoDualPayoff a₁ a₂ b price x = M)
    (hbound : twoDualPayoff a₁ a₂ b price w ≤ M)
    (hδ : 4 * δ ≤ 1 - reconstructionMoments a₁ a₂ x 1)
    (hqx : -1 < reconstructionMoments a₁ a₂ x 1)
    (hqx₁ : reconstructionMoments a₁ a₂ x 1 < 1)
    (hodds : b - 1 / 4 ≤ logOdds (reconstructionMoments a₁ a₂ x 1))
    (hamplitude : 2 * log 2 - δ / 2 ≤ twoAmplitude a₁ a₂ w) :
    δ / (2 * inputPower w) ≤ price := by
  let q := reconstructionMoments a₁ a₂ x 1
  have hxentropy := (signCorrelation_entropy_lower hqx hqx₁).trans (signProduct_entropy_le a₁ a₂ x)
  have hcomparison := mul_le_mul_of_nonneg_left
    (show b + 1 / 4 ≤ logOdds q + 1 / 2 by linarith only [hodds])
    (show 0 ≤ 1 - q by exact sub_nonneg.mpr hqx₁.le)
  have hxpower : 0 ≤ inputPower x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hq₁ := (abs_le.mp (abs_twoRowCorrelation_le a₁ a₂ w)).2
  rw [twoDualPayoff, twoAmplitude_eq_entropy_deficit] at hmax
  rw [twoDualPayoff] at hbound
  apply (div_le_iff₀ (mul_pos (by norm_num) hw)).mpr
  nlinarith only [hxentropy, hcomparison, hmax, hbound, hδ, hamplitude,
    mul_nonneg hprice hxpower, mul_le_mul_of_nonneg_left hq₁ hb]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``signProduct_entropy_le, ``signCorrelation_entropy_lower,
      ``twoDualPayoff_price_lower_of_points] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
