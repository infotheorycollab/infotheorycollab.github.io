import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.EqualMarginTrial
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolEntropyCurvature
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowOutputEntropy

/-! The universal average-power threshold puts every optimal receive margin beyond 3/2. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set

private theorem fourSymbol_price_log_identity {r : ℝ} (hr : r ∈ Ioo (-1) 1) :
    log (cosh (logOdds r)) + logOdds r = -log (1 - r) := by
  have h := log_twoReferenceMass (logOdds r) (true, false)
  rw [twoReferenceMass_logOdds hr.1 hr.2] at h
  simp only [twoSignProduct, outputSign, Bool.false_eq_true, if_true, if_false, mul_neg, mul_one, neg_mul] at h
  rw [show (4 : ℝ) * ((1 + -r) / 4) = 1 - r by ring] at h
  linarith only [h]

/-- At the manuscript threshold, the reference is within the certified odds
window and all optimal input points have two receive margins larger than 3/2. -/
theorem fourSymbol_localization {a₁ a₂ : Fin 2 → ℝ} (hd : twoRowDet a₁ a₂ ≠ 0)
    {P price : ℝ} (hP : 12 * inverseGramTrace a₁ a₂ ≤ P) (hp₀ : 0 ≤ price)
    (hp : GaussianPowerSupergradient ![a₁, a₂] P price)
    {μ : ProbabilityMeasure (Fin 2 → ℝ)} (hμ : μ ∈ powerFeasible 2 P)
    (hC : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P) :
    let r := twoOutputCorrelation a₁ a₂ μ
    let b := logOdds r
    |r| < (11/100 : ℝ) ∧ |b| < (12/100 : ℝ) ∧ price * P < (84/1000 : ℝ) ∧
      ∀ x ∈ μ.toMeasure.support, (3/2 : ℝ) < |rowReadout a₁ x| ∧ (3/2 : ℝ) < |rowReadout a₂ x| := by
  let T := inverseGramTrace a₁ a₂
  let C := gaussianMimoCapacity ![a₁, a₂]
  let r := twoOutputCorrelation a₁ a₂ μ
  let b := logOdds r
  have hTr := inverseGramTrace_pos hd
  have hPt : 0 < P := (mul_pos (by norm_num : (0 : ℝ) < 12) hTr).trans_le hP
  have hP' : 0 ≤ 5 * P / 6 := by positivity
  have hΔ (Q : ℝ) (hQ : 0 ≤ Q) : 2 * log 2 - C Q ≤ 2 * gaussianConditionalEntropy (sqrt (Q / T)) := by
    simpa only [C, T, gaussianConditionalEntropy, gaussianPlus_eq_normalCdf] using
      equalMargin_capacity_deficit_upper a₁ a₂ hd hQ hTr
  have h12 : 12 ≤ P / T := (le_div_iff₀ hTr).mpr hP
  have h10 : 10 ≤ (5 * P / 6) / T := by
    apply (le_div_iff₀ hTr).mpr
    linarith only [hP]
  have hAtP : 2 * log 2 - C P < 6/1000 :=
    (hΔ P hPt.le).trans_lt ((mul_le_mul_of_nonneg_left
      (antitoneOn_gaussianConditionalEntropy (sqrt_nonneg 12) (sqrt_nonneg _) (sqrt_le_sqrt h12))
      (by norm_num)).trans_lt gaussian_entropy_sqrt_twelve)
  have hAtLower : 2 * log 2 - C (5 * P / 6) < 14/1000 :=
    (hΔ (5 * P / 6) hP').trans_lt ((mul_le_mul_of_nonneg_left
      (antitoneOn_gaussianConditionalEntropy (sqrt_nonneg 10) (sqrt_nonneg _) (sqrt_le_sqrt h10))
      (by norm_num)).trans_lt gaussian_entropy_sqrt_ten)
  have hR : r ^ 2 / 2 ≤ 2 * log 2 - C P :=
    twoRow_correlation_half_square_le_deficit a₁ a₂ hPt.le hμ hC
  have hprice : price * P < 84/1000 := by
    have hh := hp (5 * P / 6) hP'
    change C (5 * P / 6) ≤ C P + price * (5 * P / 6 - P) at hh
    have hnonneg : 0 ≤ 2 * log 2 - C P := (div_nonneg (sq_nonneg r) (by norm_num)).trans hR
    nlinarith only [hh, hnonneg, hAtLower]
  have hrI : r ∈ Ioo (-1) 1 := twoOutputCorrelation_mem a₁ a₂ μ
  have hr : |r| < (11/100 : ℝ) := by
    by_contra! hn
    have hs := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 11/100) (abs_nonneg r)).mpr hn
    rw [sq_abs] at hs
    linarith only [hs, hR, hAtP]
  have habs : logOdds |r| = |b| := by
    have hz : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
    have hm := strictMonoOn_logOdds.monotoneOn
    rcases le_or_gt 0 r with h | h
    · have hb₀ : 0 ≤ b := by simpa [b, logOdds] using hm hz hrI h
      rw [abs_of_nonneg h, abs_of_nonneg hb₀]
    · have hb₀ : b ≤ 0 := by simpa [b, logOdds] using hm hrI hz h.le
      rw [abs_of_neg h, abs_of_nonpos hb₀]
      unfold b logOdds
      rw [← sub_eq_add_neg, sub_neg_eq_add]
      ring
  have hLog : log (cosh b) + |b| < (12/100 : ℝ) := by
    have hrI' : |r| ∈ Ioo (-1) 1 := ⟨by linarith only [abs_nonneg r], by linarith only [hr]⟩
    have he := fourSymbol_price_log_identity hrI'
    rw [habs, cosh_abs] at he
    have h : log (89/100 : ℝ) < log (1 - |r|) := log_lt_log (by norm_num) (by linarith only [hr])
    linarith only [h, he, four_symbol_logarithm_threshold]
  have hb : |b| < (12/100 : ℝ) := by
    have hcosh := log_nonneg (one_le_cosh b)
    linarith only [hcosh, hLog]
  refine ⟨hr, hb, hprice, ?_⟩
  intro x hx
  let u := rowReadout a₁ x
  let v := rowReadout a₂ x
  have hKKT := (twoDualPayoff_optimal a₁ a₂ hPt.le hp₀ hp hμ hC).2 x hx
  change twoDualPayoff a₁ a₂ b price x = C P - price * P - log (cosh b) at hKKT
  simp only [twoDualPayoff, twoAmplitude_eq_entropy_deficit, conditionalSignEntropy_twoRows] at hKKT
  have hq : -|b| ≤ b * reconstructionMoments a₁ a₂ x 1 := by
    refine le_trans ?_ (neg_abs_le _)
    apply neg_le_neg
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg b) (abs_twoRowCorrelation_le a₁ a₂ x)
  have hpow := mul_nonneg hp₀ (show 0 ≤ inputPower x from Finset.sum_nonneg fun i _ => sq_nonneg (x i))
  have hsum : gaussianConditionalEntropy |u| + gaussianConditionalEntropy |v| < (21/100 : ℝ) := by
    rw [gaussianConditionalEntropy_abs, gaussianConditionalEntropy_abs]
    change binEntropy (gaussianPlus (rowReadout a₁ x)) + binEntropy (gaussianPlus (rowReadout a₂ x)) < _
    linarith only [hKKT, hq, hpow, hAtP, hprice, hLog]
  have hm {s : ℝ} (hs : gaussianConditionalEntropy |s| < (21/100 : ℝ)) : (3/2 : ℝ) < |s| := by
    by_contra! hn
    have h := antitoneOn_gaussianConditionalEntropy (abs_nonneg s) (by norm_num : (3/2 : ℝ) ∈ Ici 0) hn
    have hL : (22/100 : ℝ) < gaussianConditionalEntropy (3/2) := gaussian_entropy_gt_four_symbol_threshold
    linarith only [hs, h, hL]
  exact ⟨hm (by linarith only [hsum, gaussianConditionalEntropy_nonneg |v|]),
    hm (by linarith only [hsum, gaussianConditionalEntropy_nonneg |u|])⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let axioms ← Lean.collectAxioms ``fourSymbol_localization
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "the four-symbol localization proof depends on disallowed axioms: {extra}"
