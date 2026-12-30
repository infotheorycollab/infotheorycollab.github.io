import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCorrelation
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowWeakDual

/-! A common compact maximization domain for every price in the manuscript box. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

variable {n : ℕ}

private theorem gaussianPlus_half : gaussianPlus 0 = (2 : ℝ)⁻¹ := by
  have h := gaussianPlus_neg 0
  rw [neg_zero] at h
  linarith only [h]

private theorem twoAmplitude_zero (a₁ a₂ : Fin n → ℝ) : twoAmplitude a₁ a₂ 0 = 0 := by
  simp [twoAmplitude, gaussianDivergence, rowReadout, gaussianPlus_half, binEntropy_two_inv]

private theorem twoCorrelation_zero (a₁ a₂ : Fin n → ℝ) :
    reconstructionMoments a₁ a₂ 0 1 = 0 := by
  norm_num [reconstructionMoments, rowReadout, gaussianPlus_half]

private theorem twoAmplitude_le (a₁ a₂ x : Fin n → ℝ) :
    twoAmplitude a₁ a₂ x ≤ 2 * log 2 := by
  have h (t : ℝ) : 0 ≤ binEntropy (gaussianPlus t) :=
    binEntropy_nonneg (cdf_nonneg _ _) (cdf_le_one _ _)
  unfold twoAmplitude gaussianDivergence
  linarith only [h (-rowReadout a₁ x), h (-rowReadout a₂ x)]

theorem continuous_twoDualPayoff (a₁ a₂ : Fin n → ℝ) (b price : ℝ) :
    Continuous (twoDualPayoff a₁ a₂ b price) := by
  have hplus : Continuous gaussianPlus := by
    rw [show gaussianPlus = _ from funext gaussianPlus_eq_normalCdf]
    exact continuous_iff_continuousAt.mpr fun t =>
      (InfoTheory.PaperProofs.OpticalIntensityPeakPlateau.hasDerivAt_normalCdf t).continuousAt
  have hrow (a : Fin n → ℝ) : Continuous (rowReadout a) := by unfold rowReadout; fun_prop
  have hdiv : Continuous gaussianDivergence := by
    unfold gaussianDivergence
    exact continuous_const.sub (binEntropy_continuous.comp (hplus.comp continuous_neg))
  have hA : Continuous (twoAmplitude a₁ a₂) := (hdiv.comp (hrow a₁)).add (hdiv.comp (hrow a₂))
  have hp : Continuous (inputPower (n := n)) := by unfold inputPower; fun_prop
  exact (hA.sub (continuous_const.mul (continuous_twoRowCorrelation a₁ a₂))).sub (continuous_const.mul hp)

private theorem twoDualPayoff_zero (a₁ a₂ : Fin n → ℝ) (b price : ℝ) :
    twoDualPayoff a₁ a₂ b price 0 = 0 := by
  simp [twoDualPayoff, twoAmplitude_zero, twoCorrelation_zero, inputPower]

private theorem twoDualPayoff_le (a₁ a₂ x : Fin n → ℝ) {b B price ell : ℝ}
    (hb₀ : 0 ≤ b) (hb : b ≤ B) (hp : ell ≤ price) :
    twoDualPayoff a₁ a₂ b price x ≤ 2 * log 2 + B - ell * inputPower x := by
  have hq := (abs_le.mp (abs_twoRowCorrelation_le a₁ a₂ x)).1
  have hinput : 0 ≤ inputPower x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  unfold twoDualPayoff
  nlinarith only [twoAmplitude_le a₁ a₂ x, hb, mul_le_mul_of_nonneg_left hq hb₀,
    mul_le_mul_of_nonneg_right hp hinput]

/-- The printed common power sublevel contains every maximizer in the parameter box. -/
theorem twoDualPayoff_compact_max (a₁ a₂ : Fin n → ℝ) {b B price ell : ℝ}
    (hb₀ : 0 ≤ b) (hb : b ≤ B) (hell : 0 < ell) (hp : ell ≤ price) :
    let cutoff := (2 * log 2 + B) / ell
    let F := twoDualPayoff a₁ a₂ b price
    (∃ x, inputPower x ≤ cutoff ∧ ∀ z, F z ≤ F x) ∧
      (∀ x, (∀ z, F z ≤ F x) → inputPower x ≤ cutoff) := by
  let cutoff := (2 * log 2 + B) / ell
  have hcutoff : 0 ≤ cutoff := div_nonneg (by linarith [log_pos (by norm_num : (1 : ℝ) < 2)]) hell.le
  have hz : (0 : Fin n → ℝ) ∈ {x | inputPower x ≤ cutoff} := by
    simpa [inputPower] using hcutoff
  obtain ⟨x, hx, hmax⟩ := (isCompact_power_sublevel (n := n) cutoff).exists_isMaxOn
    ⟨0, hz⟩ (continuous_twoDualPayoff a₁ a₂ b price).continuousOn
  have hxval : twoDualPayoff a₁ a₂ b price 0 ≤ twoDualPayoff a₁ a₂ b price x := hmax hz
  rw [twoDualPayoff_zero] at hxval
  have hout (z : Fin n → ℝ) (hz : cutoff < inputPower z) :
      twoDualPayoff a₁ a₂ b price z < 0 := by
    have hcut := (div_lt_iff₀ hell).mp hz
    linarith only [hcut, twoDualPayoff_le a₁ a₂ z hb₀ hb hp]
  change (∃ x, inputPower x ≤ cutoff ∧ ∀ z, twoDualPayoff a₁ a₂ b price z ≤ _) ∧ _
  constructor
  · refine ⟨x, hx, fun z => ?_⟩
    by_cases hz : inputPower z ≤ cutoff
    · exact hmax hz
    · exact (hout z (lt_of_not_ge hz)).le.trans hxval
  · intro x h
    by_contra! hx
    have hz := h 0
    rw [twoDualPayoff_zero] at hz
    exact (hout x hx).not_ge hz

private theorem gaussianMimoCapacity_zero_nonneg (H : Fin 2 → Fin n → ℝ) :
    0 ≤ gaussianMimoCapacity H 0 := by
  let μ : ProbabilityMeasure (Fin n → ℝ) := ⟨Measure.dirac 0, inferInstance⟩
  have hμ : μ ∈ powerFeasible n 0 := by
    change (∫⁻ x, ENNReal.ofReal (inputPower x) ∂(Measure.dirac (0 : Fin n → ℝ))) ≤ ENNReal.ofReal 0
    simp [inputPower]
  have hI : gaussianMimoInformation H μ = 0 := by
    have hout (y : Fin 2 → Bool) : gaussianMimoOutputMass H μ y = gaussianMimoMass H 0 y :=
      integral_dirac _ _
    unfold gaussianMimoInformation
    simp only [hout]
    rw [show (∫ x, conditionalSignEntropy H x ∂μ.toMeasure) = conditionalSignEntropy H 0 from
      integral_dirac _ _]
    exact sub_self _
  simpa only [hI] using gaussianMimoInformation_le_capacity H (P := 0) le_rfl hμ

/-- Every supporting price obeys the printed capacity upper bound on price. -/
theorem twoRowSupergradient_le (a₁ a₂ : Fin n → ℝ) {P price : ℝ} (hP : 0 < P)
    (hp : GaussianPowerSupergradient ![a₁, a₂] P price) :
    price ≤ 2 * log 2 / P := by
  have hC := twoDualPayoff_capacity_upper a₁ a₂ (b := 0) (price := 0)
    (M := 2 * log 2) hP.le le_rfl (fun x => by
      simpa only [twoDualPayoff, zero_mul, sub_zero] using twoAmplitude_le a₁ a₂ x)
  simp only [cosh_zero, log_one, zero_mul, add_zero, zero_add] at hC
  have h := (gaussianMimoCapacity_zero_nonneg ![a₁, a₂]).trans (hp 0 le_rfl)
  apply (le_div_iff₀ hP).mpr
  linarith only [h, hC]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``continuous_twoDualPayoff, ``twoDualPayoff_compact_max, ``twoRowSupergradient_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
