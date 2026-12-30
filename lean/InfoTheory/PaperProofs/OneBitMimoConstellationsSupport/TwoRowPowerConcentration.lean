import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCorrelation

/-! Average-power concentration for the dual parameter bounds. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set
open scoped BigOperators

variable {n : ℕ}

private theorem measurable_powerAbove (T : ℝ) :
    MeasurableSet {x : Fin n → ℝ | T < inputPower x} := by
  have hp : Continuous (inputPower (n := n)) := by unfold inputPower; fun_prop
  exact measurableSet_lt continuous_const.measurable hp.measurable

theorem probability_powerAbove_le {P T : ℝ} (hP : 0 ≤ P) (hT : 0 < T)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P) :
    μ.toMeasure.real {x | T < inputPower x} ≤ P / T := by
  obtain ⟨hint, hpower⟩ := (powerFeasible_iff hP μ).mp hμ
  have hnon : 0 ≤ᵐ[μ.toMeasure] inputPower := ae_of_all _ fun x =>
    Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hmarkov := (mul_meas_ge_le_integral_of_nonneg hnon hint T).trans hpower
  have hsub : {x | T < inputPower (n := n) x} ⊆ {x | T ≤ inputPower x} :=
    fun x hx => (show T < inputPower x from hx).le
  apply (le_div_iff₀ hT).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hT.le).trans hmarkov

/-- A power sublevel bound controls the averaged output correlation. -/
theorem twoOutputCorrelation_le_tail (a₁ a₂ : Fin n → ℝ)
    {P T K : ℝ} (hP : 0 ≤ P) (hT : 0 < T) (hK : K ≤ 1)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hsub : ∀ᵐ x ∂μ.toMeasure, inputPower x ≤ T → reconstructionMoments a₁ a₂ x 1 ≤ K) :
    twoOutputCorrelation a₁ a₂ μ ≤ K + (1 - K) * (P / T) := by
  let S : Set (Fin n → ℝ) := {x | T < inputPower x}
  have hs : MeasurableSet S := measurable_powerAbove T
  let tail : (Fin n → ℝ) → ℝ := S.indicator (fun _ => 1 - K)
  have hint : Integrable tail μ.toMeasure := (integrable_const _).indicator hs
  have hb : ∀ᵐ x ∂μ.toMeasure, reconstructionMoments a₁ a₂ x 1 ≤ K + tail x := by
    filter_upwards [hsub] with x hx
    by_cases hmem : x ∈ S
    · rw [show tail x = 1 - K from indicator_of_mem hmem _]
      linarith only [(abs_le.mp (abs_twoRowCorrelation_le a₁ a₂ x)).2]
    · rw [show tail x = 0 from indicator_of_notMem hmem _, add_zero]
      exact hx (le_of_not_gt hmem)
  have hupper : (∫ x, reconstructionMoments a₁ a₂ x 1 ∂μ.toMeasure) ≤
      ∫ x, K + tail x ∂μ.toMeasure :=
    integral_mono_ae (twoRowCorrelation_integrable a₁ a₂ μ) ((integrable_const K).add hint) hb
  have hadd : (∫ x, K + tail x ∂μ.toMeasure) =
      (∫ _x : Fin n → ℝ, K ∂μ.toMeasure) + ∫ x, tail x ∂μ.toMeasure :=
    integral_add (integrable_const K) hint
  rw [hadd, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    show (∫ x, tail x ∂μ.toMeasure) = μ.toMeasure.real S * (1 - K) from
      integral_indicator_const (1 - K) hs] at hupper
  rw [twoOutputCorrelation_eq_integral]
  have htail : μ.toMeasure.real S ≤ P / T := probability_powerAbove_le hP hT hμ
  nlinarith only [hupper, mul_le_mul_of_nonneg_right htail (sub_nonneg.mpr hK)]

/-- A support point has both low power and correlation close to its mean. -/
theorem twoRowCorrelation_exists_support_point (a₁ a₂ : Fin n → ℝ)
    {P ε : ℝ} (hP : 0 < P) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hr : 0 ≤ twoOutputCorrelation a₁ a₂ μ) :
    ∃ x ∈ μ.toMeasure.support, inputPower x ≤ 4 * P / ε ∧
      twoOutputCorrelation a₁ a₂ μ - ε ≤ reconstructionMoments a₁ a₂ x 1 := by
  let r := twoOutputCorrelation a₁ a₂ μ
  let T := 4 * P / ε
  have hT : 0 < T := div_pos (by linarith only [hP]) hε
  have hK : r - ε ≤ 1 := by linarith only [(twoOutputCorrelation_mem a₁ a₂ μ).2, hε]
  by_contra h
  have hsub : ∀ᵐ x ∂μ.toMeasure, inputPower x ≤ T → reconstructionMoments a₁ a₂ x 1 ≤ r - ε := by
    filter_upwards [μ.toMeasure.support_mem_ae] with x hx hpow
    exact le_of_not_ge (fun hq => h ⟨x, hx, hpow, hq⟩)
  have hupper := twoOutputCorrelation_le_tail a₁ a₂ hP.le hT hK hμ hsub
  have hratio : P / T = ε / 4 := by
    dsimp [T]
    field_simp [hP.ne', hε.ne']
  rw [hratio] at hupper
  change r ≤ r - ε + (1 - (r - ε)) * (ε / 4) at hupper
  have hgap : 1 - (r - ε) ≤ 2 := by linarith only [hr, hε₁]
  nlinarith only [hupper, hε, mul_le_mul_of_nonneg_right hgap (show 0 ≤ ε / 4 by positivity)]

/-- The largest Euclidean row norm in the two-row channel. -/
noncomputable def twoRowMaxNorm (a₁ a₂ : Fin n → ℝ) : ℝ :=
  max (sqrt (inputPower a₁)) (sqrt (inputPower a₂))

private theorem abs_readout_le (a x : Fin n → ℝ) {T : ℝ} (hx : inputPower x ≤ T) :
    |rowReadout a x| ≤ sqrt (inputPower a) * sqrt T := by
  have ha : 0 ≤ inputPower a := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  have hT : 0 ≤ T := (Finset.sum_nonneg fun i _ => sq_nonneg (x i)).trans hx
  apply abs_le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  rw [mul_pow, sq_sqrt ha, sq_sqrt hT]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a x).trans (mul_le_mul_of_nonneg_left hx ha)

private theorem abs_gaussianSignMean (t : ℝ) : |gaussianSignMean t| = gaussianSignMean |t| := by
  rcases le_total 0 t with ht | ht
  · have hm := strictMono_gaussianSignMean.monotone ht
    rw [gaussianSignMean_zero] at hm
    rw [abs_of_nonneg ht, abs_of_nonneg hm]
  · have hm := strictMono_gaussianSignMean.monotone ht
    rw [gaussianSignMean_zero] at hm
    rw [abs_of_nonpos ht, abs_of_nonpos hm, gaussianSignMean_odd]

/-- On the power sublevel, the conditional product is bounded by the printed
Gaussian sign mean at the largest possible row margin. -/
theorem twoRowCorrelation_le_of_power (a₁ a₂ x : Fin n → ℝ) {T : ℝ}
    (hx : inputPower x ≤ T) :
    reconstructionMoments a₁ a₂ x 1 ≤ gaussianSignMean (twoRowMaxNorm a₁ a₂ * sqrt T) := by
  have hu : |rowReadout a₁ x| ≤ twoRowMaxNorm a₁ a₂ * sqrt T := (abs_readout_le a₁ x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))
  have hv : |gaussianSignMean (rowReadout a₂ x)| ≤ 1 :=
    abs_le.mpr ⟨(gaussianSignMean_mem _).1.le, (gaussianSignMean_mem _).2.le⟩
  rw [twoRowCorrelation_eq]
  calc
    _ ≤ |gaussianSignMean (rowReadout a₁ x) * gaussianSignMean (rowReadout a₂ x)| := le_abs_self _
    _ ≤ |gaussianSignMean (rowReadout a₁ x)| := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    _ ≤ _ := by rw [abs_gaussianSignMean]; exact strictMono_gaussianSignMean.monotone hu

/-- The manuscript's explicit correlation cap holds for every feasible law. -/
theorem twoOutputCorrelation_le_box (a₁ a₂ : Fin n → ℝ) {P : ℝ} (hP : 0 < P)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P) :
    twoOutputCorrelation a₁ a₂ μ ≤
      (1 + gaussianSignMean (twoRowMaxNorm a₁ a₂ * sqrt (2 * P))) / 2 := by
  let M := gaussianSignMean (twoRowMaxNorm a₁ a₂ * sqrt (2 * P))
  have h := twoOutputCorrelation_le_tail a₁ a₂ hP.le (show 0 < 2 * P by positivity)
    (gaussianSignMean_mem (twoRowMaxNorm a₁ a₂ * sqrt (2 * P))).2.le hμ
    (ae_of_all _ fun x hx => twoRowCorrelation_le_of_power a₁ a₂ x hx)
  have hratio : P / (2 * P) = 1 / 2 := by field_simp [hP.ne']
  rw [hratio] at h
  change twoOutputCorrelation a₁ a₂ μ ≤ (1 + M) / 2
  linarith only [h]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``probability_powerAbove_le, ``twoOutputCorrelation_le_tail,
      ``twoRowCorrelation_exists_support_point, ``twoRowCorrelation_le_of_power,
      ``twoOutputCorrelation_le_box] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
