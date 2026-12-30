import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.SineReceiverMoment
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.SineEntropy

/-! Information bounds at the actual noisy scalar receiver. -/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "γ" => gaussianReal 0 1

private theorem averaged_bias_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {ε : ℝ} (he' : ε < 1) (z : ℝ → ℝ) (hm : Measurable z)
    (hb : ∀ y, |z y| ≤ ε) :
    (∫ y, z y ^ 2 ∂ν) / 2 ≤ (∫ y, binaryPosteriorKL ((1+z y)/2) (1/2) ∂ν) ∧
    (∫ y, binaryPosteriorKL ((1+z y)/2) (1/2) ∂ν) ≤
      (∫ y, z y ^ 2 ∂ν) / (2*(1-ε^2)) := by
  have hz : Integrable (fun y => z y ^ 2) ν := by
    apply Integrable.of_bound (by fun_prop) (ε^2)
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb y) _
  have h (y : ℝ) := sine_binary_information_bounds (hb y) he'
  have hp : Measurable (fun y => (1+z y)/2) := by fun_prop
  have hq : Measurable (fun y => 1-(1+z y)/2) := measurable_const.sub hp
  have hf : Measurable (fun y => binaryPosteriorKL ((1+z y)/2) (1/2)) :=
    (hp.mul (Real.measurable_log.comp (hp.div measurable_const))).add
      (hq.mul (Real.measurable_log.comp (hq.div measurable_const)))
  have hi : Integrable (fun y => binaryPosteriorKL ((1+z y)/2) (1/2)) ν := by
    refine (hz.div_const (2*(1-ε^2))).mono' hf.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg ((show 0 ≤ z y ^ 2 / 2 by positivity).trans (h y).1)]
    exact (h y).2
  rw [← integral_div, ← integral_div (μ := ν) (f := fun y => z y ^ 2)]
  exact ⟨integral_mono (hz.div_const _) hi (fun y => (h y).1),
    integral_mono hi (hz.div_const _) (fun y => (h y).2)⟩

theorem sineReceiver_information_bounds {ε u K s t a : ℝ} (he : 0 ≤ ε) (he' : ε < 1)
    (ht : t^2 = u*K) (ha : a^2 = s*K) :
    ENNReal.ofReal (ε^2/4 * sineMoment u K s) ≤ jointInformation (sineReceiver ε t a) ∧
    jointInformation (sineReceiver ε t a) ≤ ENNReal.ofReal (ε^2/(4*(1-ε^2)) * sineMoment u K s) := by
  have he₀ : ε ∈ Icc (0:ℝ) 1 := ⟨he,he'.le⟩
  let ν := ((γ).prod γ).map (fun z => a*z.1+z.2)
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun z : ℝ × ℝ => a*z.1+z.2) by fun_prop).aemeasurable).mpr inferInstance
  haveI := sineReceiver_probability he₀ t a
  have hm : Measurable (sineBias ε t a) := by unfold sineBias; fun_prop
  have hp (y : ℝ) : (1+sineBias ε t a y)/2 ∈ Icc (0:ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (sineBias_abs_le he t a y)
    constructor <;> linarith
  have h := averaged_bias_bounds ν he' _ hm (sineBias_abs_le he t a)
  unfold ν at h
  rw [sineReceiver_moment ε ht ha] at h
  rw [jointInformation_binary_posterior _ ν (sineReceiver_snd he₀ t a)
    (fun y => (1+sineBias ε t a y)/2) (by fun_prop) hp
    (1/2) (by constructor <;> norm_num) (sineReceiver_half he₀ t a)
    (fun s hs => sineReceiver_posterior he₀ t a hs)]
  exact ⟨ENNReal.ofReal_le_ofReal ((le_of_eq (by ring)).trans h.1),
    ENNReal.ofReal_le_ofReal (h.2.trans_eq (by rw [div_mul_eq_mul_div, div_div, div_mul_eq_mul_div]; ring_nf))⟩

open Lean in
run_cmd do
  let decl := ``sineReceiver_information_bounds
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
