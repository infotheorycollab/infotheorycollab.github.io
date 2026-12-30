import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalInformation
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianGainJensen
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Lemma 3(1). Global tangents at q=P/L² and conditional tail power L²
give an affine bound that can be averaged even on degenerate fibers. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem fading_information_log_mean (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hi : Integrable id (μ.map (fun g => ‖g‖^2))) (hp : Integrable (fun x => ‖x‖^2) ν)
    {A : ℝ} (ha : (∫ s, s ∂μ.map (fun g => ‖g‖^2)) ≤ A) :
    fadingAuxiliaryInformation μ (ν.map (fun x => (x,x))) ≤
      ENNReal.ofReal (Real.log (1+A*(∫ x, ‖x‖^2 ∂ν))) := by
  let σ := μ.map (fun g => ‖g‖^2)
  haveI : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hs : ∀ᵐ s ∂σ, 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (.of_forall fun _ => sq_nonneg _)
  have h := complexGainInformation_regular_of_IMMSE hImmse ν hp
  have hP : 0 ≤ ∫ x, ‖x‖^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hm : 0 ≤ ∫ s, s ∂σ := integral_nonneg_of_ae hs
  rw [fadingInputInformation_eq_integral_of_IMMSE hImmse μ ν hi hp]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ ((gaussian_gain_capacity_le_log_mean σ hi hs hP).trans ?_)
  · exact integral_mono_of_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
      (gaussian_gain_log_integrable σ hi hs hP) (hs.mono fun s hs' => (h.bounds s hs').2.1)
  · exact Real.log_le_log (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_right ha hP) _)

noncomputable def truncFlagSlope (q A L : ℝ) : ℝ :=
  Real.log (1-q) - Real.log q + Real.log (1+A*L^2) - A/(1+A*L^2)*L^2

noncomputable def truncBudget (q A L p E : ℝ) : ℝ :=
  -Real.log (1-q) + truncFlagSlope q A L * p + A/(1+A*L^2)*E

theorem truncFlagSlope_nonneg {q A L : ℝ} (hq : 0 < q) (hh : q ≤ 1/2) (ha : 0 ≤ A) :
    0 ≤ truncFlagSlope q A L := by
  have h := gaussian_log_tangent ha (le_refl (0:ℝ)) (sq_nonneg L)
  rw [mul_zero,add_zero,Real.log_one] at h
  unfold truncFlagSlope
  linarith [Real.log_le_log hq (show q ≤ 1-q by linarith)]

theorem truncBudget_upper {q A L p E t : ℝ} (ha : 0 ≤ A) (hp : 0 ≤ p)
    (ht : 0 ≤ t) (he : p*t ≤ E) :
    -(1-p)*Real.log (1-q)-p*Real.log q + p*Real.log (1+A*t) ≤ truncBudget q A L p E := by
  have h := mul_le_mul_of_nonneg_left (gaussian_log_tangent ha ht (sq_nonneg L)) hp
  have h' := mul_le_mul_of_nonneg_left he (show 0 ≤ A/(1+A*L^2) by positivity)
  unfold truncBudget truncFlagSlope
  linarith only [h,h']

theorem truncBudget_exact {P L q A : ℝ} (hP : 0 < P) (hL : 0 < L) (hq : q = P/L^2) :
    truncBudget q A L q P = Real.binEntropy q + q*Real.log (1+A*(P/q)) := by
  have h : P/q = L^2 := by rw [hq]; field_simp
  have he : q*L^2 = P := by rw [hq,div_mul_cancel₀ _ (by positivity)]
  unfold truncBudget truncFlagSlope Real.binEntropy
  rw [Real.log_inv,Real.log_inv,h]
  linear_combination -(A/(1+A*L^2))*he

open Lean in
run_cmd do
  for decl in [``fading_information_log_mean, ``truncFlagSlope, ``truncBudget,
      ``truncFlagSlope_nonneg,``truncBudget_upper,``truncBudget_exact] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
