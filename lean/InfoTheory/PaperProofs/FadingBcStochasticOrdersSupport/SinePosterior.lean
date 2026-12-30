import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.SineGate
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.SineGaussian

/-! The true row of the received binary sine layer, by disintegration
along the independent Gaussian innovation. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "γ" => gaussianReal 0 1

noncomputable def sineBias (ε t a y : ℝ) :=
  ε * Real.exp (-((t / Real.sqrt (1+a^2))^2)/2) * Real.sin (t*a/(1+a^2)*y)

theorem sineBias_abs_le {ε : ℝ} (he : 0 ≤ ε) (t a y : ℝ) :
    |sineBias ε t a y| ≤ ε := by
  unfold sineBias
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ε * Real.exp _)]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans ?_
  exact mul_le_of_le_one_right he (Real.exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))

private theorem sineIntegral {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) (t c d : ℝ) :
    (∫⁻ r, ENNReal.ofReal (sineProbability ε t (c + d*r)) ∂γ) =
      ENNReal.ofReal ((1+ε*(Real.exp (-((t*d)^2)/2)*Real.sin (t*c)))/2) := by
  have hint : Integrable (fun r => sineProbability ε t (c+d*r)) γ := by
    apply Integrable.of_bound (by unfold sineProbability; fun_prop) 1
    filter_upwards with r
    rw [Real.norm_eq_abs,abs_of_nonneg (sineProbability_range he _ _).1]
    exact (sineProbability_range he _ _).2
  have hs : Integrable (fun r => Real.sin (t*c+t*d*r)) γ := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with r
    exact (Real.norm_eq_abs _).le.trans (Real.abs_sin_le_one _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun r =>
    (sineProbability_range he _ _).1)]
  simp only [sineProbability, mul_add t c, ← mul_assoc t d]
  rw [integral_div, integral_add (integrable_const _) (hs.const_mul ε), integral_const_mul,
    fading_gaussian_sine_shift,integral_const,probReal_univ,one_smul]

theorem sineReceiver_half {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) (t a : ℝ) :
    (sineReceiver ε t a).fst {true} = ENNReal.ofReal (1/2) := by
  have h := sineReceiver_row he t a MeasurableSet.univ
  rw [Measure.fst_apply (measurableSet_singleton _), ← prod_univ, h]
  simp only [mem_univ,ofPred_true,Measure.restrict_univ]
  have hm : Measurable (fun x => ENNReal.ofReal (sineProbability ε t x)) := by
    unfold sineProbability
    fun_prop
  change (∫⁻ z, (fun x => ENNReal.ofReal (sineProbability ε t x)) z.1 ∂((γ).prod γ)) = _
  rw [← lintegral_map hm measurable_fst,Measure.map_fst_prod]
  simpa using sineIntegral he t 0 1

theorem sineReceiver_posterior {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) (t a : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    sineReceiver ε t a ({true} ×ˢ s) =
      ((((γ).prod γ).map (fun z => a*z.1+z.2)).withDensity
        (fun y => ENNReal.ofReal ((1+sineBias ε t a y)/2))) s := by
  let Y := fun z : ℝ × ℝ => a*z.1+z.2
  let d := Real.sqrt (1+a^2)
  let E := fun z : ℝ × ℝ => d⁻¹*(z.1-a*z.2)
  let F := fun z : ℝ × ℝ => ENNReal.ofReal (sineProbability ε t (a/(1+a^2)*z.1+d⁻¹*z.2))
  have hm : Measurable (fun z => (Y z,E z)) := by unfold Y E; fun_prop
  have hf : Measurable F := by unfold F sineProbability; fun_prop
  have hset : (fun z => (Y z,E z)) ⁻¹' (s ×ˢ univ) = {z : ℝ × ℝ | a*z.1+z.2 ∈ s} := by
    ext z
    simp [Y]
  have heq (z : ℝ × ℝ) : F (Y z,E z) = ENNReal.ofReal (sineProbability ε t z.1) := by
    have h : a/(1+a^2)*Y z + d⁻¹*E z = z.1 := by
      unfold Y E
      rw [← mul_assoc d⁻¹, ← sq, inv_pow, show d^2 = 1+a^2 from Real.sq_sqrt (by positivity)]
      field_simp
      <;> ring
    exact congrArg (fun x => ENNReal.ofReal (sineProbability ε t x)) h
  have hi : ((γ).prod γ).map (fun z => (Y z,E z)) = (((γ).prod γ).map Y).prod γ :=
    tail_spike_innovation a
  haveI : IsProbabilityMeasure (((γ).prod γ).map Y) :=
    (Measure.isProbabilityMeasure_map_iff (show Measurable Y by unfold Y; fun_prop).aemeasurable).mpr
      inferInstance
  rw [sineReceiver_row he _ _ hs,withDensity_apply _ hs, ← hset]
  simp_rw [← heq]
  rw [← setLIntegral_map (hs.prod MeasurableSet.univ) hf hm, hi,
    setLIntegral_prod F hf.aemeasurable]
  apply lintegral_congr
  intro y
  rw [Measure.restrict_univ]
  unfold F
  rw [sineIntegral he t (a/(1+a^2)*y) d⁻¹]
  unfold sineBias
  rw [show t*(a/(1+a^2)*y) = t*a/(1+a^2)*y by ring,
    ← mul_assoc ε, ← div_eq_mul_inv]

open Lean in
run_cmd do
  for decl in [``sineBias,``sineBias_abs_le,``sineReceiver_half,``sineReceiver_posterior] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
