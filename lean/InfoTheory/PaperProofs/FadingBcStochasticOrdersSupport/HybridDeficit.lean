import Mathlib.MeasureTheory.Integral.DominatedConvergence
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianGainTangent

/-! The uniform Gaussian cloud deficit in Theorem 6. -/

open Filter MeasureTheory
open scoped Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

noncomputable def fadingCloudDeficit (μ : Measure ℝ) (K : ℝ) : ℝ :=
  ∫ s, Real.log (1 + 1/(s*K)) ∂μ

private theorem deficit_majorant {s K : ℝ} (hs : 0 < s) (hk : 1 ≤ K) :
    ‖Real.log (1+1/(s*K))‖ ≤ Real.log 2 + max (Real.log (1/s)) 0 := by
  have hK : 0 < K := by linarith
  have h : 1/(s*K) ≤ 1/s :=
    one_div_le_one_div_of_le hs (le_mul_of_one_le_right hs.le hk)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]
  by_cases ht : 1 ≤ 1/s
  · refine (Real.log_le_log (by positivity)
      (show 1+1/(s*K) ≤ 2 * (1/s) by linarith)).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity)]
    exact add_le_add le_rfl (le_max_left _ _)
  · refine (Real.log_le_log (by positivity) (show 1+1/(s*K) ≤ 2 by linarith)).trans ?_
    exact le_add_of_nonneg_right (le_max_right _ _)

private theorem deficit_measurable (K : ℝ) :
    Measurable (fun s : ℝ => Real.log (1+1/(s*K))) :=
  Real.measurable_log.comp (by fun_prop)

theorem fadingCloudDeficit_tendsto (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ s ∂μ, 0 < s) (hl : Integrable (fun s : ℝ => max (Real.log (1/s)) 0) μ) :
    Tendsto (fadingCloudDeficit μ) atTop (𝓝 0) := by
  have hb := (integrable_const (μ := μ) (Real.log 2)).add hl
  have h0 : (0 : ℝ) = ∫ _s, (0 : ℝ) ∂μ := by simp
  unfold fadingCloudDeficit
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun K => (deficit_measurable K).aestronglyMeasurable)
    ((eventually_ge_atTop (1:ℝ)).mono fun K hK => hs.mono fun s h => deficit_majorant h hK)
    hb ?_
  filter_upwards [hs] with s h
  have ht : Tendsto (fun K : ℝ => 1+1/(s*K)) atTop (𝓝 1) := by
    simpa [one_div] using (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop h)).const_add 1
  simpa only [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp ht

/-- The difference of the two cloud rates is uniformly bounded by the
second receiver's deficit for every P>K. This permits an atom at zero
for the first receiver. -/
theorem fadingCloudDeficit_bound (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hs₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hs₂ : ∀ᵐ s ∂μ₂, 0 < s)
    (hi₁ : Integrable id μ₁) (hi₂ : Integrable id μ₂)
    (hl : Integrable (fun s : ℝ => max (Real.log (1/s)) 0) μ₂)
    {K P : ℝ} (hk : 1 ≤ K) (hp : K < P) :
    ((∫ s, Real.log (1+s*P) ∂μ₁) - (∫ s, Real.log (1+s*K) ∂μ₁)) -
    ((∫ s, Real.log (1+s*P) ∂μ₂) - (∫ s, Real.log (1+s*K) ∂μ₂)) ≤
      fadingCloudDeficit μ₂ K := by
  have hK : 0 < K := by linarith
  have hP := hK.trans hp
  have h₂ := hs₂.mono fun _ h => h.le
  have hbi : Integrable (fun s : ℝ => Real.log (1+1/(s*K))) μ₂ :=
    ((integrable_const (μ := μ₂) (Real.log 2)).add hl).mono'
      (deficit_measurable K).aestronglyMeasurable (hs₂.mono fun _ h => deficit_majorant h hk)
  have h₁p := gaussian_gain_log_integrable μ₁ hi₁ hs₁ hP.le
  have h₁k := gaussian_gain_log_integrable μ₁ hi₁ hs₁ hK.le
  have h₂p := gaussian_gain_log_integrable μ₂ hi₂ h₂ hP.le
  have h₂k := gaussian_gain_log_integrable μ₂ hi₂ h₂ hK.le
  have hdiff : Integrable (fun s => Real.log (1+s*P) - Real.log (1+s*K)) μ₂ := h₂p.sub h₂k
  have h₁' : (∫ s, Real.log (1+s*P) - Real.log (1+s*K) ∂μ₁) ≤ Real.log (P/K) := by
    have hb : (∫ s, Real.log (1+s*P) - Real.log (1+s*K) ∂μ₁) ≤
        ∫ _, Real.log (P/K) ∂μ₁ := by
      apply integral_mono_ae (h₁p.sub h₁k) (integrable_const _)
      filter_upwards [hs₁] with s hs
      simp only [Pi.sub_apply]
      rw [← Real.log_div (by positivity) (by positivity)]
      apply Real.log_le_log (by positivity)
      rw [div_le_div_iff₀ (by positivity) hK]
      linarith
    simpa using hb
  have h₂' : Real.log (P/K) ≤ (∫ s, Real.log (1+s*P) - Real.log (1+s*K) +
      Real.log (1+1/(s*K)) ∂μ₂) := by
    have hb : (∫ _, Real.log (P/K) ∂μ₂) ≤ (∫ s, Real.log (1+s*P) - Real.log (1+s*K) +
        Real.log (1+1/(s*K)) ∂μ₂) := by
      apply integral_mono_ae (integrable_const _) ((h₂p.sub h₂k).add hbi)
      filter_upwards [hs₂] with s hs
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [← Real.log_div (by positivity) (by positivity),
        ← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log (by positivity)
      have he : (1+s*P)/(1+s*K)*(1+1/(s*K)) = P/K+1/(s*K) := by
        field_simp
        <;> ring
      rw [he]
      exact le_add_of_nonneg_right (by positivity)
    simpa using hb
  rw [integral_add hdiff hbi, integral_sub h₂p h₂k] at h₂'
  rw [integral_sub h₁p h₁k] at h₁'
  unfold fadingCloudDeficit
  linarith

open Lean in
run_cmd do
  for result in #[``fadingCloudDeficit, ``fadingCloudDeficit_tendsto, ``fadingCloudDeficit_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
