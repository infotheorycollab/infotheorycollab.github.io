import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCurvatureTail
import Mathlib.MeasureTheory.Integral.Prod

/-! The weighted survival test in the Gaussian tail-spike criterion. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem inverse_gain_tail {P a : ℝ} (hP : 0 < P) (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => P / (1 + P*t)^2) (Ioi a) ∧
    (∫ t in Ioi a, P / (1 + P*t)^2) = (1 + P*a)⁻¹ := by
  have h := gaussian_curvature_tail hP.le ha
  have hk : (fun t : ℝ => P / (1 + P*t)^2) =
      fun t => P⁻¹ * (P^2 / (1 + P*t)^2) := by
    ext t
    have he : P⁻¹ * P^2 = P := by field_simp
    rw [← mul_div_assoc, he]
  constructor
  · rw [hk]
    exact h.1.const_mul _
  · rw [hk, integral_const_mul, h.2, ← mul_div_assoc, inv_mul_cancel₀ hP.ne']
    exact one_div _

private theorem gain_stopLoss_primitive {P a s : ℝ} (hP : 0 < P) (ha : 0 ≤ a)
    (hs : 0 ≤ s) :
    (∫ t in Ioi a, (Iio s).indicator (fun t => P / (1 + P*t)^2) t) =
      max ((1+P*a)⁻¹ - (1+P*s)⁻¹) 0 := by
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  rw [show Iio s ∩ Ioi a = Ioo a s by ext t; simp [and_comm]]
  by_cases h : a < s
  · have hdis : Disjoint (Ioo a s) (Ici s) := by
      apply Set.disjoint_left.mpr
      intro t ht hs'
      exact (not_le_of_gt ht.2) hs'
    have hset : Ioo a s ∪ Ici s = Ioi a := by
      ext t
      constructor
      · intro ht
        rcases ht with ht | ht
        · exact ht.1
        · exact h.trans_le ht
      · intro ht
        by_cases hts : t < s
        · exact Or.inl ⟨ht, hts⟩
        · exact Or.inr (le_of_not_gt hts)
    have hi := (inverse_gain_tail hP ha).1
    have hsum := setIntegral_union (f := fun t => P / (1 + P*t)^2)
      hdis measurableSet_Ici (hi.mono_set fun _ ht => ht.1)
      (hi.mono_set fun _ ht => h.trans_le ht)
    rw [hset, integral_Ici_eq_integral_Ioi, (inverse_gain_tail hP ha).2,
      (inverse_gain_tail hP hs).2] at hsum
    have hpa : 0 < 1 + P*a := by positivity
    have hle : 1 + P*a ≤ 1 + P*s := by gcongr
    rw [max_eq_left (sub_nonneg.mpr (inv_anti₀ hpa hle))]
    linarith
  · have hle := le_of_not_gt h
    rw [Ioo_eq_empty_of_le hle, setIntegral_empty, max_eq_right]
    have hps : 0 < 1 + P*s := by positivity
    have hle' : 1 + P*s ≤ 1 + P*a := by gcongr
    exact sub_nonpos.mpr (inv_anti₀ hps hle')

/-- Weighted strict survival probability and the actual stop-loss transform
of the inverse-gain random variable agree, including atomic gain laws. -/
theorem gain_inverse_stopLoss_survival (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ s ∂μ, 0 ≤ s) {P a : ℝ} (hP : 0 < P) (ha : 0 ≤ a) :
    IntegrableOn (fun t => (P / (1 + P*t)^2) * μ.real (Ioi t)) (Ioi a) ∧
    (∫ s, max ((1+P*a)⁻¹ - (1+P*s)⁻¹) 0 ∂μ) =
      ∫ t in Ioi a, (P / (1 + P*t)^2) * μ.real (Ioi t) := by
  let η := (volume : Measure ℝ).restrict (Ioi a)
  let k := fun t : ℝ => P / (1 + P*t)^2
  let f := {z : ℝ × ℝ | z.2 < z.1}.indicator (fun z => k z.2)
  have hk : Integrable k η := (inverse_gain_tail hP ha).1
  have hkm : Measurable k := by unfold k; fun_prop
  have hf : Integrable f (μ.prod η) := by
    have hbound : Integrable (fun z : ℝ × ℝ => k z.2) (μ.prod η) := by
      simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := μ)).mul_prod hk
    refine hbound.mono' ((hkm.comp measurable_snd).indicator
      (measurableSet_lt measurable_snd measurable_fst)).aestronglyMeasurable ?_
    apply ae_of_all
    intro z
    have hnonneg : 0 ≤ k z.2 := by unfold k; positivity
    by_cases hz : z ∈ {z : ℝ × ℝ | z.2 < z.1}
    · simp [f, indicator_of_mem hz, Real.norm_of_nonneg hnonneg]
    · simpa [f, indicator_of_notMem hz] using hnonneg
  have hleft : (∫ s, ∫ t, f (s,t) ∂η ∂μ) =
      ∫ s, max ((1+P*a)⁻¹ - (1+P*s)⁻¹) 0 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hμ] with s hs
    exact gain_stopLoss_primitive hP ha hs
  have hright (t : ℝ) : (∫ s, f (s,t) ∂μ) = k t * μ.real (Ioi t) := by
    change (∫ s, (Ioi t).indicator (fun _ => k t) s ∂μ) = _
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm]
  constructor
  · exact hf.integral_prod_right.congr (ae_of_all _ hright)
  · rw [← hleft, integral_integral_swap (f := fun s t => f (s,t)) hf]
    exact integral_congr_ae (ae_of_all _ hright)

/-- The strict stop-loss comparison at the printed threshold is equivalent
to positivity of the printed integral of the survival-probability difference. -/
theorem tail_spike_survival_iff (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hμ₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    {P a : ℝ} (hP : 0 < P) (ha : 0 ≤ a) :
    (∫ s, max ((1+P*a)⁻¹ - (1+P*s)⁻¹) 0 ∂μ₁) <
      (∫ s, max ((1+P*a)⁻¹ - (1+P*s)⁻¹) 0 ∂μ₂) ↔
    0 < ∫ t in Ioi a, (P / (1+P*t)^2) * (μ₂.real (Ioi t) - μ₁.real (Ioi t)) := by
  obtain ⟨hi₁, he₁⟩ := gain_inverse_stopLoss_survival μ₁ hμ₁ hP ha
  obtain ⟨hi₂, he₂⟩ := gain_inverse_stopLoss_survival μ₂ hμ₂ hP ha
  simp_rw [mul_sub]
  rw [he₁, he₂, integral_sub hi₂ hi₁, sub_pos]

open Lean in
run_cmd do
  for result in #[``gain_inverse_stopLoss_survival, ``tail_spike_survival_iff] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
