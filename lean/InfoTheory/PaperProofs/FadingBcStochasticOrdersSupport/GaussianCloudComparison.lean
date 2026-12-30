import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCloudOrder

open MeasureTheory Set
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The two-eigenvalue information formula of Theorem 5, integrated against
the squared-gain law. -/
noncomputable def gaussianCloudInfo (μ : Measure ℝ) (a b c d : ℝ) : ℝ :=
  ∫ s, (Real.log ((1+s*a)/(1+s*c)) + Real.log ((1+s*b)/(1+s*d)))/2 ∂μ

theorem gaussianCloudInfo_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm : Integrable id μ) (hs : ∀ᵐ s ∂μ, 0 ≤ s)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    gaussianCloudInfo μ a b c d =
      ((∫ s, Real.log (1+s*a) ∂μ) + (∫ s, Real.log (1+s*b) ∂μ) -
       (∫ s, Real.log (1+s*c) ∂μ) - (∫ s, Real.log (1+s*d) ∂μ))/2 := by
  have hi := gaussian_gain_log_integrable μ hm hs ha
  have hj := gaussian_gain_log_integrable μ hm hs hb
  have hk := gaussian_gain_log_integrable μ hm hs hc
  have hl := gaussian_gain_log_integrable μ hm hs hd
  have hsum : Integrable (fun s => Real.log (1+s*a) + Real.log (1+s*b)) μ := hi.add hj
  have hdiff : Integrable (fun s => Real.log (1+s*a) + Real.log (1+s*b) -
      Real.log (1+s*c)) μ := hsum.sub hk
  unfold gaussianCloudInfo
  rw [integral_div, ← integral_add hi hj, ← integral_sub hsum hk,
    ← integral_sub hdiff hl]
  congr 1
  apply integral_congr_ae
  filter_upwards [hs] with s h
  rw [Real.log_div (show 1+s*a ≠ 0 by positivity) (show 1+s*c ≠ 0 by positivity),
    Real.log_div (show 1+s*b ≠ 0 by positivity) (show 1+s*d ≠ 0 by positivity)]
  ring

/-- The gain-order step of Theorem 5 for both eigenvalue pairs, including
zero conditional eigenvalues. No density or continuity of the laws is assumed. -/
theorem gaussianCloudInfo_order (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hs₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hs₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    (hm₁ : Integrable id μ₁)
    (ho : ∀ t > 0, (∫ s, min s t ∂μ₂) ≤ ∫ s, min s t ∂μ₁)
    (hne : μ₁ ≠ μ₂)
    {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hca : c ≤ a) (hdb : d ≤ b) :
    gaussianCloudInfo μ₂ a b c d ≤ gaussianCloudInfo μ₁ a b c d ∧
    (0 < gaussianCloudInfo μ₂ a b c d →
      gaussianCloudInfo μ₂ a b c d < gaussianCloudInfo μ₁ a b c d) := by
  have hm₂ := (integrable_and_mean_of_truncation_order μ₁ μ₂ hs₁ hs₂ hm₁ ho).1
  have ha := hc.trans hca
  have hb := hd.trans hdb
  rw [gaussianCloudInfo_eq μ₁ hm₁ hs₁ ha hb hc hd, gaussianCloudInfo_eq μ₂ hm₂ hs₂ ha hb hc hd]
  have hg := gaussian_gain_gap_strictMono μ₁ μ₂ hs₁ hs₂ hm₁ ho hne
  have hx := hg.monotoneOn hc ha hca
  have hy := hg.monotoneOn hd hb hdb
  constructor
  · linarith only [hx, hy]
  intro hp
  rcases hca.eq_or_lt with rfl | ht
  · rcases hdb.eq_or_lt with rfl | hu
    · linarith only [hp]
    · linarith only [hg hd hb hu]
  · linarith only [hg hc ha ht, hy]

/-- The Gaussian cloud rate lies between zero and the single-user capacity,
even when part of the power budget goes to a deterministic mean. -/
theorem gaussianCloudInfo_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm : Integrable id μ) (hs : ∀ᵐ s ∂μ, 0 ≤ s)
    {a b c d p : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hca : c ≤ a) (hdb : d ≤ b)
    (ht : a+b ≤ 2*p) :
    0 ≤ gaussianCloudInfo μ a b c d ∧
    gaussianCloudInfo μ a b c d ≤ ∫ s, Real.log (1+s*p) ∂μ := by
  have ha := hc.trans hca
  have hb := hd.trans hdb
  have hp : 0 ≤ p := by linarith
  rw [gaussianCloudInfo_eq μ hm hs ha hb hc hd]
  have mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      (∫ s, Real.log (1+s*x) ∂μ) ≤ ∫ s, Real.log (1+s*y) ∂μ := by
    refine integral_mono_ae (gaussian_gain_log_integrable μ hm hs hx)
      (gaussian_gain_log_integrable μ hm hs (hx.trans hxy)) ?_
    filter_upwards [hs] with s h
    exact Real.log_le_log (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left hxy h) _)
  constructor
  · linarith only [mono c a hc hca, mono d b hd hdb]
  have hk : 0 ≤ ∫ s, s/(1+s*p) ∂μ :=
    integral_nonneg_of_ae (hs.mono fun s h => by positivity)
  have h₁ := mono 0 c le_rfl hc
  have h₂ := mono 0 d le_rfl hd
  simp only [mul_zero, add_zero, Real.log_one, integral_zero] at h₁ h₂
  linarith only [h₁, h₂, gaussian_gain_capacity_le_tangent μ hm hs ha hp,
    gaussian_gain_capacity_le_tangent μ hm hs hb hp, mul_le_mul_of_nonneg_left ht hk]

open Lean in
run_cmd do
  for name in [``gaussianCloudInfo, ``gaussianCloudInfo_eq, ``gaussianCloudInfo_order,
      ``gaussianCloudInfo_bounds] do
    let extra := (← Lean.collectAxioms name).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{name} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
