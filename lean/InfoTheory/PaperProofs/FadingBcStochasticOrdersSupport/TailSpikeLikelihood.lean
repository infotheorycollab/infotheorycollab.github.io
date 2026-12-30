import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeCoefficients
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeMovingMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The normalized posterior log-likelihood, with the exact finite
coefficients of the binary Gaussian tail gate. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

noncomputable def tailSpikeRatio (β Δ : ℝ) : ℝ :=
  let ρ := Real.exp (-(β*Δ^2/2))
  (1-ρ)/(ρ+(1-ρ)*standardGaussianTail Δ)

noncomputable def tailSpikeNormalizedLog (β Δ x : ℝ) : ℝ :=
  let c := tailSpikeRatio β Δ
  Real.log (1-c*standardGaussianTail Δ+c*standardGaussianTail x)/(Δ^2/2)

theorem standardGaussianTail_measurable : Measurable standardGaussianTail := by
  apply Antitone.measurable
  intro x y hxy
  exact measureReal_mono (Ici_subset_Ici.mpr hxy)

theorem tailSpikeNormalizedLog_measurable (β Δ : ℝ) :
    Measurable (tailSpikeNormalizedLog β Δ) := by
  unfold tailSpikeNormalizedLog
  exact (Real.measurable_log.comp
    (measurable_const.add (measurable_const.mul standardGaussianTail_measurable))).div measurable_const

private theorem standardGaussianTail_le_one (x : ℝ) : standardGaussianTail x ≤ 1 := by
  simpa only [standardGaussianTail, probReal_univ] using
    (measureReal_mono (μ := gaussianReal 0 1) (subset_univ (Ici x)))

/-- The sharper one-sided bound controls the information uniformly in
the physical receiver observation. -/
theorem tailSpikeNormalizedLog_eventually_upper {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∀ᶠ Δ : ℝ in atTop, ∀ x, tailSpikeNormalizedLog β Δ x ≤
      β+(Real.log 2+Real.log 4)/(Δ^2/2) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),tail_spike_coefficients_eventually hβ₀ hβ₁]
    with Δ hΔ h
  change 0 < tailSpikeRatio β Δ ∧ 0 ≤ tailSpikeRatio β Δ*standardGaussianTail Δ ∧
    tailSpikeRatio β Δ * standardGaussianTail Δ ≤ 1/2 ∧
    |Real.log (tailSpikeRatio β Δ)-β*Δ^2/2| ≤ Real.log 4 at h
  let c := tailSpikeRatio β Δ
  let α := c*standardGaussianTail Δ
  obtain ⟨hc,hα₀,hα₁,hl⟩ := h
  intro x
  have hx : 0 ≤ standardGaussianTail x := ENNReal.toReal_nonneg
  have hpos : 0 < 1-α+c*standardGaussianTail x := by
    linarith only [hα₁,mul_nonneg hc.le hx]
  have hu := Real.log_le_log hpos (show 1-α+c*standardGaussianTail x ≤ 1+c by
    linarith only [hα₀,mul_le_mul_of_nonneg_left (standardGaussianTail_le_one x) hc.le])
  have hm := (abs_le.mp (tail_spike_log_mixture_error (x := Real.log c)
    le_rfl (by norm_num : (0:ℝ) ≤ 1/2))).2
  rw [Real.exp_log hc,sub_zero] at hm
  have hmax : max (Real.log c) 0 ≤ β*(Δ^2/2)+Real.log 4 :=
    max_le (by linarith only [(abs_le.mp hl).2])
      (add_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
  have hD : 0 < Δ^2/2 := by positivity
  change Real.log (1-α+c*standardGaussianTail x)/(Δ^2/2) ≤ _
  apply (div_le_iff₀ hD).mpr
  rw [add_mul, div_mul_cancel₀ _ hD.ne']
  linarith only [hu,hm,hmax]

/-- The log-likelihood is bounded uniformly over all observations
after the normalization, for all sufficiently large thresholds. -/
theorem tailSpikeNormalizedLog_eventually_bounded {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∀ᶠ Δ : ℝ in atTop, ∀ x, |tailSpikeNormalizedLog β Δ x| ≤ β+4 := by
  filter_upwards [eventually_ge_atTop (3 : ℝ), tail_spike_coefficients_eventually hβ₀ hβ₁]
    with Δ hΔ h
  change 0 < tailSpikeRatio β Δ ∧ 0 ≤ tailSpikeRatio β Δ*standardGaussianTail Δ ∧
    tailSpikeRatio β Δ * standardGaussianTail Δ ≤ 1/2 ∧
    |Real.log (tailSpikeRatio β Δ)-β*Δ^2/2| ≤ Real.log 4 at h
  let c := tailSpikeRatio β Δ
  let α := c*standardGaussianTail Δ
  obtain ⟨hc,hα₀,hα₁,hl⟩ := h
  have hr₀ (x : ℝ) : 0 ≤ standardGaussianTail x := ENNReal.toReal_nonneg
  intro x
  have hq : 0 < 1-α+c*standardGaussianTail x := by
    linarith [mul_nonneg hc.le (hr₀ x)]
  have hlow := Real.log_le_log (by norm_num : (0:ℝ) < 1/2)
    (show 1/2 ≤ 1-α+c*standardGaussianTail x by
      linarith [mul_nonneg hc.le (hr₀ x)])
  rw [Real.log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0), Real.log_one, zero_sub] at hlow
  have hu := Real.log_le_log hq (show 1-α+c*standardGaussianTail x ≤ 1+c by
    linarith [mul_le_mul_of_nonneg_left (standardGaussianTail_le_one x) hc.le])
  have hhigh := (abs_le.mp (tail_spike_log_mixture_error (x := Real.log c)
    le_rfl (by norm_num : (0:ℝ) ≤ 1/2))).2
  rw [Real.exp_log hc, sub_zero] at hhigh
  have hΔ₀ : 0 < Δ := by linarith
  have hD : 0 < Δ^2/2 := by positivity
  have hsq : 9 ≤ Δ^2 := by nlinarith only [hΔ, sq_nonneg (Δ-3)]
  have ht : 0 ≤ β*Δ^2/2+Real.log 4 :=
    add_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have hm : max (Real.log c) 0 ≤ β*Δ^2/2+Real.log 4 :=
    max_le (by linarith [(abs_le.mp hl).2]) ht
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  change |Real.log (1-α+c*standardGaussianTail x)/(Δ^2/2)| ≤ β+4
  rw [abs_div, abs_of_pos hD]
  apply (div_le_iff₀ hD).mpr
  rw [abs_le]
  constructor <;> linarith only [hlow,hu,hhigh,hm,h2,h4,hsq,
    mul_nonneg hβ₀.le (sq_nonneg Δ)]

/-- The normalized likelihood converges uniformly on sufficiently
small relative windows around the positive limiting threshold. -/
theorem tailSpikeNormalizedLog_window {β v ε : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hv : 0 < v) (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ Δ : ℝ in atTop, ∀ x, |x/Δ-Real.sqrt v| ≤ η →
      |tailSpikeNormalizedLog β Δ x - max (β-v) 0| ≤ ε := by
  let a := Real.sqrt v
  let g := fun x : ℝ => max (β-x^2) 0
  have ha : 0 < a := Real.sqrt_pos.mpr hv
  have hg : Continuous g := (continuous_const.sub (continuous_id.pow 2)).max continuous_const
  obtain ⟨d,hd,hnear⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := a))
    (ε/2) (half_pos hε)
  let η := min (d/2) (min 1 (a/2))
  have hη : 0 < η := lt_min (half_pos hd) (lt_min (by norm_num) (half_pos ha))
  let C := Real.log 2+Real.log 4+3/2+|Real.log (Real.sqrt (2*Real.pi))|
  let K := a+1
  have hlim : Tendsto (fun Δ : ℝ => (C+K*Δ)/(Δ^2/2)) atTop (𝓝 0) := by
    have hi : Tendsto (fun Δ : ℝ => Δ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hsimple := ((hi.pow 2).const_mul (2*C)).add (hi.const_mul (2*K))
    simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0), mul_zero, add_zero] at hsimple
    apply hsimple.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Δ hΔ
    field_simp [hΔ.ne'] <;> ring
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), tail_spike_coefficients_eventually hβ₀ hβ₁,
    (tendsto_order.1 hlim).2 _ (half_pos hε)] with Δ hΔ hc hERR
  intro x hx
  have hηd := min_le_left (d/2) (min 1 (a/2))
  have hηa := (min_le_right (d/2) (min 1 (a/2))).trans (min_le_right 1 (a/2))
  have hη₁ := (min_le_right (d/2) (min 1 (a/2))).trans (min_le_left 1 (a/2))
  have hdist : dist (x/Δ) a < d := by
    rw [Real.dist_eq]
    exact hx.trans_lt (hηd.trans_lt (half_lt_self hd))
  have hclose := hnear hdist
  rw [Real.dist_eq] at hclose
  change |max (β-(x/Δ)^2) 0 - max (β-a^2) 0| < ε/2 at hclose
  rw [show a^2 = v from Real.sq_sqrt hv.le] at hclose
  obtain ⟨hx₀,hx₁⟩ := abs_le.mp hx
  have hxpos : 0 ≤ x := by
    simpa only [zero_mul] using (le_div_iff₀ hΔ).mp (by linarith : 0 ≤ x/Δ)
  have hxK : x ≤ K*Δ := (div_le_iff₀ hΔ).mp (by dsimp [K]; linarith)
  change 0 < tailSpikeRatio β Δ ∧ 0 ≤ tailSpikeRatio β Δ*standardGaussianTail Δ ∧
    tailSpikeRatio β Δ * standardGaussianTail Δ ≤ 1/2 ∧
    |Real.log (tailSpikeRatio β Δ)-β*Δ^2/2| ≤ Real.log 4 at hc
  obtain ⟨hc,hα₀,hα₁,hl⟩ := hc
  have hlog := tail_spike_posterior_log_error hΔ hxpos hα₀ hα₁ hc hl
  change |tailSpikeNormalizedLog β Δ x - max (β-(x/Δ)^2) 0| ≤ (C+x)/(Δ^2/2) at hlog
  have hbound : (C+x)/(Δ^2/2) ≤ (C+K*Δ)/(Δ^2/2) :=
    div_le_div_of_nonneg_right (add_le_add_right hxK C) (by positivity)
  calc
    _ ≤ |tailSpikeNormalizedLog β Δ x-max (β-(x/Δ)^2) 0| +
        |max (β-(x/Δ)^2) 0-max (β-v) 0| := by
      rw [← show tailSpikeNormalizedLog β Δ x-max (β-(x/Δ)^2) 0 +
        (max (β-(x/Δ)^2) 0-max (β-v) 0) =
          tailSpikeNormalizedLog β Δ x-max (β-v) 0 by ring]
      exact abs_add_le _ _
    _ ≤ ε := by linarith only [hlog.trans hbound,hERR,hclose]

/-- For the varying law of the tail-conditioned observation, convergence
of the standardized posterior threshold in probability gives the paper's
positive-part limit for the averaged normalized log-likelihood. -/
theorem tailSpikeNormalizedLog_expectation_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ → Measure Ω) (hμ : ∀ Δ, IsProbabilityMeasure (μ Δ))
    (ξ : ℝ → Ω → ℝ) (hξ : ∀ Δ, Measurable (ξ Δ))
    {β v : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hv : 0 < v)
    (hprob : ∀ η > 0, Tendsto (fun Δ => (μ Δ).real
      {w | η < |ξ Δ w/Δ-Real.sqrt v|}) atTop (𝓝 0)) :
    Tendsto (fun Δ => ∫ w, tailSpikeNormalizedLog β Δ (ξ Δ w) ∂μ Δ)
      atTop (𝓝 (max (β-v) 0)) := by
  let B := β+4+|max (β-v) 0|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply tail_spike_expectation_tendsto atTop μ hμ _
    (fun Δ => (tailSpikeNormalizedLog_measurable β Δ).comp (hξ Δ)) hB
  · filter_upwards [tailSpikeNormalizedLog_eventually_bounded hβ₀ hβ₁] with Δ hb
    intro w
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add_left (hb (ξ Δ w)) _)
  · intro ε hε
    obtain ⟨η,hη,hwindow⟩ := tailSpikeNormalizedLog_window hβ₀ hβ₁ hv hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hprob η hη)
      (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    filter_upwards [hwindow] with Δ hΔ
    letI := hμ Δ
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w hw
    exact lt_of_not_ge (fun he => not_lt_of_ge (hΔ (ξ Δ w) he) hw)

open Lean in
run_cmd do
  for result in #[``standardGaussianTail_measurable, ``tailSpikeNormalizedLog_measurable,
      ``tailSpikeNormalizedLog_eventually_upper, ``tailSpikeNormalizedLog_eventually_bounded,
      ``tailSpikeNormalizedLog_window,
      ``tailSpikeNormalizedLog_expectation_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
