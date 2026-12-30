import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeCriterion
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.ConcaveGainOrder
import Mathlib.Analysis.Convex.Deriv

/-! The inverse-gain stop-loss order used by the tail-spike test. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem inverse_gain_bounds {P s : ℝ} (hP : 0 < P) (hs : 0 ≤ s) :
    -1 ≤ -(1 + P*s)⁻¹ ∧ -(1 + P*s)⁻¹ ≤ 0 := by
  have ha : 1 ≤ 1 + P*s := le_add_of_nonneg_right (mul_nonneg hP.le hs)
  exact ⟨by simpa using neg_le_neg (inv_anti₀ zero_lt_one ha),
    neg_nonpos.mpr (inv_nonneg.mpr (zero_le_one.trans ha))⟩

private theorem inverse_gain_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ s ∂μ, 0 ≤ s) {P : ℝ} (hP : 0 < P) :
    Integrable (fun s => -(1+P*s)⁻¹) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [hμ] with s hs
  obtain ⟨hlo,hhi⟩ := inverse_gain_bounds hP hs
  rw [Real.norm_of_nonpos hhi]
  linarith

/-- Increasing concave gain order gives the correct ordering of the means
of the bounded inverse-gain scores. -/
theorem inverse_gain_mean_order (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hμ₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    (hI₁ : Integrable id μ₁) (hI₂ : Integrable id μ₂)
    (hcmp : ∀ a > 0, (∫ s, min s a ∂μ₂) ≤ ∫ s, min s a ∂μ₁)
    {P : ℝ} (hP : 0 < P) :
    (∫ s, -(1 + P*s)⁻¹ ∂μ₂) ≤ ∫ s, -(1 + P*s)⁻¹ ∂μ₁ := by
  let f := fun s : ℝ => 1 - (1 + P*s)⁻¹
  have hmon : MonotoneOn f (Ici 0) := by
    intro x hx y hy hxy
    have hx₀ : 0 ≤ x := hx
    have hpos : 0 < 1 + P*x := by positivity
    change 1 - (1+P*x)⁻¹ ≤ 1 - (1+P*y)⁻¹
    exact sub_le_sub_left (inv_anti₀ hpos
      (add_le_add (le_refl (1 : ℝ)) (mul_le_mul_of_nonneg_left hxy hP.le))) 1
  have hderiv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (P / (1 + P*x)^2) x := by
    have hp : 1 + P*x ≠ 0 := by positivity
    have hlin : HasDerivAt (fun s : ℝ => 1 + P*s) P x := by
      have h := (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul P)
      change HasDerivAt (fun s : ℝ => 1 + P*s) (0 + P*1) x at h
      simpa only [mul_one, zero_add] using h
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hlin.inv hp)
    change HasDerivAt f (0 - (-P / (1+P*x)^2)) x at h
    simpa only [neg_div, sub_neg_eq_add, zero_add] using h
  have hanti : AntitoneOn (deriv f) (interior (Ici 0)) := by
    intro x hx y hy hxy
    have hx₀ : 0 ≤ x := mem_Ici.mp (interior_subset hx)
    have hy₀ : 0 ≤ y := mem_Ici.mp (interior_subset hy)
    rw [(hderiv x hx₀).deriv, (hderiv y hy₀).deriv]
    gcongr
  have hconc : ConcaveOn ℝ (Ici 0) f :=
    hanti.concaveOn_of_deriv (convex_Ici 0)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (mem_Ici.mp (interior_subset hx))).differentiableAt.differentiableWithinAt)
  have hlip (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : f y - f x ≤ P*(y-x) := by
    have hy : 0 ≤ y := hx.trans hxy
    have hdx : 0 < 1 + P*x := by positivity
    have hdy : 0 < 1 + P*y := by positivity
    have he : f y - f x = P*(y-x)/((1+P*x)*(1+P*y)) := by
      dsimp [f]
      field_simp [hdx.ne', hdy.ne']
      <;> ring
    rw [he]
    apply div_le_self (mul_nonneg hP.le (sub_nonneg.mpr hxy))
    exact (one_mul (1 : ℝ)).symm.trans_le
      (mul_le_mul (le_add_of_nonneg_right (mul_nonneg hP.le hx))
        (le_add_of_nonneg_right (mul_nonneg hP.le hy)) zero_le_one hdx.le)
  have hmm := integral_le_of_gainTruncationOrder μ₁ μ₂ hμ₁ hμ₂ hI₁ hI₂ hcmp
    (f := f) (by simp [f]) hmon hconc hP.le hlip
  have he (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s) :
      (∫ s, f s ∂μ) = 1 + ∫ s, -(1+P*s)⁻¹ ∂μ := by
    change (∫ s, 1 + -(1+P*s)⁻¹ ∂μ) = _
    rw [integral_add (integrable_const _) (inverse_gain_integrable μ hμ hP)]
    simp
  rw [he μ₂ hμ₂, he μ₁ hμ₁] at hmm
  exact le_of_add_le_add_left hmm

/-- Failure of the inverse gains' stop-loss order occurs exactly when a
positive threshold yields the manuscript's strict weighted-tail test. -/
theorem tail_spike_order_test (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hμ₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    (hI₁ : Integrable id μ₁)
    (hcmp : ∀ a > 0, (∫ s, min s a ∂μ₂) ≤ ∫ s, min s a ∂μ₁)
    {P : ℝ} (hP : 0 < P) :
    (∃ c : ℝ, (∫ s, max (-(1+P*s)⁻¹ - c) 0 ∂μ₁) <
      (∫ s, max (-(1+P*s)⁻¹ - c) 0 ∂μ₂)) ↔
    ∃ a > 0, 0 < ∫ t in Ioi a, (P/(1+P*t)^2) * (μ₂.real (Ioi t) - μ₁.real (Ioi t)) := by
  have hI₂ := (integrable_and_mean_of_truncation_order μ₁ μ₂ hμ₁ hμ₂ hI₁ hcmp).1
  have hmean := inverse_gain_mean_order μ₁ μ₂ hμ₁ hμ₂ hI₁ hI₂ hcmp hP
  constructor
  · rintro ⟨c,hc⟩
    have hcn : c < 0 := by
      by_contra! h
      have hzero (μ : Measure ℝ) (hμ : ∀ᵐ s ∂μ, 0 ≤ s) :
          (∫ s, max (-(1+P*s)⁻¹ - c) 0 ∂μ) = 0 := by
        calc
          _ = ∫ _ : ℝ, (0 : ℝ) ∂μ := by
            apply integral_congr_ae
            filter_upwards [hμ] with s hs
            exact max_eq_right (sub_nonpos.mpr ((inverse_gain_bounds hP hs).2.trans h))
          _ = _ := by simp
      rw [hzero μ₁ hμ₁, hzero μ₂ hμ₂] at hc
      exact (lt_irrefl 0) hc
    have hcl : -1 < c := by
      by_contra! h
      have hright (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s) :
          (∫ s, max (-(1+P*s)⁻¹ - c) 0 ∂μ) = (∫ s, -(1+P*s)⁻¹ ∂μ) - c := by
        calc
          _ = ∫ s, -(1+P*s)⁻¹ - c ∂μ := by
            apply integral_congr_ae
            filter_upwards [hμ] with s hs
            exact max_eq_left (sub_nonneg.mpr (h.trans (inverse_gain_bounds hP hs).1))
          _ = _ := by
            rw [integral_sub (inverse_gain_integrable μ hμ hP) (integrable_const _)]
            simp
      rw [hright μ₁ hμ₁, hright μ₂ hμ₂] at hc
      exact (not_lt_of_ge (sub_le_sub_right hmean c)) hc
    let a := (((-c)⁻¹) - 1) / P
    have ha : 0 < a := div_pos (sub_pos.mpr
      ((one_lt_inv₀ (neg_pos.mpr hcn)).mpr (by linarith))) hP
    have han : (1 + P*a)⁻¹ = -c := by
      have he : 1 + P*a = (-c)⁻¹ := by
        dsimp [a]
        field_simp [hP.ne']
        <;> ring
      rw [he, inv_inv]
    refine ⟨a,ha,(tail_spike_survival_iff μ₁ μ₂ hμ₁ hμ₂ hP ha.le).mp ?_⟩
    have he (s : ℝ) :
        max (-(1+P*s)⁻¹-c) 0 = max ((1+P*a)⁻¹-(1+P*s)⁻¹) 0 := by
      rw [han]
      congr 1
      ring
    simpa only [he] using hc
  · rintro ⟨a,ha,h⟩
    refine ⟨-(1+P*a)⁻¹, ?_⟩
    have hh := (tail_spike_survival_iff μ₁ μ₂ hμ₁ hμ₂ hP ha.le).mpr h
    have he (s : ℝ) :
        max (-(1+P*s)⁻¹ - -(1+P*a)⁻¹) 0 = max ((1+P*a)⁻¹-(1+P*s)⁻¹) 0 := by
      congr 1
      ring
    simpa only [he] using hh

open Lean in
run_cmd do
  for result in #[``inverse_gain_mean_order, ``tail_spike_order_test] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
