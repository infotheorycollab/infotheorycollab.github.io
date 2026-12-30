import Mathlib.MeasureTheory.Integral.DominatedConvergence
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.ReverseLaplace

/-! The post-observation sine bias moment and its large-power limit. -/

open Filter MeasureTheory
open scoped Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The bias second moment divided by ε²/2 for frequency √(uK). -/
noncomputable def sineMoment (u K s : ℝ) : ℝ :=
  Real.exp (-(u*K/(1+s*K))) * (1 - Real.exp (-(2*(u*K-u*K/(1+s*K)))))

theorem sineMoment_bounds {u K s : ℝ} (hu : 0 < u) (hK : 0 ≤ K) (hs : 0 ≤ s) :
    0 ≤ sineMoment u K s ∧ sineMoment u K s ≤ 1 := by
  have h : u*K/(1+s*K) ≤ u*K :=
    div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
  have hx := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (show 0 ≤ 2*(u*K-u*K/(1+s*K)) by linarith))
  have hy := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (show 0 ≤ u*K/(1+s*K) by positivity))
  exact ⟨mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hx),
    mul_le_one₀ hy (sub_nonneg.mpr hx) (sub_le_self _ (Real.exp_nonneg _))⟩

theorem sineMoment_tendsto {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) :
    Tendsto (fun K => sineMoment u K s) atTop (𝓝 (reverseProbe u s)) := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa [sineMoment,reverseProbe] using
      (tendsto_const_nhds (f := atTop) (x := (0 : ℝ)) : Tendsto (fun _ : ℝ => 0) atTop (𝓝 0))
  have hv : Tendsto (fun K : ℝ => u*K/(1+s*K)) atTop (𝓝 (u/s)) := by
    have hd : Tendsto (fun K : ℝ => K⁻¹+s) atTop (𝓝 s) := by
      simpa using (tendsto_inv_atTop_zero.add_const s)
    refine ((tendsto_const_nhds (x := u)).div hd hs.ne').congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
    dsimp
    field_simp
    <;> ring
  have he : Tendsto (fun K : ℝ => Real.exp (-(2*u*K))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (show 0 < 2*u by positivity))
  have he' : Tendsto (fun K : ℝ => Real.exp (-(2*(u*K-u*K/(1+s*K))))) atTop (𝓝 0) := by
    have ht := he.mul (hv.const_mul 2).rexp
    rw [zero_mul] at ht
    refine ht.congr fun K => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  simpa only [sineMoment,reverseProbe,if_pos hs,neg_div,sub_zero,mul_one] using
    hv.neg.rexp.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub he')

theorem sineMoment_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ s ∂μ, 0 ≤ s) {u K : ℝ} (hu : 0 < u) (hK : 0 ≤ K) :
    Integrable (sineMoment u K) μ := by
  have hm : Measurable (sineMoment u K) := by unfold sineMoment; fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards [hs] with s h
  have hb := sineMoment_bounds hu hK h
  rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
  exact hb.2

theorem sineMoment_average_tendsto (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ s ∂μ, 0 ≤ s) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun K : ℝ => ∫ s, sineMoment u K s ∂μ) atTop
      (𝓝 (∫ s, reverseProbe u s ∂μ)) := by
  have hm (K : ℝ) : Measurable (sineMoment u K) := by unfold sineMoment; fun_prop
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (.of_forall fun K => (hm K).aestronglyMeasurable) ?_ (integrable_const _)
    (hs.mono fun _ h => sineMoment_tendsto hu h)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with K hK
  filter_upwards [hs] with s h
  have hb := sineMoment_bounds hu hK h
  rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
  exact hb.2

open Lean in
run_cmd do
  for result in #[``sineMoment, ``sineMoment_bounds, ``sineMoment_tendsto,
      ``sineMoment_integrable, ``sineMoment_average_tendsto] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
