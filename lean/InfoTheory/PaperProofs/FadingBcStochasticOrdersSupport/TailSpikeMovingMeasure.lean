import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Bounded convergence to a constant in probability, allowing the law
to depend on the threshold. -/

open Filter MeasureTheory Set
open scoped Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The expected value of a bounded random variable differs from a
constant by at most the tolerance plus the bound times the probability
of exceeding the tolerance. -/
theorem tail_spike_expectation_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) {y B ε : ℝ}
    (hf : Measurable f) (hB : ∀ w, |f w-y| ≤ B) (hε : 0 ≤ ε) :
    |(∫ w, f w ∂μ)-y| ≤ ε + B*μ.real {w | ε < |f w-y|} := by
  let s := {w | ε < |f w-y|}
  have hmeas : Measurable (fun w => f w-y) := hf.sub measurable_const
  have habs : Measurable (fun w => |f w-y|) := by
    simpa only [Real.norm_eq_abs] using hmeas.norm
  have hs : MeasurableSet s := measurableSet_lt measurable_const habs
  have hd : Integrable (fun w => f w-y) μ := by
    refine (integrable_const B).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [] with w
    simpa only [Real.norm_eq_abs] using hB w
  have hy : Integrable (fun _ : Ω => y) μ := integrable_const _
  have hi : Integrable f μ := by
    rw [← show (fun w => f w-y)+(fun _ => y) = f from funext fun w => sub_add_cancel _ _]
    exact hd.add hy
  have hsb : Integrable (s.indicator fun _ : Ω => B) μ := (integrable_const B).indicator hs
  have hb : Integrable (fun w => ε+s.indicator (fun _ : Ω => B) w) μ :=
    (integrable_const ε).add hsb
  have hle : ∀ w, ‖f w-y‖ ≤ ε+s.indicator (fun _ : Ω => B) w := by
    intro w
    by_cases hw : w ∈ s
    · rw [indicator_of_mem hw, Real.norm_eq_abs]
      exact (hB w).trans (le_add_of_nonneg_left hε)
    · rw [indicator_of_notMem hw, add_zero, Real.norm_eq_abs]
      exact le_of_not_gt hw
  have hint := integral_mono_ae hd.norm hb (Filter.Eventually.of_forall hle)
  have hn := norm_integral_le_integral_norm (μ := μ) (fun w => f w-y)
  rw [integral_sub hi hy, integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at hn
  rw [integral_add (integrable_const ε) hsb, integral_const, probReal_univ, one_smul,
    integral_indicator hs, setIntegral_const, smul_eq_mul, mul_comm (μ.real s) B] at hint
  exact hn.trans hint

/-- Uniformly bounded variables that converge in probability to a given
constant have expectations converging to that constant, even when the
underlying probability measure varies. -/
theorem tail_spike_expectation_tendsto {ι Ω : Type*} [MeasurableSpace Ω]
    (l : Filter ι) (μ : ι → Measure Ω) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (f : ι → Ω → ℝ) {y B : ℝ} (hf : ∀ i, Measurable (f i)) (hB : 0 ≤ B)
    (hb : ∀ᶠ i in l, ∀ w, |f i w-y| ≤ B)
    (hprob : ∀ ε > 0,
      Tendsto (fun i => (μ i).real {w | ε < |f i w-y|}) l (𝓝 0)) :
    Tendsto (fun i => ∫ w, f i w ∂μ i) l (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hc := hprob (ε/2) (half_pos he)
  have hd := ((tendsto_order.1 hc).2 _ (show 0 < ε/(2*(B+1)) by positivity))
  filter_upwards [hb, hd] with i hi hp
  letI := hμ i
  rw [Real.dist_eq]
  have hm := tail_spike_expectation_error (μ i) (f i) (ε := ε/2) (hf i) hi (half_pos he).le
  have hq : 0 ≤ (μ i).real {w | ε/2 < |f i w-y|} := ENNReal.toReal_nonneg
  have hh := (lt_div_iff₀ (show 0 < 2*(B+1) by positivity)).mp hp
  nlinarith only [hm, hh, hq]

open Lean in
run_cmd do
  for result in #[``tail_spike_expectation_error, ``tail_spike_expectation_tendsto] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
