import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Lean.Util.CollectAxioms

/-! Stationary rate balance using bounded queue truncations. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private def queueCutoff (n q : ℕ) : ℝ := min (q : ℝ) (n : ℝ)

private theorem queueCutoff_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {Q : Ω → ℕ} (hQ : Measurable Q) (n : ℕ) :
    Integrable (fun z => queueCutoff n (Q z)) μ := by
  have hm : Measurable (queueCutoff n) := .of_discrete
  apply (integrable_const (n : ℝ)).mono' (hm.comp hQ).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    change |min (Q z : ℝ) (n : ℝ)| ≤ (n : ℝ)
    rw [abs_of_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact min_le_right _ _

private theorem queue_increment_mean_zero_of_cutoffs {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Q Qnext : Ω → ℕ) (hQ : Measurable Q) (hnext : Measurable Qnext)
    (hcut : ∀ n, (∫ z, queueCutoff n (Qnext z) ∂μ) = ∫ z, queueCutoff n (Q z) ∂μ)
    (hint : Integrable (fun z => (Qnext z : ℝ) - (Q z : ℝ)) μ) :
    ∫ z, (Qnext z : ℝ) - (Q z : ℝ) ∂μ = 0 := by
  let F := fun (n : ℕ) z => queueCutoff n (Qnext z) - queueCutoff n (Q z)
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have hm : Measurable (queueCutoff n) := .of_discrete
    exact ((hm.comp hnext).sub (hm.comp hQ)).aestronglyMeasurable
  have hbound (n : ℕ) (z : Ω) : ‖F n z‖ ≤ ‖(Qnext z : ℝ) - (Q z : ℝ)‖ := by
    have h := abs_min_sub_min_le_max (Qnext z : ℝ) (n : ℝ) (Q z : ℝ) (n : ℝ)
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg ((Qnext z : ℝ) - (Q z : ℝ)))] at h
    simpa only [F, queueCutoff, Real.norm_eq_abs] using h
  have hlim (z : Ω) : Tendsto (fun n => F n z) atTop (𝓝 ((Qnext z : ℝ) - (Q z : ℝ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Qnext z), eventually_ge_atTop (Q z)] with n hn hq
    have hn' : (Qnext z : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hq' : (Q z : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq
    simp [F, queueCutoff, min_eq_left hn', min_eq_left hq']
  have ht : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 (∫ z, (Qnext z : ℝ) - (Q z : ℝ) ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun z => ‖(Qnext z : ℝ) - (Q z : ℝ)‖)
      (Eventually.of_forall hFm) (Eventually.of_forall fun n => ae_of_all _ (hbound n)) hint.norm (ae_of_all _ hlim)
  have hzero (n : ℕ) : (∫ z, F n z ∂μ) = 0 := by
    change (∫ z, queueCutoff n (Qnext z) - queueCutoff n (Q z) ∂μ) = 0
    rw [integral_sub (queueCutoff_integrable μ hnext n) (queueCutoff_integrable μ hQ n), hcut n, sub_self]
  have htzero : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun n => (hzero n).symm)
  exact tendsto_nhds_unique ht htzero

/-- Identically distributed queues have mean increment zero whenever the
increment is integrable, without requiring the queues themselves to be. -/
theorem stationary_nat_queue_increment_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Q Qnext : Ω → ℕ) (hQ : Measurable Q) (hnext : Measurable Qnext)
    (hstat : μ.map Qnext = μ.map Q)
    (hint : Integrable (fun z => (Qnext z : ℝ) - (Q z : ℝ)) μ) :
    ∫ z, (Qnext z : ℝ) - (Q z : ℝ) ∂μ = 0 := by
  refine queue_increment_mean_zero_of_cutoffs μ Q Qnext hQ hnext (fun n => ?_) hint
  have hm : Measurable (queueCutoff n) := .of_discrete
  rw [← integral_map hnext.aemeasurable hm.aestronglyMeasurable, hstat,
    integral_map hQ.aemeasurable hm.aestronglyMeasurable]

/-- Scalar stationary rate balance for an arrival-minus-departure update. -/
theorem stationary_nat_queue_rate_balance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Q Qnext : Ω → ℕ) (A D : Ω → ℝ)
    (hQ : Measurable Q) (hnext : Measurable Qnext) (hstat : μ.map Qnext = μ.map Q)
    (hA : Integrable A μ) (hD : Integrable D μ)
    (hupdate : ∀ᵐ z ∂μ, (Qnext z : ℝ) = (Q z : ℝ) - D z + A z) :
    (∫ z, D z ∂μ) = ∫ z, A z ∂μ := by
  have hd : (fun z => (Qnext z : ℝ) - (Q z : ℝ)) =ᵐ[μ] (fun z => A z - D z) := by
    filter_upwards [hupdate] with z hz
    rw [hz]
    ring
  have hi : Integrable (fun z => (Qnext z : ℝ) - (Q z : ℝ)) μ := (hA.sub hD).congr hd.symm
  have hz := stationary_nat_queue_increment_mean_zero μ Q Qnext hQ hnext hstat hi
  rw [integral_congr_ae hd, integral_sub hA hD] at hz
  linarith only [hz]

open Lean Elab Command in
run_cmd do
  for n in [``stationary_nat_queue_increment_mean_zero, ``stationary_nat_queue_rate_balance] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
