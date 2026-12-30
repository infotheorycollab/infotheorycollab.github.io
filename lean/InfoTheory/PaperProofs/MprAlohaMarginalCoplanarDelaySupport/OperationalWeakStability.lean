import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalDynamics
import Lean.Util.CollectAxioms

/-! Weak convergence and pointwise mass convergence of the queue laws. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- View the queue PMF as a probability measure on the discrete state space. -/
def mprQueueProbability {N : ℕ} (p : PMF (Fin N → ℕ)) :
    ProbabilityMeasure (Fin N → ℕ) := ⟨p.toMeasure, inferInstance⟩

private theorem mpr_pmf_tendsto_weak {N : ℕ}
    (ps : ℕ → PMF (Fin N → ℕ)) (π : PMF (Fin N → ℕ))
    (h : ∀ q, Tendsto (fun n => (ps n q).toReal) atTop (𝓝 (π q).toReal)) :
    Tendsto (fun n => mprQueueProbability (ps n)) atTop (𝓝 (mprQueueProbability π)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  change Tendsto (fun n => ∫ q, f q ∂(ps n).toMeasure) atTop (𝓝 (∫ q, f q ∂π.toMeasure))
  have hInt (p : PMF (Fin N → ℕ)) : Integrable (fun q => f q) p.toMeasure :=
    (integrable_const ‖f‖).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun q => f.norm_coe_le_norm q)
  have hsNorm (p : PMF (Fin N → ℕ)) :
      Summable (fun q => ‖(p q).toReal * f q‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun q => ?_) ((ENNReal.summable_toReal p.tsum_coe_ne_top).mul_right ‖f‖)
    rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm q) ENNReal.toReal_nonneg
  have hTV := SlottedAlohaThreeUserStability.aloha_pmf_total_variation_of_pointwise ps π h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa using hTV.mul_const ‖f‖)
  rw [PMF.integral_eq_tsum _ _ (hInt _), PMF.integral_eq_tsum _ _ (hInt _)]
  simp only [smul_eq_mul]
  rw [← (hsNorm (ps n)).of_norm.tsum_sub (hsNorm π).of_norm]
  have hbound (q : Fin N → ℕ) :
      ‖(ps n q).toReal * f q - (π q).toReal * f q‖ ≤
        |(ps n q).toReal - (π q).toReal| * ‖f‖ := by
    rw [← sub_mul, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm q) (abs_nonneg _)
  have hsum : Summable (fun q : Fin N → ℕ => |(ps n q).toReal - (π q).toReal| * ‖f‖) := by
    apply Summable.mul_right
    exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun q => by
        rcases le_total (ps n q).toReal (π q).toReal with hq | hq
        · rw [abs_of_nonpos (sub_nonpos.mpr hq)]
          linarith only [ENNReal.toReal_nonneg (a := ps n q)]
        · rw [abs_of_nonneg (sub_nonneg.mpr hq)]
          linarith only [ENNReal.toReal_nonneg (a := π q)])
      ((ENNReal.summable_toReal (ps n).tsum_coe_ne_top).add
        (ENNReal.summable_toReal π.tsum_coe_ne_top))
  have hns := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hbound hsum)

/-- The discrete atom formulation agrees with weak convergence from the empty queue. -/
theorem mpr_stableAt_iff_weak {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    mprStableAt C arrivals p hp ↔ ∃ ν : ProbabilityMeasure (Fin N → ℕ),
      Tendsto (fun n => mprQueueProbability (mprQueueIterate C arrivals p hp n))
        atTop (𝓝 ν) := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨mprQueueProbability π, mpr_pmf_tendsto_weak _ _ hπ⟩
  · rintro ⟨ν, hν⟩
    refine ⟨ν.toMeasure.toPMF, fun q => ?_⟩
    have hb := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      hν (E := {q}) (by simp)
    have hr := (ENNReal.continuousAt_toReal
      (measure_ne_top (ν : Measure (Fin N → ℕ)) {q})).tendsto.comp hb
    simpa only [mprQueueProbability, ProbabilityMeasure.coe_mk, Measure.toPMF_apply,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), Function.comp_def] using hr

open Lean Elab Command in
run_cmd do
  let declaration := ``mpr_stableAt_iff_weak
  let extra := (← Lean.collectAxioms declaration).filter
    (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
