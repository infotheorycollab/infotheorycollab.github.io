import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryPosterior
import Mathlib.Probability.Kernel.CondDistrib

/-! The normalized history statistic has the same joint law as a single Gaussian
observation and preserves posterior risks and information. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Replacing the history by its normalized statistic gives the actual single-probe joint law. -/
theorem relayProbeHistoryJoint_map_statistic {n j : ℕ} (hj : 0 < j)
    (μ : Measure (V n)) [IsProbabilityMeasure μ] {t u : ℝ}
    (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u) :
    (relayProbeHistoryJoint j μ u).map (fun p => (p.1, relayProbeHistoryStatistic p.2)) =
      awgnJoint μ t := by
  let P := relayProbeHistoryNoise n j
  let T : (Fin j → V n) → V n := relayProbeHistoryStatistic
  let Y (p : V n × (Fin j → V n)) := (p.1, T p.2)
  let A (p : V n × (Fin j → V n)) := (p.1, fun i => u • p.1 + p.2 i)
  let B (p : V n × V n) := (p.1, Real.sqrt t • p.1 + p.2)
  have hY : Measurable Y :=
    measurable_fst.prodMk (measurable_relayProbeHistoryStatistic.comp measurable_snd)
  have hA : Measurable A := measurable_relayProbeHistoryShift u
  have hB : Measurable B :=
    measurable_fst.prodMk (((measurable_const (a := Real.sqrt t)).smul measurable_fst).add measurable_snd)
  change ((μ.prod P).map A).map Y = (μ.prod (gam n 1)).map B
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hFYA : Measurable (fun p => F ((Y ∘ A) p)) := hF.comp (hY.comp hA)
  have hFB : Measurable (fun p => F (B p)) := hF.comp hB
  rw [Measure.map_map hY hA, lintegral_map hF (hY.comp hA), lintegral_map hF hB,
    lintegral_prod _ hFYA.aemeasurable, lintegral_prod _ hFB.aemeasurable]
  refine lintegral_congr fun z => ?_
  let C (a : Fin j → V n) := T (fun i => u • z + a i)
  let D (g : V n) := Real.sqrt t • z + g
  have hC : Measurable C :=
    measurable_relayProbeHistoryStatistic.comp (Measurable.of_eval fun i =>
      (measurable_const (a := u • z)).add (measurable_pi_apply i))
  have hD : Measurable D := measurable_const.add measurable_id
  have hStat : P.map C = (gam n 1).map D := by
    rw [show D = (fun g => (Real.sqrt (j : ℝ) * u) • z + g) by simp [D, hu]]
    exact relayProbeHistoryStatistic_observationLaw hj u z
  change (∫⁻ a, F (z, C a) ∂P) = ∫⁻ g, F (z, D g) ∂(gam n 1)
  have hFz : Measurable (fun a : V n => F (z, a)) := hF.comp measurable_prodMk_left
  rw [← lintegral_map hFz hC, hStat, lintegral_map hFz hD]

theorem relayProbeHistoryMarg_map_statistic {n j : ℕ} (hj : 0 < j)
    (μ : Measure (V n)) [IsProbabilityMeasure μ] {t u : ℝ}
    (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u) :
    ((relayProbeHistoryJoint j μ u).map Prod.snd).map relayProbeHistoryStatistic =
      awgnMarg μ t := by
  have hY : Measurable (fun p : V n × (Fin j → V n) => (p.1, relayProbeHistoryStatistic p.2)) :=
    measurable_fst.prodMk (measurable_relayProbeHistoryStatistic.comp measurable_snd)
  rw [awgnMarg, ← relayProbeHistoryJoint_map_statistic hj μ hu,
    Measure.map_map measurable_relayProbeHistoryStatistic measurable_snd,
    Measure.map_map measurable_snd hY]
  rfl

/-- Any measurable statistic of the posterior has the same average before and after
the history is compressed to its sufficient statistic. -/
theorem relayProbeHistory_lintegral_posterior {n j : ℕ} (hj : 0 < j)
    (μ : Measure (V n)) [IsProbabilityMeasure μ] {t u : ℝ}
    (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u) {F : V n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a, F (relayProbeHistoryStatistic a) ∂((relayProbeHistoryJoint j μ u).map Prod.snd)) =
      ∫⁻ a, F a ∂(awgnMarg μ t) := by
  rw [← lintegral_map hF measurable_relayProbeHistoryStatistic,
    relayProbeHistoryMarg_map_statistic hj μ hu]

theorem relayProbeHistory_sqrt_snr (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Real.sqrt ((j : ℝ) * u ^ 2) = Real.sqrt (j : ℝ) * u := by
  rw [Real.sqrt_mul (Nat.cast_nonneg j), Real.sqrt_sq_eq_abs, abs_of_nonneg hu]

/-- An estimator evaluated on the normalized statistic has the same quadratic
risk as on the single probe, with no change of input law. -/
theorem relayProbeHistory_sqError_statistic {n j : ℕ} (hj : 0 < j)
    (μ : Measure (V n)) [IsProbabilityMeasure μ] {t u : ℝ}
    (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u) {est : V n → V n} (hEst : Measurable est) :
    (∫ p, nsq (p.1 - est (relayProbeHistoryStatistic p.2)) ∂(relayProbeHistoryJoint j μ u)) =
      ∫ p, nsq (p.1 - est p.2) ∂(awgnJoint μ t) := by
  have hY : Measurable (fun p : V n × (Fin j → V n) => (p.1, relayProbeHistoryStatistic p.2)) :=
    measurable_fst.prodMk (measurable_relayProbeHistoryStatistic.comp measurable_snd)
  have hCost : Measurable (fun p : V n × V n => nsq (p.1 - est p.2)) :=
    measurable_nsq.comp (measurable_fst.sub (hEst.comp measurable_snd))
  rw [← relayProbeHistoryJoint_map_statistic hj μ hu,
    integral_map hY.aemeasurable hCost.aestronglyMeasurable]

/-- Every integrable posterior expectation given the history can be computed from its
normalized statistic. In particular this applies to the conditional mean of the input. -/
theorem relayProbeHistory_condExp_statistic {n j : ℕ} (hj : 0 < j)
    (μ : Measure (V n)) [IsProbabilityMeasure μ] {t u : ℝ}
    (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {f : V n → B} (hf : StronglyMeasurable f)
    (hInt : Integrable (fun p => f p.1) (relayProbeHistoryJoint j μ u)) :
    let J := relayProbeHistoryJoint j μ u
    let m := (inferInstance : MeasurableSpace (Fin j → V n)).comap
      (Prod.snd : V n × (Fin j → V n) → (Fin j → V n))
    J[fun p => f p.1 | m] =ᵐ[J] fun p => ∫ z, f z ∂awgnPosterior μ t (relayProbeHistoryStatistic p.2) := by
  let J := relayProbeHistoryJoint j μ u
  haveI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (measurable_relayProbeHistoryShift u).aemeasurable).2
      inferInstance
  have hJ : J.map Prod.swap = (J.map Prod.snd) ⊗ₘ relayProbeHistoryPosterior μ t := by
    rw [relayProbeHistoryJoint_swap_eq_posterior hj μ hu, relayProbeHistoryMarg_eq_withDensity hj μ hu]
  have hK := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := J)
    measurable_snd measurable_fst hJ
  have hKPull := ae_of_ae_map measurable_snd.aemeasurable hK
  refine (condExp_ae_eq_integral_condDistrib measurable_snd measurable_fst.aemeasurable hf hInt).trans ?_
  filter_upwards [hKPull] with p hp
  rw [hp, relayProbeHistoryPosterior, Kernel.comap_apply]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
