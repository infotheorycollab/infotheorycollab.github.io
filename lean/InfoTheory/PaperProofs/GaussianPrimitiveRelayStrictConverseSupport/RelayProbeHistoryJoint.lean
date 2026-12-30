import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryLaw
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! The joint law of the input and its finite independent Gaussian probe history. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The noise-only history has independent standard Gaussian coordinates. -/
noncomputable def relayProbeHistoryNoise (n j : ℕ) : Measure (Fin j → V n) :=
  Measure.pi fun _ : Fin j => gam n 1

instance (n j : ℕ) : IsProbabilityMeasure (relayProbeHistoryNoise n j) := by
  unfold relayProbeHistoryNoise
  infer_instance

/-- The density of the history given the input, relative to the noise-only history. -/
noncomputable def relayProbeHistoryRatio {n j : ℕ} (u : ℝ) (z : V n) (a : Fin j → V n) :
    ℝ≥0∞ :=
  let T := relayProbeHistoryStatistic a
  ENNReal.ofReal (gd 1 (T - (Real.sqrt (j : ℝ) * u) • z) / gd 1 T)

theorem measurable_relayProbeHistoryRatio {n j : ℕ} (u : ℝ) :
    Measurable (Function.uncurry (relayProbeHistoryRatio (n := n) (j := j) u)) := by
  let T : (V n × (Fin j → V n)) → V n := relayProbeHistoryStatistic ∘ Prod.snd
  have hT : Measurable T := measurable_relayProbeHistoryStatistic.comp measurable_snd
  have hZ : Measurable (fun p : V n × (Fin j → V n) => (Real.sqrt (j : ℝ) * u) • p.1) :=
    (measurable_const (a := Real.sqrt (j : ℝ) * u)).smul measurable_fst
  exact (((measurable_gd 1).comp (hT.sub hZ)).div
    ((measurable_gd 1).comp hT)).ennreal_ofReal

/-- The conditional history law, with all observed probes shifted by the input. -/
noncomputable def relayProbeHistoryKernel {n j : ℕ} (u : ℝ) : Kernel (V n) (Fin j → V n) :=
  (Kernel.const (V n) (relayProbeHistoryNoise n j)).withDensity (relayProbeHistoryRatio u)

theorem relayProbeHistoryKernel_apply {n j : ℕ} (hj : 0 < j) (u : ℝ) (z : V n) :
    relayProbeHistoryKernel u z = (relayProbeHistoryNoise n j).map (fun a i => u • z + a i) := by
  rw [relayProbeHistoryKernel, Kernel.withDensity_apply _ (measurable_relayProbeHistoryRatio u),
    Kernel.const_apply]
  exact (relayProbeHistory_map_eq_withDensity hj u z).symm

theorem relayProbeHistoryKernel_isMarkov {n j : ℕ} (hj : 0 < j) (u : ℝ) :
    IsMarkovKernel (relayProbeHistoryKernel (n := n) (j := j) u) := by
  refine ⟨fun z => ?_⟩
  rw [relayProbeHistoryKernel_apply hj u z]
  have hShift : Measurable (fun (a : Fin j → V n) i => u • z + a i) :=
    Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply i)
  exact (Measure.isProbabilityMeasure_map_iff hShift.aemeasurable).2 inferInstance

/-- Generate the history by sampling independent noise and shifting all coordinates
by the same input. The first coordinate records the input. -/
noncomputable def relayProbeHistoryJoint {n : ℕ} (j : ℕ) (μ : Measure (V n)) (u : ℝ) :
    Measure (V n × (Fin j → V n)) :=
  (μ.prod (relayProbeHistoryNoise n j)).map (fun p => (p.1, fun i => u • p.1 + p.2 i))

theorem measurable_relayProbeHistoryShift {n j : ℕ} (u : ℝ) :
    Measurable (fun p : V n × (Fin j → V n) => (p.1, fun i => u • p.1 + p.2 i)) :=
  measurable_fst.prodMk (Measurable.of_eval fun i =>
    ((measurable_const (a := u)).smul measurable_fst).add ((measurable_pi_apply i).comp measurable_snd))

theorem relayProbeHistoryJoint_eq_compProd {n j : ℕ} (hj : 0 < j)
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (u : ℝ) :
    relayProbeHistoryJoint j μ u = μ ⊗ₘ relayProbeHistoryKernel u := by
  haveI := relayProbeHistoryKernel_isMarkov (n := n) hj u
  let A (p : V n × (Fin j → V n)) := (p.1, fun i => u • p.1 + p.2 i)
  have hA : Measurable A := measurable_relayProbeHistoryShift u
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hFA : Measurable (fun p => F (A p)) := hF.comp hA
  rw [relayProbeHistoryJoint, lintegral_map hF hA,
    lintegral_prod _ hFA.aemeasurable, Measure.lintegral_compProd hF]
  refine lintegral_congr fun z => ?_
  rw [relayProbeHistoryKernel_apply hj u z]
  have hShift : Measurable (fun (a : Fin j → V n) i => u • z + a i) :=
    Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply i)
  exact (lintegral_map (hF.comp measurable_prodMk_left) hShift).symm

theorem relayProbeHistoryJoint_eq_withDensity {n j : ℕ} (hj : 0 < j)
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (u : ℝ) :
    relayProbeHistoryJoint j μ u =
      (μ.prod (relayProbeHistoryNoise n j)).withDensity
        (Function.uncurry (relayProbeHistoryRatio u)) := by
  haveI : IsMarkovKernel ((Kernel.const (V n) (relayProbeHistoryNoise n j)).withDensity
      (relayProbeHistoryRatio u)) := relayProbeHistoryKernel_isMarkov hj u
  rw [relayProbeHistoryJoint_eq_compProd hj, relayProbeHistoryKernel, ← Measure.compProd_const]
  exact Measure.compProd_withDensity (measurable_relayProbeHistoryRatio u)

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
