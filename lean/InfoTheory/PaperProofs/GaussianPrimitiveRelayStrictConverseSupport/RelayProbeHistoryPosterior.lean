import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryJoint
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbePosterior

/-! A finite Gaussian probe history and its normalized statistic have the same posterior. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The marginal density of the history relative to independent standard Gaussian noise. -/
noncomputable def relayProbeHistoryMargRatio {n j : ℕ} (μ : Measure (V n)) (t : ℝ)
    (a : Fin j → V n) : ℝ≥0∞ :=
  let T := relayProbeHistoryStatistic a
  awgnMargDensity μ t T / ENNReal.ofReal (gd 1 T)

theorem measurable_relayProbeHistoryMargRatio {n j : ℕ}
    (μ : Measure (V n)) [IsFiniteMeasure μ] (t : ℝ) :
    Measurable (relayProbeHistoryMargRatio (j := j) μ t) :=
  ((measurable_awgnMargDensity μ t).comp measurable_relayProbeHistoryStatistic).div
    (((measurable_gd 1).comp measurable_relayProbeHistoryStatistic).ennreal_ofReal)

private theorem relayProbeHistoryRatio_factor {n j : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] {t u : ℝ}
    (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u) (a : Fin j → V n) (z : V n) :
    relayProbeHistoryRatio u z a = relayProbeHistoryMargRatio μ t a *
      awgnPosteriorRatio μ t (relayProbeHistoryStatistic a) z := by
  let T := relayProbeHistoryStatistic a
  let d := awgnMargDensity μ t T
  let g := ENNReal.ofReal (gd 1 T)
  let l := ENNReal.ofReal (gd 1 (T - Real.sqrt t • z))
  have hd : d ≠ 0 := (awgnMargDensity_pos μ t T).ne'
  have hdTop : d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (awgnMargDensity_le μ t T)
  rw [relayProbeHistoryRatio, ← hu, ENNReal.ofReal_div_of_pos (gd_pos zero_lt_one _)]
  change l / g = d / g * (l / d)
  simp only [div_eq_mul_inv]
  calc
    l * g⁻¹ = 1 * (l * g⁻¹) := (one_mul _).symm
    _ = (d * d⁻¹) * (l * g⁻¹) := by rw [ENNReal.mul_inv_cancel hd hdTop]
    _ = d * g⁻¹ * (l * d⁻¹) := by ac_rfl

/-- The actual posterior given the history is the ordinary Gaussian posterior
evaluated at the normalized statistic. -/
noncomputable def relayProbeHistoryPosterior {n j : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ) :
    Kernel (Fin j → V n) (V n) :=
  (awgnPosterior μ t).comap relayProbeHistoryStatistic measurable_relayProbeHistoryStatistic

instance {n j : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ) :
    IsMarkovKernel (relayProbeHistoryPosterior (j := j) μ t) := by
  unfold relayProbeHistoryPosterior
  infer_instance

theorem measurable_relayProbeHistoryPosteriorRatio {n j : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ) :
    Measurable (Function.uncurry
      (fun (a : Fin j → V n) z => awgnPosteriorRatio μ t (relayProbeHistoryStatistic a) z)) := by
  let T (p : (Fin j → V n) × V n) := (relayProbeHistoryStatistic p.1, p.2)
  have hT : Measurable T :=
    (measurable_relayProbeHistoryStatistic.comp measurable_fst).prodMk measurable_snd
  change Measurable (Function.uncurry (awgnPosteriorRatio μ t) ∘ T)
  exact (measurable_awgnPosteriorRatio μ t).comp hT

theorem relayProbeHistoryPosterior_eq_withDensity {n j : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ) :
    relayProbeHistoryPosterior (j := j) μ t =
      (Kernel.const (Fin j → V n) μ).withDensity
        (fun a z => awgnPosteriorRatio μ t (relayProbeHistoryStatistic a) z) := by
  have hMeas := measurable_relayProbeHistoryPosteriorRatio (j := j) μ t
  ext a s hs
  rw [relayProbeHistoryPosterior, Kernel.comap_apply, awgnPosterior_apply,
    Kernel.withDensity_apply _ hMeas, Kernel.const_apply]

set_option maxHeartbeats 650000 in
/-- Integrating the posterior against the history density recovers the actual joint law. -/
theorem relayProbeHistoryJoint_swap_eq_posterior {n j : ℕ} (hj : 0 < j)
    (μ : Measure (V n)) [IsProbabilityMeasure μ] {t u : ℝ}
    (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u) :
    (relayProbeHistoryJoint j μ u).map Prod.swap =
      ((relayProbeHistoryNoise n j).withDensity (relayProbeHistoryMargRatio μ t)) ⊗ₘ
        relayProbeHistoryPosterior μ t := by
  let P := relayProbeHistoryNoise n j
  let h := relayProbeHistoryMargRatio (j := j) μ t
  let g (a : Fin j → V n) (z : V n) := awgnPosteriorRatio μ t (relayProbeHistoryStatistic a) z
  have hh : Measurable h := measurable_relayProbeHistoryMargRatio μ t
  have hg : Measurable (Function.uncurry g) := measurable_relayProbeHistoryPosteriorRatio μ t
  haveI hgSFinite : IsSFiniteKernel ((Kernel.const (Fin j → V n) μ).withDensity g) := by
    rw [← relayProbeHistoryPosterior_eq_withDensity]
    infer_instance
  rw [relayProbeHistoryJoint_eq_withDensity hj, relayProbeHistoryPosterior_eq_withDensity,
    Measure.withDensity_compProd_withDensity hh hg, Measure.compProd_const]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hFS : Measurable (fun p : V n × (Fin j → V n) => F p.swap) :=
    hF.comp measurable_swap
  have hHg : Measurable (fun p : (Fin j → V n) × V n => h p.1 * g p.1 p.2) :=
    (hh.comp measurable_fst).mul hg
  rw [lintegral_map hF measurable_swap, lintegral_withDensity_eq_lintegral_mul _
    (measurable_relayProbeHistoryRatio u) hFS,
    lintegral_withDensity_eq_lintegral_mul _ hHg hF]
  calc
    _ = ∫⁻ p : V n × (Fin j → V n), h p.2 * g p.2 p.1 * F p.swap ∂(μ.prod P) :=
      lintegral_congr fun p => by
        change relayProbeHistoryRatio u p.1 p.2 * F p.swap = _
        rw [relayProbeHistoryRatio_factor μ hu]
    _ = _ := lintegral_prod_swap (μ := P) (ν := μ) (fun p => h p.1 * g p.1 p.2 * F p)

/-- The density in the disintegration is the actual history marginal. -/
theorem relayProbeHistoryMarg_eq_withDensity {n j : ℕ} (hj : 0 < j)
    (μ : Measure (V n)) [IsProbabilityMeasure μ] {t u : ℝ}
    (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u) :
    (relayProbeHistoryJoint j μ u).map Prod.snd =
      (relayProbeHistoryNoise n j).withDensity (relayProbeHistoryMargRatio μ t) := by
  have h := congrArg Measure.fst (relayProbeHistoryJoint_swap_eq_posterior hj μ hu)
  let T : (Fin j → V n) → V n := relayProbeHistoryStatistic
  let D (a : V n) := awgnMargDensity μ t a / ENNReal.ofReal (gd 1 a)
  have hD : Measurable D := (measurable_awgnMargDensity μ t).div (measurable_gd 1).ennreal_ofReal
  haveI : IsProbabilityMeasure
      ((relayProbeHistoryNoise n j).withDensity (relayProbeHistoryMargRatio μ t)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    change (∫⁻ a, D (T a) ∂(relayProbeHistoryNoise n j)) = 1
    rw [← lintegral_map hD measurable_relayProbeHistoryStatistic,
      relayProbeHistoryNoise, relayProbeHistoryStatistic_gaussian n hj, gam_eq_withDensity zero_lt_one,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gd 1).ennreal_ofReal hD]
    have hFactor (a : V n) : ENNReal.ofReal (gd 1 a) * D a = awgnMargDensity μ t a := by
      let g := ENNReal.ofReal (gd 1 a)
      have hg : g ≠ 0 := (ENNReal.ofReal_pos.mpr (gd_pos zero_lt_one a)).ne'
      change g * (awgnMargDensity μ t a / g) = awgnMargDensity μ t a
      rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel hg ENNReal.ofReal_ne_top, mul_one]
    haveI : IsProbabilityMeasure (awgnMarg μ t) := by
      have hT : Measurable (fun p : V n × V n => (p.1, Real.sqrt t • p.1 + p.2)) :=
        measurable_fst.prodMk (((measurable_const (a := Real.sqrt t)).smul measurable_fst).add measurable_snd)
      haveI : IsProbabilityMeasure (awgnJoint μ t) :=
        (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
      exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    have hMass : awgnMarg μ t Set.univ = 1 := measure_univ
    rw [awgnMarg_eq_withDensity μ t, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hMass
    exact (lintegral_congr hFactor).trans hMass
  rw [Measure.fst_compProd] at h
  have hSwap : Prod.fst ∘ (Prod.swap : V n × (Fin j → V n) → (Fin j → V n) × V n) =
      Prod.snd := rfl
  rw [Measure.fst, Measure.map_map measurable_fst measurable_swap, hSwap] at h
  exact h

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
