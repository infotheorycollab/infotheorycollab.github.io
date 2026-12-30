import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.BlockPredictionLoss
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.GaussianSourceModes

/-! Passage from conditional-mean prediction to arbitrary measurable decoders. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

theorem macRandomized_source_memLp {n : ℕ} {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] (ρ : ℝ) (i : Fin 2) :
    MemLp (fun z : MacLatents n × MacSeeds R => macSource ρ i z.1) 2
      (macRandomizedLaw n seedLaw) := by
  simpa only [macSource_eq_linear, Function.comp_def] using
    ((macLinear_gaussian (n := n) (macSourceWeights ρ i)).memLp_two.comp_measurePreserving
      (macRandomizedLaw_fst_preserving n seedLaw))

theorem macRandomized_prediction_le_distortion {n : ℕ} (hn : 0 < n)
    {R : Fin 2 → Type*} [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] (code : RandomizedGaussianMacCode n R)
    (ρ : ℝ) (i : Fin 2) (hDist : code.distortion seedLaw ρ i ≠ ⊤) :
    blockPredictionLoss (macRandomizedLaw n seedLaw) (MeasurableSpace.comap (code.output ρ) inferInstance) (fun z => macSource ρ i z.1) ≤
      (code.distortion seedLaw ρ i).toReal := by
  dsimp only
  let μ := macRandomizedLaw n seedLaw
  let X : MacLatents n × MacSeeds R → MacBlock n := fun z => macSource ρ i z.1
  let G : MacLatents n × MacSeeds R → MacBlock n := code.decode i ∘ code.output ρ
  have hm : MeasurableSpace.comap (code.output ρ) inferInstance ≤
      (inferInstance : MeasurableSpace (MacLatents n × MacSeeds R)) :=
    (code.measurable_output ρ).comap_le
  have hG : Measurable G := (code.measurable_decode i).comp (code.measurable_output ρ)
  have hGObs : StronglyMeasurable[MeasurableSpace.comap (code.output ρ) inferInstance] G :=
    ((code.measurable_decode i).comp
      (Measurable.of_comap_le le_rfl : @Measurable _ _
        (MeasurableSpace.comap (code.output ρ) inferInstance) _ (code.output ρ))).stronglyMeasurable
  have hX : MemLp X 2 μ := macRandomized_source_memLp seedLaw ρ i
  have hErrMeas : Measurable (X - G) :=
    ((macSource_measurable ρ i).comp measurable_fst).sub hG
  have hFin : (∫⁻ z, ENNReal.ofReal (‖X z - G z‖ ^ 2) ∂μ) ≠ ⊤ := by
    intro hInfinite
    apply hDist
    change (∫⁻ z, ENNReal.ofReal (‖X z - G z‖ ^ 2) ∂μ) / (n : ℝ≥0∞) = ⊤
    rw [hInfinite, ENNReal.top_div_of_ne_top (by simp)]
  have hInt : Integrable (fun z => ‖X z - G z‖ ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hErrMeas.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mp hFin
  have hErr : MemLp (X - G) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hErrMeas.aestronglyMeasurable).mpr hInt
  have hGLp : MemLp G 2 μ := by
    simpa only [sub_sub_cancel] using hX.sub hErr
  have hEq : code.distortion seedLaw ρ i =
      ENNReal.ofReal ((∫ z, ‖X z - G z‖ ^ 2 ∂μ) / (n : ℝ)) := by
    change (∫⁻ z, ENNReal.ofReal (‖X z - G z‖ ^ 2) ∂μ) / (n : ℝ≥0∞) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall fun _ => sq_nonneg _), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn)]
  rw [hEq, ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (Nat.cast_nonneg n))]
  exact blockPredictionLoss_le_decoder hm hX hGLp hGObs

theorem macRandomized_distortion_ge_mode_prediction {n : ℕ} (hn : 0 < n)
    {R : Fin 2 → Type*} [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] (code : RandomizedGaussianMacCode n R)
    (ρ : ℝ) (h₁ : code.distortion seedLaw ρ 0 ≠ ⊤) (h₂ : code.distortion seedLaw ρ 1 ≠ ⊤) :
    let μ := macRandomizedLaw n seedLaw
    let dA := blockPredictionLoss μ (MeasurableSpace.comap (code.output ρ) inferInstance) (fun z => macSumMode ρ z.1)
    let dB := blockPredictionLoss μ (MeasurableSpace.comap (code.output ρ) inferInstance) (fun z => macDifferenceMode ρ z.1)
    (dA + dB) / 2 ≤ (max (code.distortion seedLaw ρ 0) (code.distortion seedLaw ρ 1)).toReal := by
  intro μ
  dsimp only
  have hRotate := blockPredictionLoss_mode_rotation
    (MeasurableSpace.comap (code.output ρ) inferInstance) (macRandomized_source_memLp seedLaw ρ 0)
    (macRandomized_source_memLp seedLaw ρ 1)
  dsimp only at hRotate
  have hFirst := macRandomized_prediction_le_distortion hn seedLaw code ρ 0 h₁
  have hSecond := macRandomized_prediction_le_distortion hn seedLaw code ρ 1 h₂
  dsimp only at hFirst
  dsimp only at hSecond
  change blockPredictionLoss μ (MeasurableSpace.comap (code.output ρ) inferInstance)
      (fun z => macSource ρ 0 z.1) +
    blockPredictionLoss μ (MeasurableSpace.comap (code.output ρ) inferInstance)
      (fun z => macSource ρ 1 z.1) =
    blockPredictionLoss μ (MeasurableSpace.comap (code.output ρ) inferInstance)
      (fun z => macSumMode ρ z.1) +
    blockPredictionLoss μ (MeasurableSpace.comap (code.output ρ) inferInstance)
      (fun z => macDifferenceMode ρ z.1) at hRotate
  rw [← hRotate, ENNReal.toReal_max h₁ h₂]
  linarith [le_max_left (code.distortion seedLaw ρ 0).toReal (code.distortion seedLaw ρ 1).toReal,
    le_max_right (code.distortion seedLaw ρ 0).toReal (code.distortion seedLaw ρ 1).toReal]

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
