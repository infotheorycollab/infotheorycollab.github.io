import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.CenteredCode
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConverseInformationAlgebra
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.DecoderDistortion
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.MacOperationalPowerBudget
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.MacOutputInformation
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ModeInformationBounds
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.OperationalBounds
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.UncodedAchievability

/-! The finite-block and operational Gaussian MAC converse and uncoded optimality. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open CascadeRateDistortion (gaussianBlock)

private theorem macRandomized_centered_converse {n : ℕ} (hn : 0 < n)
    {R : Fin 2 → Type*} [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] (code : RandomizedGaussianMacCode n R)
    (hCited : GaussianTensorizedMaximalCorrelation.{0}) {ρ p : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hp : 0 ≤ p)
    (hPower : ∀ i, code.power seedLaw ρ i ≤ ENNReal.ofReal p)
    (hMean : ∀ i, (∫ z, code.input ρ i z ∂macRandomizedLaw n seedLaw) = 0) :
    ENNReal.ofReal (F ρ p (tStar ρ p)) ≤
      max (code.distortion seedLaw ρ 0) (code.distortion seedLaw ρ 1) := by
  by_cases h₁ : code.distortion seedLaw ρ 0 = ⊤
  · simp [h₁]
  by_cases h₂ : code.distortion seedLaw ρ 1 = ⊤
  · simp [h₂]
  let μ := macRandomizedLaw n seedLaw
  let Y := code.output ρ
  let A : MacLatents n × MacSeeds R → MacBlock n := macSumMode ρ ∘ Prod.fst
  let B : MacLatents n × MacSeeds R → MacBlock n := macDifferenceMode ρ ∘ Prod.fst
  let dB := blockPredictionLoss μ (MeasurableSpace.comap Y inferInstance) B
  let H := (∑ k, ∫ z, Y z k ^ 2 ∂μ) / (n : ℝ)
  let J := (∑ k, ∫ z, (Y z k - μ[fun z => Y z k | MeasurableSpace.comap A inferInstance] z) ^ 2 ∂μ) / (n : ℝ)
  have hY : Measurable Y := code.measurable_output ρ
  have hA : Measurable A := (macSumMode_measurable ρ).comp measurable_fst
  have hB : Measurable B := (macDifferenceMode_measurable ρ).comp measurable_fst
  have hAB : IndepFun A B μ :=
    (macRandomized_difference_seeds_independent (n := n) seedLaw ρ).comp
      measurable_fst measurable_fst
  have hFst := macRandomizedLaw_fst_preserving n seedLaw
  have hALp : MemLp A 2 μ := by
    simpa only [A, Function.comp_def, macSumMode_eq_linear] using
      ((macLinear_gaussian (n := n) (macSumWeights ρ)).memLp_two.comp_measurePreserving hFst)
  have hBLp : MemLp B 2 μ := by
    simpa only [B, Function.comp_def, macDifferenceMode_eq_linear] using
      ((macLinear_gaussian (n := n) (macDifferenceWeights ρ)).memLp_two.comp_measurePreserving hFst)
  have hALaw : μ.map A = gaussianBlock n (a ρ) := by
    change μ.map (macSumMode ρ ∘ Prod.fst) = _
    rw [← Measure.map_map (macSumMode_measurable ρ) hFst.measurable, hFst.map_eq]
    exact macSumMode_gaussianBlock hρ.le hρ₁.le
  have hBLaw : μ.map B = gaussianBlock n (b ρ) := by
    change μ.map (macDifferenceMode ρ ∘ Prod.fst) = _
    rw [← Measure.map_map (macDifferenceMode_measurable ρ) hFst.measurable, hFst.map_eq]
    exact macDifferenceMode_gaussianBlock hρ₁.le
  have hBV : (∫ z, ‖B z‖ ^ 2 ∂μ) / (n : ℝ) = b ρ := by
    have hEq : (fun z => ‖B z‖ ^ 2) = (fun z => ‖macLinear (macDifferenceWeights ρ) z‖ ^ 2) ∘ Prod.fst :=
      funext fun z => congrArg (fun x : MacBlock n => ‖x‖ ^ 2) (macDifferenceMode_eq_linear ρ z.1)
    have hMeas := ((macLinear (n := n) (macDifferenceWeights ρ)).continuous.measurable.norm.pow_const 2)
    have hOnLatents : (∫ z, ‖B z‖ ^ 2 ∂μ) =
        ∫ z, ‖macLinear (macDifferenceWeights ρ) z‖ ^ 2 ∂macLatentLaw n := by
      rw [hEq, ← hFst.map_eq]
      exact (integral_map hFst.aemeasurable hMeas.aestronglyMeasurable).symm
    rw [hOnLatents, macLinear_integral_norm_sq, macDifferenceWeights_sq_sum hρ₁.le]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have hdB : dB ≤ b ρ := by
    have hZero : MemLp (0 : MacLatents n × MacSeeds R → MacBlock n) 2 μ := MemLp.zero
    have hm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] (0 : MacLatents n × MacSeeds R → MacBlock n) :=
      stronglyMeasurable_const
    simpa only [Pi.zero_apply, sub_zero, hBV] using
      blockPredictionLoss_le_decoder hY.comap_le hBLp hZero hm
  have hBudget := macRandomized_operational_power_budget hn seedLaw code hCited hρ hρ₁ hp hPower hMean
  change 1 ≤ H ∧ 1 ≤ J ∧ H + ρ * J ≤ C ρ p at hBudget
  have hUpper := macRandomized_output_information_bounds hn seedLaw code hPower
  have ha : 0 < a ρ := by unfold a; positivity
  have hb : 0 < b ρ := by unfold b; linarith
  have hLogs := gaussian_modes_log_bounds hn μ hA hB hY hALp hBLp ha hb hALaw hBLaw hAB
    hBudget.1 hBudget.2.1 hUpper.1 hUpper.2
  have hDec := macRandomized_distortion_ge_mode_prediction hn seedLaw code ρ h₁ h₂
  have hBound := distortion_ge_outerValue_of_log_bounds hn hρ hρ₁ hp hBudget.1 hBudget.2.1
    hLogs.1 hLogs.2.1 hdB hBudget.2.2 hLogs.2.2.1 hLogs.2.2.2 hDec
  have hFin : max (code.distortion seedLaw ρ 0) (code.distortion seedLaw ρ 1) ≠ ⊤ :=
    (max_lt (lt_top_iff_ne_top.mpr h₁) (lt_top_iff_ne_top.mpr h₂)).ne
  rw [← ENNReal.ofReal_toReal hFin]
  exact ENNReal.ofReal_le_ofReal hBound

theorem macRandomized_finite_block_converse {n : ℕ} (hn : 0 < n)
    {R : Fin 2 → Type*} [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] (code : RandomizedGaussianMacCode n R)
    (hCited : GaussianTensorizedMaximalCorrelation.{0}) {ρ p : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hp : 0 ≤ p)
    (hPower : ∀ i, code.power seedLaw ρ i ≤ ENNReal.ofReal p) :
    ENNReal.ofReal (F ρ p (tStar ρ p)) ≤
      max (code.distortion seedLaw ρ 0) (code.distortion seedLaw ρ 1) := by
  have hFin (i : Fin 2) := (hPower i).trans_lt ENNReal.ofReal_lt_top
  have hBound (i : Fin 2) := (code.centered_power_le seedLaw ρ i (hFin i)).trans (hPower i)
  have hCenter (i : Fin 2) := code.centered_input_integral seedLaw ρ i (hFin i)
  simpa only [code.centered_distortion seedLaw ρ] using
    macRandomized_centered_converse hn seedLaw (code.centered seedLaw ρ) hCited hρ hρ₁ hp
      hBound hCenter

theorem macOperational_converse (hCited : GaussianTensorizedMaximalCorrelation.{0}) {ρ p : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hp : 0 ≤ p) :
    F ρ p (tStar ρ p) ≤ macOptimalDistortion ρ p := by
  apply le_macOptimalDistortion_of_block_bound
    ⟨_, uncodedMac_distortions_achievable hρ.le hρ₁.le hp⟩
  intro n hn code hPower
  let Q : Fin 2 → Measure PUnit.{1} := fun _ => Measure.dirac PUnit.unit
  have : ∀ i, IsProbabilityMeasure (Q i) := fun _ => inferInstanceAs
    (IsProbabilityMeasure (Measure.dirac (PUnit.unit : PUnit.{1})))
  let code' := RandomizedGaussianMacCode.ofDeterministic (R := fun _ => PUnit.{1}) code
  have hPower' (i : Fin 2) : code'.power Q ρ i ≤ ENNReal.ofReal p := by
    simpa only [code', RandomizedGaussianMacCode.ofDeterministic_power] using hPower i
  simpa only [code', RandomizedGaussianMacCode.ofDeterministic_distortion] using
    macRandomized_finite_block_converse hn Q code' hCited hρ hρ₁ hp hPower'

/-- The finite-block and asymptotic bounds with the two printed closed forms. -/
theorem mac_outer_bound (hCited : GaussianTensorizedMaximalCorrelation.{0}) {ρ p : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hp : 0 < p) :
    F ρ p (tStar ρ p) =
      (if T ρ p ^ 2 ≤ a ρ * C ρ p / b ρ then (1 + a ρ * b ρ * p) / T ρ p
        else Real.sqrt (a ρ * b ρ / C ρ p) + ρ * b ρ / (2 * C ρ p)) ∧
    (∀ {n : ℕ} (_ : 0 < n) {R : Fin 2 → Type*} [∀ i, MeasurableSpace (R i)]
      (seedLaw : ∀ i, Measure (R i)) [∀ i, IsProbabilityMeasure (seedLaw i)]
      (code : RandomizedGaussianMacCode n R),
      (∀ i, code.power seedLaw ρ i ≤ ENNReal.ofReal p) →
        ENNReal.ofReal (F ρ p (tStar ρ p)) ≤
          max (code.distortion seedLaw ρ 0) (code.distortion seedLaw ρ 1)) ∧
    F ρ p (tStar ρ p) ≤ macOptimalDistortion ρ p := by
  have hInner : a ρ * b ρ / C ρ p = (1 - ρ) / (1 + 2 * p) := by
    have ha : a ρ ≠ 0 := by unfold a; positivity
    simp only [C, b]
    field_simp [ha, show 1 + 2 * p ≠ 0 by positivity] <;> ring
  have hFormula : Φ ρ p = Real.sqrt (a ρ * b ρ / C ρ p) + ρ * b ρ / (2 * C ρ p) := by
    rw [hInner]
    unfold Φ C a b
    simp only [mul_assoc]
  refine ⟨?_, ?_, macOperational_converse hCited hρ hρ₁ hp.le⟩
  · rw [outer_value hρ hρ₁ hp.le, hFormula]
  · intro n hn R _ Q _ code hPower
    exact macRandomized_finite_block_converse hn Q code hCited hρ hρ₁ hp.le hPower

/-- Exact uncoded optimality up to the enlarged threshold, with the actual code. -/
theorem mac_uncoded_optimality (hCited : GaussianTensorizedMaximalCorrelation.{0})
    {ρ p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hp : 0 ≤ p) (hThresh : p ≤ uncodedThreshold ρ) :
    macOptimalDistortion ρ p = (1 + a ρ * b ρ * p) / T ρ p ∧
    (∀ {n : ℕ}, 0 < n → ∀ i, (uncodedMacCode n ρ p).power ρ i = ENNReal.ofReal p ∧
      (uncodedMacCode n ρ p).distortion ρ i = ENNReal.ofReal ((1 + a ρ * b ρ * p) / T ρ p)) ∧
    ρ / (1 - ρ ^ 2) < uncodedThreshold ρ := by
  have hLower := macOperational_converse hCited hρ hρ₁ hp
  rw [outer_value hρ hρ₁ hp, ite_eq_left ((uncoded_branch_threshold hρ hρ₁ hp).1.mpr hThresh)]
    at hLower
  refine ⟨le_antisymm (macOptimalDistortion_le_uncoded hρ.le hρ₁.le hp) hLower,
    ?_, uncodedThreshold_gt hρ hρ₁⟩
  intro n hn i
  exact ⟨uncodedMacCode_power hn hρ.le hρ₁.le hp i,
    uncodedMacCode_distortion hn hρ.le hρ₁.le hp i⟩

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
