import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.RandomizedCode

/-! Centering both encoder outputs preserves distortion and reduces power. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

private theorem integral_centered_norm_sq_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E}
    (hX : MemLp X 2 μ) :
    (∫ z, ‖X z - ∫ w, X w ∂μ‖ ^ 2 ∂μ) ≤ ∫ z, ‖X z‖ ^ 2 ∂μ := by
  let c := ∫ z, X z ∂μ
  let f := fun z => ⟪c, X z⟫_ℝ
  have hf : Integrable f μ := (innerSL ℝ c).integrable_comp (hX.integrable one_le_two)
  have hNorm := hX.norm.integrable_sq
  have hTwice : Integrable (fun z => 2 * f z) μ := hf.const_mul 2
  have hSub : Integrable (fun z => ‖X z‖ ^ 2 - 2 * f z) μ := hNorm.sub hTwice
  have hCross : (∫ z, f z ∂μ) = ‖c‖ ^ 2 := by
    change (∫ z, innerSL ℝ c (X z) ∂μ) = _
    rw [(innerSL ℝ c).integral_comp_comm (hX.integrable one_le_two)]
    change ⟪c, c⟫_ℝ = _
    exact real_inner_self_eq_norm_sq c
  change (∫ z, ‖X z - c‖ ^ 2 ∂μ) ≤ _
  simp_rw [norm_sub_sq_real, real_inner_comm c]
  change (∫ z, (‖X z‖ ^ 2 - 2 * f z) + ‖c‖ ^ 2 ∂μ) ≤ _
  rw [integral_add hSub (integrable_const _), integral_sub hNorm hTwice,
    integral_const_mul, hCross, integral_const, probReal_univ, one_smul]
  nlinarith [sq_nonneg ‖c‖]

namespace RandomizedGaussianMacCode

variable {n : ℕ} {R : Fin 2 → Type*} [∀ i, MeasurableSpace (R i)]

def inputMean (code : RandomizedGaussianMacCode n R) (seedLaw : ∀ i, Measure (R i))
    (ρ : ℝ) (i : Fin 2) : MacBlock n :=
  ∫ z, code.input ρ i z ∂macRandomizedLaw n seedLaw

def centered (code : RandomizedGaussianMacCode n R) (seedLaw : ∀ i, Measure (R i))
    (ρ : ℝ) : RandomizedGaussianMacCode n R where
  encode i x := code.encode i x - code.inputMean seedLaw ρ i
  decode i y := code.decode i (y + (code.inputMean seedLaw ρ 0 + code.inputMean seedLaw ρ 1))
  measurable_encode i := (code.measurable_encode i).sub_const _
  measurable_decode i := (code.measurable_decode i).comp (measurable_id.add_const _)

theorem centered_distortion (code : RandomizedGaussianMacCode n R) (seedLaw : ∀ i, Measure (R i))
    (ρ : ℝ) (i : Fin 2) :
    (code.centered seedLaw ρ).distortion seedLaw ρ i = code.distortion seedLaw ρ i := by
  have hOutput (z : MacLatents n × MacSeeds R) :
      (code.centered seedLaw ρ).output ρ z +
        (code.inputMean seedLaw ρ 0 + code.inputMean seedLaw ρ 1) = code.output ρ z := by
    change (code.input ρ 0 z - code.inputMean seedLaw ρ 0) +
      (code.input ρ 1 z - code.inputMean seedLaw ρ 1) + z.1 3 +
      (code.inputMean seedLaw ρ 0 + code.inputMean seedLaw ρ 1) =
        code.input ρ 0 z + code.input ρ 1 z + z.1 3
    abel
  unfold distortion
  congr 1
  apply lintegral_congr
  intro z
  change ENNReal.ofReal (‖macSource ρ i z.1 - code.decode i
    ((code.centered seedLaw ρ).output ρ z +
      (code.inputMean seedLaw ρ 0 + code.inputMean seedLaw ρ 1))‖ ^ 2) = _
  rw [hOutput]

theorem centered_power_le (code : RandomizedGaussianMacCode n R)
    (seedLaw : ∀ i, Measure (R i)) [∀ i, IsProbabilityMeasure (seedLaw i)]
    (ρ : ℝ) (i : Fin 2) (hPower : code.power seedLaw ρ i < ∞) :
    (code.centered seedLaw ρ).power seedLaw ρ i ≤ code.power seedLaw ρ i := by
  let μ := macRandomizedLaw n seedLaw
  let X := code.input ρ i
  let c := code.inputMean seedLaw ρ i
  have hX : MemLp X 2 μ := code.input_memLp_of_finite_power seedLaw ρ i hPower
  have hCentered : MemLp (fun z => X z - c) 2 μ := hX.sub (memLp_const c)
  change (∫⁻ z, ENNReal.ofReal (‖X z - c‖ ^ 2) ∂μ) / (n : ℝ≥0∞) ≤
    (∫⁻ z, ENNReal.ofReal (‖X z‖ ^ 2) ∂μ) / (n : ℝ≥0∞)
  rw [← ofReal_integral_eq_lintegral_ofReal hCentered.norm.integrable_sq
    (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hX.norm.integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (integral_centered_norm_sq_le hX)) _

theorem centered_input_integral (code : RandomizedGaussianMacCode n R)
    (seedLaw : ∀ i, Measure (R i)) [∀ i, IsProbabilityMeasure (seedLaw i)]
    (ρ : ℝ) (i : Fin 2) (hPower : code.power seedLaw ρ i < ∞) :
    (∫ z, (code.centered seedLaw ρ).input ρ i z ∂macRandomizedLaw n seedLaw) = 0 := by
  have hX := (code.input_memLp_of_finite_power seedLaw ρ i hPower).integrable one_le_two
  let c := code.inputMean seedLaw ρ i
  change (∫ z, code.input ρ i z - c ∂macRandomizedLaw n seedLaw) = 0
  rw [integral_sub hX (integrable_const c), integral_const, probReal_univ, one_smul]
  exact sub_self c

end RandomizedGaussianMacCode
end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
