import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.SampledNoise
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ScalarConditionalTranslation

/-! Entropy of the sampled observations when the conditioning determines the input shift. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode

open InfoTheory MimoIcConstantDof

variable {n M : ℕ}

/-- With both current inputs given, and also with destination input and mixed
history given, the observed scalar has exactly the independent noise entropy. -/
theorem sampled_observation_noise_entropy (code : RelayCode n M) (hn : 0 < n) (hM : 0 < M)
    {a b P₁ P₂ : ℝ} (hPow : code.RespectsPowers a P₁ P₂) :
    let μ := samplingLaw hn hM
    let x : SamplingSpace n M → ℝ := fun p ↦ code.source p.2.1 p.1
    let xr : SamplingSpace n M → ℝ := fun p ↦ code.relayInput a p.2.1 p.2.2.1 p.1
    let v := code.sampleAuxiliary a b
    let y : SamplingSpace n M → ℝ := fun p ↦ code.destinationOutput a b p.2.1 p.2.2.1 p.2.2.2 p.1
    let yr : SamplingSpace n M → ℝ := fun p ↦ code.relayOutput a p.2.1 p.2.2.1 p.1
    let Q := gaussianReal 0 1
    let hNoise := (Real.log (2 * Real.pi) + 1) / 2
    let Hxy := μ.map (fun p ↦ ((x p, xr p), y p))
    let Hry := μ.map (fun p ↦ ((xr p, x p), yr p))
    let Hvy := μ.map (fun p ↦ ((v p, x p), y p))
    (conditionalReferenceKL Hxy Q ≠ ⊤ ∧ conditionalReferenceEntropy Hxy Q unitGaussianCost = hNoise) ∧
      (conditionalReferenceKL Hry Q ≠ ⊤ ∧ conditionalReferenceEntropy Hry Q unitGaussianCost = hNoise) ∧
      (conditionalReferenceKL Hvy Q ≠ ⊤ ∧ conditionalReferenceEntropy Hvy Q unitGaussianCost = hNoise) ∧
      Integrable (fun p ↦ yr p ^ 2) μ := by
  intro μ x xr v y yr Q hNoise Hxy Hry Hvy
  let z : SamplingSpace n M → ℝ := fun p ↦ p.2.2.2 p.1
  let zr : SamplingSpace n M → ℝ := fun p ↦ p.2.2.1 p.1
  have hx : Measurable x := measurable_from_prod_countable_right (fun i ↦
    measurable_from_prod_countable_right (fun m ↦
      show Measurable (fun _ : OutputPair n ↦ code.source m i) from measurable_const))
  have hxr : Measurable xr := measurable_from_prod_countable_right (fun i ↦
    measurable_from_prod_countable_right (fun m ↦ (code.measurable_relayInput a m i).comp measurable_fst))
  have hv : Measurable v := code.measurable_sampleAuxiliary a b
  have hz : Measurable z := measurable_from_prod_countable_right fun i ↦ (measurable_pi_apply i).comp
    (measurable_snd.comp measurable_snd)
  have hzr : Measurable zr := measurable_from_prod_countable_right fun i ↦ (measurable_pi_apply i).comp
    (measurable_fst.comp measurable_snd)
  obtain ⟨hRelayNoise, hZrLaw⟩ := code.sampled_relay_noise hn hM a
  obtain ⟨hDestNoise, hZLaw⟩ := code.sampled_destination_noise hn hM a b
  have hP1 : P₁ ≤ max P₁ 0 := le_max_left _ _
  have hP2 : P₂ ≤ max P₂ 0 := le_max_left _ _
  have hPowNonneg : code.RespectsPowers a (max P₁ 0) (max P₂ 0) :=
    ⟨hPow.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hP1 (Nat.cast_nonneg _))),
      hPow.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hP2 (Nat.cast_nonneg _)))⟩
  obtain ⟨hX, _, hXr, _⟩ := code.sampled_power_bounds hn hM (le_max_right P₁ 0) (le_max_right P₂ 0) hPowNonneg
  have hXLp : MemLp x 2 μ := (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mpr hX
  have hXrLp : MemLp xr 2 μ := (memLp_two_iff_integrable_sq hxr.aestronglyMeasurable).mpr hXr
  have hUnit : Integrable (fun w : ℝ ↦ w ^ 2) Q := (memLp_id_gaussianReal 2).integrable_sq
  have hZLp : MemLp z 2 μ := (memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mpr
    ((integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable hz.aemeasurable).mp
      (hZLaw.symm ▸ hUnit))
  have hZrLp : MemLp zr 2 μ := (memLp_two_iff_integrable_sq hzr.aestronglyMeasurable).mpr
    ((integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable hzr.aemeasurable).mp
      (hZrLaw.symm ▸ hUnit))
  have hYLp : MemLp y 2 μ := (hXLp.add (hXrLp.const_mul b)).add hZLp
  have hYrLp : MemLp yr 2 μ := (hXLp.const_mul a).add hZrLp
  have hIndY : IndepFun (fun p ↦ (x p, xr p)) z μ :=
    hDestNoise.comp (show Measurable (fun q : ℝ × ℝ × ℝ × RelayAuxiliary n ↦ (q.1, q.2.1)) from by fun_prop)
      measurable_id
  have hIndYr : IndepFun (fun p ↦ (xr p, x p)) zr μ := hRelayNoise.comp measurable_swap measurable_id
  have hIndV : IndepFun (fun p ↦ (v p, x p)) z μ :=
    hDestNoise.comp (show Measurable (fun p : ℝ × ℝ × ℝ × RelayAuxiliary n ↦ (p.2.2.2, p.1)) from by fun_prop)
      measurable_id
  have hSY (p : SamplingSpace n M) : z p + (x p + b * xr p) = y p := add_comm _ _
  have hSR (p : SamplingSpace n M) : zr p + a * x p = yr p := add_comm _ _
  have hSV (p : SamplingSpace n M) : z p + (x p + b * code.relayInputFromAuxiliary (v p)) = y p := by
    rw [← code.relay_input_eq_of_auxiliary a b p]
    exact hSY p
  have hYsq := (memLp_two_iff_integrable_sq hYLp.aestronglyMeasurable).mp hYLp
  have hYrsq := (memLp_two_iff_integrable_sq hYrLp.aestronglyMeasurable).mp hYrLp
  have hShiftY : Integrable (fun p ↦ (z p + (x p + b * xr p)) ^ 2) μ := by simpa only [hSY] using hYsq
  have hShiftR : Integrable (fun p ↦ (zr p + a * x p) ^ 2) μ := by simpa only [hSR] using hYrsq
  have hShiftV : Integrable (fun p ↦ (z p + (x p + b * code.relayInputFromAuxiliary (v p))) ^ 2) μ :=
    by simpa only [hSV] using hYsq
  have hYc := conditional_unitGaussian_entropy_of_indep_shift μ (fun p ↦ (x p, xr p)) z
    (hx.prodMk hxr) hz hIndY hZLaw (fun q ↦ q.1 + b * q.2) (by fun_prop) hShiftY
  have hRc := conditional_unitGaussian_entropy_of_indep_shift μ (fun p ↦ (xr p, x p)) zr
    (hxr.prodMk hx) hzr hIndYr hZrLaw (fun q ↦ a * q.2) (by fun_prop) hShiftR
  have hbV : Measurable (fun q : RelayAuxiliary n × ℝ ↦ q.2 + b * code.relayInputFromAuxiliary q.1) :=
    measurable_snd.add (measurable_const.mul (code.measurable_relayInputFromAuxiliary.comp measurable_fst))
  have hVc := conditional_unitGaussian_entropy_of_indep_shift μ (fun p ↦ (v p, x p)) z
    (hv.prodMk hx) hz hIndV hZLaw _ hbV hShiftV
  exact ⟨by simpa only [hSY, Q, Hxy, hNoise] using hYc,
    by simpa only [hSR, Q, Hry, hNoise] using hRc,
    by simpa only [hSV, Q, Hvy, hNoise] using hVc, hYrsq⟩

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode
