import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInputEntropy
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPriorTransport

/-! Normalized conditional entropy of the relay after a Gaussian probe. -/

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw (entropyRelativeTo llr_withDensity)
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

private theorem relaySlice_entropyRelativeTo {S : ℝ} (f : Fin M × Fin K) :
    entropyRelativeTo (c.relaySliceKernel S f) volume =
      -(∫ z, Real.log (c.relaySliceDensity S f.1 f.2 z) ∂(c.relaySliceKernel S f)) := by
  let ν := c.relaySliceKernel S f
  let d (z : V n) := ENNReal.ofReal (c.relaySliceDensity S f.1 f.2 z)
  have hν : ν = volume.withDensity d := rfl
  have hd : Measurable d := (c.measurable_relaySliceDensity S f.1 f.2).ennreal_ofReal
  have hAC : ν ≪ volume := hν.symm ▸ withDensity_absolutelyContinuous _ _
  have hLog : llr ν volume =ᵐ[ν] fun z => Real.log (d z).toReal := by
    apply hAC
    rw [hν]
    exact llr_withDensity volume hd
  have hNonneg (z : V n) : 0 ≤ c.relaySliceDensity S f.1 f.2 z := by
    unfold relaySliceDensity
    split_ifs
    · exact (gd_pos zero_lt_one _).le
    · exact div_nonneg (gd_pos zero_lt_one _).le measureReal_nonneg
    · exact le_rfl
  unfold entropyRelativeTo
  rw [integral_congr_ae hLog]
  simp_rw [d, ENNReal.toReal_ofReal (hNonneg _)]
  rfl

/-- The average entropy of the conditional relay cells, expressed relative to volume. -/
theorem relaySlice_entropyRelativeTo_average [NeZero M] [NeZero K] (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let μ := priorLaw n π
    let ρ := μ.map (fun p => (p.1, c.J S p))
    (∫ f, entropyRelativeTo (c.relaySliceKernel S f) volume ∂ρ) =
      (n : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) - condEnt μ (c.J S) Prod.fst := by
  let μ := priorLaw n π
  let ρ := μ.map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  let ZF (p : Fin M × V n × V n) := ((p.1, c.J S p), c.Z S p)
  let g (p : (Fin M × Fin K) × V n) := Real.log (c.relaySliceDensity S p.1.1 p.1.2 p.2)
  have hZF : Measurable ZF := (measurable_fst.prodMk (c.measurable_J S)).prodMk (c.measurable_Z S)
  have hg : Measurable g :=
    measurable_from_prod_countable_right (f := g) fun f =>
      (c.measurable_relaySliceDensity S f.1 f.2).log
  have hLaw : μ.map ZF = ρ ⊗ₘ κ := c.relaySlice_jointLaw_prior S π
  have hInt : Integrable g (ρ ⊗ₘ κ) := by
    rw [← hLaw]
    exact (integrable_map_measure hg.aestronglyMeasurable hZF.aemeasurable).2
      (c.relaySliceLog_integrable_prior S π)
  change (∫ f, entropyRelativeTo (κ f) volume ∂ρ) = _
  calc
    _ = ∫ f, -(∫ z, g (f, z) ∂(κ f)) ∂ρ :=
      integral_congr_ae (ae_of_all _ fun f => c.relaySlice_entropyRelativeTo f)
    _ = _ := by
      rw [integral_neg, ← Measure.integral_compProd hInt, ← hLaw,
        integral_map hZF.aemeasurable hg.aestronglyMeasurable]
      exact c.relaySliceEntropy_eq_prior S π

/-- For the relay Gaussian probe the normalized conditional entropy equals the
initial entropy power term minus half the normalized probe information. -/
theorem relayProbe_normalized_conditionalEntropy [NeZero M] [NeZero K]
    (hn : 0 < n) (S t : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let μ := priorLaw n π
    let ρ := μ.map (fun p => (p.1, c.J S p))
    let κ := c.relaySliceKernel S
    let d := Real.exp (-2 * (condEnt μ (c.J S) Prod.fst / (n : ℝ)))
    let L := (2 / (n : ℝ)) * ∫ f, awgnMI (κ f) t ∂ρ
    (1 / (n : ℝ)) * (∫ f, entropyRelativeTo ((awgnJoint (κ f) t).map Prod.swap)
        ((awgnMarg (κ f) t).prod volume) ∂ρ) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * d) - L / 2 := by
  let μ := priorLaw n π
  let ρ := μ.map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  let H := condEnt μ (c.J S) Prod.fst
  let d := Real.exp (-2 * (H / (n : ℝ)))
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (c.measurable_J S)).aemeasurable).2 inferInstance
  have hLoss (f : Fin M × Fin K) :
      entropyRelativeTo ((awgnJoint (κ f) t).map Prod.swap)
        ((awgnMarg (κ f) t).prod volume) =
        entropyRelativeTo (κ f) volume - awgnMI (κ f) t := by
    have h := (c.relaySlice_entropyAfterProbe S t f).2.2
    change awgnMI (κ f) t = entropyRelativeTo (κ f) volume -
      entropyRelativeTo ((awgnJoint (κ f) t).map Prod.swap) ((awgnMarg (κ f) t).prod volume) at h
    linarith
  have hLossAvg : (∫ f, entropyRelativeTo ((awgnJoint (κ f) t).map Prod.swap)
      ((awgnMarg (κ f) t).prod volume) ∂ρ) =
      ∫ f, entropyRelativeTo (κ f) volume - awgnMI (κ f) t ∂ρ :=
    integral_congr_ae (ae_of_all _ hLoss)
  change (1 / (n : ℝ)) * (∫ f, entropyRelativeTo ((awgnJoint (κ f) t).map Prod.swap)
    ((awgnMarg (κ f) t).prod volume) ∂ρ) = (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * d) -
      ((2 / (n : ℝ)) * ∫ f, awgnMI (κ f) t ∂ρ) / 2
  have hLog : Real.log (2 * Real.pi * Real.exp 1 * d) =
      Real.log (2 * Real.pi * Real.exp 1) - 2 * (H / (n : ℝ)) := by
    unfold d
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, sub_eq_add_neg, neg_mul]
  rw [hLossAvg, integral_sub Integrable.of_finite Integrable.of_finite,
    c.relaySlice_entropyRelativeTo_average S π, hLog]
  change (1 / (n : ℝ)) * ((n : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) - H -
    (∫ f, awgnMI (κ f) t ∂ρ)) = _
  field_simp [show (n : ℝ) ≠ 0 from (Nat.cast_pos.mpr hn).ne']

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
