import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayGaussianInformation
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.InformationTransport

/-! Relative entropy to the Gaussian reference with an observation-dependent mean. -/

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw (entropyRelativeTo llr_chain llr_withDensity)
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The joint reference uses the original observation law and the Gaussian with
conditional mean `m` and constant variance `v`. -/
noncomputable def gaussianProbeReference {O : Type*} [MeasurableSpace O] {n : ℕ}
    (ν : Measure O) (m : O → V n) (v : ℝ) : Measure (O × V n) :=
  (ν.prod volume).withDensity fun p => ENNReal.ofReal (gd v (p.2 - m p.1))

private theorem measurable_gaussianProbeReferenceDensity {O : Type*} [MeasurableSpace O] {n : ℕ}
    {m : O → V n} (hm : Measurable m) (v : ℝ) :
    Measurable (fun p : O × V n => ENNReal.ofReal (gd v (p.2 - m p.1))) :=
  ((measurable_gd v).comp (measurable_snd.sub (hm.comp measurable_fst))).ennreal_ofReal

/-- The translated Gaussian density still integrates to one. -/
theorem lintegral_shifted_gd {n : ℕ} (a : V n) {v : ℝ} (hv : 0 < v) :
    ∫⁻ z, ENNReal.ofReal (gd v (z - a)) = 1 := by
  have hNormalization := measure_univ (μ := gam n v)
  rw [gam_eq_withDensity hv, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hNormalization
  rw [← lintegral_add_left_eq_self (μ := (volume : Measure (V n))) _ a]
  simpa only [add_sub_cancel_left] using hNormalization

private theorem gaussianProbeReference_isProbability {O : Type*} [MeasurableSpace O] {n : ℕ}
    (ν : Measure O) [IsProbabilityMeasure ν] {m : O → V n} (hm : Measurable m)
    {v : ℝ} (hv : 0 < v) : IsProbabilityMeasure (gaussianProbeReference ν m v) := by
  let g (p : O × V n) := ENNReal.ofReal (gd v (p.2 - m p.1))
  have hg : Measurable g := measurable_gaussianProbeReferenceDensity hm v
  constructor
  change ((ν.prod volume).withDensity g) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_prod _ hg.aemeasurable]
  have hFibre (o : O) : ∫⁻ z, g (o, z) = 1 := lintegral_shifted_gd (m o) hv
  simp_rw [hFibre]
  simp

/-- The probe reference divergence equals Gaussian cross-entropy minus the conditional
differential entropy. The last term is the actual integrated squared estimation error. -/
theorem gaussianProbeReference_kl {O : Type*} [MeasurableSpace O] {n : ℕ}
    (J : Measure (O × V n)) [IsProbabilityMeasure J]
    (ν : Measure O) [IsProbabilityMeasure ν] {m : O → V n} (hm : Measurable m)
    {v : ℝ} (hv : 0 < v) (hAC : J ≪ ν.prod volume)
    (hEnt : Integrable (llr J (ν.prod volume)) J)
    (hErr : Integrable (fun p => nsq (p.2 - m p.1)) J) :
    let R := gaussianProbeReference ν m v
    klDiv J R ≠ ⊤ ∧ (klDiv J R).toReal =
      -entropyRelativeTo J (ν.prod volume) + (n : ℝ) / 2 * Real.log (2 * Real.pi * v) +
        (∫ p, nsq (p.2 - m p.1) ∂J) / (2 * v) := by
  let B := ν.prod (volume : Measure (V n))
  let R := gaussianProbeReference ν m v
  let g (p : O × V n) := ENNReal.ofReal (gd v (p.2 - m p.1))
  let cst := (n : ℝ) / 2 * Real.log (2 * Real.pi * v)
  let cost (p : O × V n) := cst + nsq (p.2 - m p.1) / (2 * v)
  have hP : IsProbabilityMeasure R := gaussianProbeReference_isProbability ν hm hv
  have hg : Measurable g := measurable_gaussianProbeReferenceDensity hm v
  have hRB : R ≪ B := withDensity_absolutelyContinuous _ _
  have hJR : J ≪ R := hAC.trans (withDensity_absolutelyContinuous' hg.aemeasurable
    (ae_of_all _ fun p => (ENNReal.ofReal_pos.mpr (gd_pos hv (p.2 - m p.1))).ne'))
  have hLLR : llr R B =ᵐ[J] -cost := by
    filter_upwards [hAC (llr_withDensity B hg)] with p hp
    change llr R B p = Real.log (g p).toReal at hp
    rw [Pi.neg_apply, hp, show (g p).toReal = gd v (p.2 - m p.1) from
      ENNReal.toReal_ofReal (gd_pos hv _).le, log_gaussian_density hv]
    dsimp [cost, cst]
    ring
  have hSplit : llr J R =ᵐ[J] llr J B + cost := by
    filter_upwards [llr_chain J R B hJR hRB, hLLR] with p h₁ h₂
    rw [Pi.add_apply, h₂, Pi.neg_apply] at h₁
    rw [Pi.add_apply]
    linarith
  have hCost : Integrable cost J := (integrable_const _).add (hErr.div_const _)
  refine ⟨klDiv_ne_top hJR ((hEnt.add hCost).congr hSplit.symm), ?_⟩
  change (klDiv J R).toReal = _
  rw [toReal_klDiv_of_measure_eq hJR (by simp), integral_congr_ae hSplit, integral_add' hEnt hCost]
  unfold entropyRelativeTo cost cst
  rw [neg_neg, integral_add (integrable_const _) (hErr.div_const _),
    integral_const, probReal_univ, one_smul, integral_div, add_assoc]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
