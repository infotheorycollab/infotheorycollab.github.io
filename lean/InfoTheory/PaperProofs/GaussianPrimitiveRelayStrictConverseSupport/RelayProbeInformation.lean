import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayGaussianInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeMoments
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeJoint
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput

/-! Finiteness of the mutual information in the conditional Gaussian probe laws. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- For any finite-second-moment input, the Gaussian observation has finite mutual
information. Thus taking the real value of its relative entropy preserves the quantity. -/
theorem awgnMI_ne_top {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ]
    (hSq : Integrable (nsq : V n → ℝ) μ) (t : ℝ) :
    klDiv (awgnJoint μ t) (μ.prod (awgnMarg μ t)) ≠ ⊤ := by
  let X (z : V n) := Real.sqrt t • z
  let ν := gam n 1
  have hX : Measurable X := (measurable_const (a := Real.sqrt t)).smul measurable_id
  have hMeas : Measurable (fun p : V n × V n => X p.1 + p.2) :=
    (hX.comp measurable_fst).add measurable_snd
  have hInput : Integrable (fun p : V n × V n => nsq (X p.1)) (μ.prod ν) := by
    have h := hSq.comp_fst ν
    simpa only [X, nsq_smul] using h.const_mul (Real.sqrt t ^ 2)
  have hNoise : Integrable (fun p : V n × V n => nsq p.2) (μ.prod ν) :=
    integrable_nsq_gam_one.comp_snd μ
  have hOut : Integrable (fun p : V n × V n => nsq (X p.1 + p.2)) (μ.prod ν) := by
    refine ((hInput.add hNoise).const_mul 2).mono'
      (measurable_nsq.comp hMeas).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
    change nsq (X p.1 + p.2) ≤ 2 * (nsq (X p.1) + nsq p.2)
    have h := nsq_nonneg (X p.1 - p.2)
    rw [nsq_sub] at h
    rw [nsq_add]
    linarith
  have hRef : klDiv (awgnJoint μ t) (μ.prod ν) ≠ ⊤ :=
    (gaussian_output_joint_divergence hX zero_lt_one hOut).1
  have hT : Measurable (fun p : V n × V n => (p.1, X p.1 + p.2)) := measurable_fst.prodMk hMeas
  let J := awgnJoint μ t
  haveI : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hFst : J.map Prod.fst = μ := by
    change (((μ.prod ν).map (fun p => (p.1, X p.1 + p.2))).map Prod.fst) = μ
    rw [Measure.map_map measurable_fst hT]
    change (μ.prod ν).map Prod.fst = μ
    simp [Measure.map_fst_prod]
  have hLe :=
    InfoTheory.PaperProofs.MimoIcConstantDof.jointMutualInformation_le_klDiv_prod J ν
  change klDiv J ((J.map Prod.fst).prod (awgnMarg μ t)) ≤ klDiv J ((J.map Prod.fst).prod ν) at hLe
  rw [hFst] at hLe
  exact ne_top_of_le_ne_top hRef hLe

namespace RelayCode

/-- The conditional mutual information of the relay probe is finite. Its real value is
the average of the mutual informations of the actual finite relay cells. -/
theorem relayProbe_conditionalInformation_finite {n M K : ℕ} (c : RelayCode n M K)
    (S t : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
    let I f := klDiv (c.relayProbeKernel S t f)
      ((c.relaySliceKernel S f).prod (awgnMarg (c.relaySliceKernel S f) t))
    (∫⁻ f, I f ∂ρ) ≠ ⊤ ∧
      (∫⁻ f, I f ∂ρ).toReal = ∫ f, awgnMI (c.relaySliceKernel S f) t ∂ρ := by
  let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
  let I f := klDiv (c.relayProbeKernel S t f)
    ((c.relaySliceKernel S f).prod (awgnMarg (c.relaySliceKernel S f) t))
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (c.measurable_J S)).aemeasurable).2 inferInstance
  have hFin (f : Fin M × Fin K) : I f ≠ ⊤ :=
    awgnMI_ne_top (c.relaySliceKernel S f) (c.relaySlice_sq_integrable S f) t
  change (∫⁻ f, I f ∂ρ) ≠ ⊤ ∧ (∫⁻ f, I f ∂ρ).toReal = ∫ f, (I f).toReal ∂ρ
  refine ⟨?_, (integral_toReal (measurable_of_finite I).aemeasurable
      (ae_of_all _ fun f => (hFin f).lt_top)).symm⟩
  rw [lintegral_fintype]
  exact ENNReal.sum_ne_top.2 fun f _ => ENNReal.mul_ne_top (hFin f) (measure_ne_top _ _)

end RelayCode

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
