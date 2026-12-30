import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbePosteriorKL
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeEntropyBalance

/-! Averaging the posterior divergence over the actual relay states. -/

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw (entropyRelativeTo)
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The actual relay probe has the expected Gaussian posterior divergence given by
its conditional differential entropy and the integrated squared estimation error. -/
theorem relayProbe_expectedGaussianKL [NeZero M] [NeZero K] (S t : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π]
    {est : (Fin M × Fin K) × V n → V n} (hEst : Measurable est) {v : ℝ} (hv : 0 < v)
    (hRisk : Integrable (fun p => nsq (c.Z S p - est ((p.1, c.J S p), c.relayProbe S t p)))
      (priorLaw n π)) :
    let μ := priorLaw n π
    let ρ := μ.map (fun p => (p.1, c.J S p))
    let κ := c.relaySliceKernel S
    let Q f := (awgnJoint (κ f) t).map Prod.swap
    let A f := awgnMarg (κ f) t
    let R f := gaussianProbeKernel (fun a => est (f, a)) v
    (∫ f, ∫ a, (klDiv (awgnPosterior (κ f) t a) (R f a)).toReal ∂(A f) ∂ρ) =
      -(∫ f, entropyRelativeTo (Q f) ((A f).prod volume) ∂ρ) +
        (n : ℝ) / 2 * Real.log (2 * Real.pi * v) +
        (∫ p, nsq (c.Z S p - est ((p.1, c.J S p), c.relayProbe S t p)) ∂μ) / (2 * v) := by
  let μ := priorLaw n π
  let ρ := μ.map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  let G := c.relayProbeKernel S t
  let Q f := (awgnJoint (κ f) t).map Prod.swap
  let A f := awgnMarg (κ f) t
  let R f := gaussianProbeKernel (fun a => est (f, a)) v
  let h f := entropyRelativeTo (Q f) ((A f).prod volume)
  let D f := ∫ a, (klDiv (awgnPosterior (κ f) t a) (R f a)).toReal ∂(A f)
  let cost (p : (Fin M × Fin K) × V n × V n) := nsq (p.2.1 - est (p.1, p.2.2))
  let costSwap (f : Fin M × Fin K) (p : V n × V n) := nsq (p.2 - est (f, p.1))
  let E f := ∫ p, costSwap f p ∂(Q f)
  let C := (n : ℝ) / 2 * Real.log (2 * Real.pi * v)
  let T (p : Fin M × V n × V n) := ((p.1, c.J S p), (c.Z S p, c.relayProbe S t p))
  have hProbe : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
      (measurable_snd.comp measurable_snd)
  have hT : Measurable T := (measurable_fst.prodMk (c.measurable_J S)).prodMk
    ((c.measurable_Z S).prodMk hProbe)
  have hLaw : μ.map T = ρ ⊗ₘ G := c.relayProbe_jointLaw_prior S t π
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (c.measurable_J S)).aemeasurable).2 inferInstance
  have hCost : Measurable cost := by
    have hObs : Measurable (fun p : (Fin M × Fin K) × V n × V n => (p.1, p.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    exact measurable_nsq.comp ((measurable_fst.comp measurable_snd).sub (hEst.comp hObs))
  have hCostSwap (f : Fin M × Fin K) : Measurable (costSwap f) :=
    measurable_nsq.comp (measurable_snd.sub
      (hEst.comp (measurable_const.prodMk measurable_fst)))
  have hInt : Integrable cost (ρ ⊗ₘ G) := by
    rw [← hLaw]
    exact (integrable_map_measure hCost.aestronglyMeasurable hT.aemeasurable).2 hRisk
  have hEA : ∀ᵐ f ∂ρ, Integrable (costSwap f) (Q f) := by
    filter_upwards [(Measure.integrable_compProd_iff hCost.aestronglyMeasurable).1 hInt
      |>.1] with f hf
    exact (integrable_map_measure (hCostSwap f).aestronglyMeasurable
      measurable_swap.aemeasurable).2 hf
  have hId : D =ᵐ[ρ] fun f => -h f + C + E f / (2 * v) := by
    filter_upwards [hEA] with f hf
    let p (z : V n) := ENNReal.ofReal (c.relaySliceDensity S f.1 f.2 z)
    have hp : Measurable p := (c.measurable_relaySliceDensity S f.1 f.2).ennreal_ofReal
    have hm : Measurable (fun a => est (f, a)) := hEst.comp measurable_prodMk_left
    have hKL := (awgnPosterior_gaussianKL_integral (κ f) t hp rfl
      (c.relaySlice_sq_integrable S f) (c.relaySlice_llr_volume_integrable S f) hm hv hf).2
    have hEnt := (c.relaySlice_entropyAfterProbe S t f).2.2
    change awgnMI (κ f) t = entropyRelativeTo (κ f) volume - h f at hEnt
    change D f = awgnMI (κ f) t - entropyRelativeTo (κ f) volume + C + E f / (2 * v) at hKL
    linarith
  have hAvgE : (∫ f, E f ∂ρ) = ∫ p, cost (T p) ∂μ := by
    have hSwap (f : Fin M × Fin K) : E f = ∫ p, cost (f, p) ∂(G f) := by
      change (∫ p, costSwap f p ∂((G f).map Prod.swap)) = _
      exact integral_map measurable_swap.aemeasurable (hCostSwap f).aestronglyMeasurable
    simp_rw [hSwap]
    rw [← Measure.integral_compProd hInt, ← hLaw,
      integral_map hT.aemeasurable hCost.aestronglyMeasurable]
  change (∫ f, D f ∂ρ) = -(∫ f, h f ∂ρ) + C + (∫ p, cost (T p) ∂μ) / (2 * v)
  rw [integral_congr_ae hId, integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite (integrable_const C),
    integral_neg, integral_const, probReal_univ, one_smul, integral_div, hAvgE]

/-- If the reference variance equals the normalized error of its center, the conditional
divergence has the entropy-power formula in terms of the probe information. -/
theorem relayProbe_gaussianKL_at_risk [NeZero M] [NeZero K] (hn : 0 < n) (S t : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π]
    {est : (Fin M × Fin K) × V n → V n} (hEst : Measurable est)
    (hRisk : Integrable (fun p => nsq (c.Z S p - est ((p.1, c.J S p), c.relayProbe S t p)))
      (priorLaw n π))
    (hRiskPos : 0 < ∫ p, nsq (c.Z S p - est ((p.1, c.J S p), c.relayProbe S t p)) ∂(priorLaw n π)) :
    let μ := priorLaw n π
    let ρ := μ.map (fun p => (p.1, c.J S p))
    let κ := c.relaySliceKernel S
    let A f := awgnMarg (κ f) t
    let v := (1 / (n : ℝ)) * ∫ p, nsq (c.Z S p - est ((p.1, c.J S p), c.relayProbe S t p)) ∂μ
    let d := Real.exp (-2 * (condEnt μ (c.J S) Prod.fst / (n : ℝ)))
    let L := (2 / (n : ℝ)) * ∫ f, awgnMI (κ f) t ∂ρ
    let R f := gaussianProbeKernel (fun a => est (f, a)) v
    (1 / (n : ℝ)) * (∫ f, ∫ a, (klDiv (awgnPosterior (κ f) t a) (R f a)).toReal ∂(A f) ∂ρ) =
      (1 / 2 : ℝ) * Real.log (v * Real.exp L / d) := by
  let μ := priorLaw n π
  let ρ := μ.map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  let E := ∫ p, nsq (c.Z S p - est ((p.1, c.J S p), c.relayProbe S t p)) ∂μ
  let v := (1 / (n : ℝ)) * E
  let d := Real.exp (-2 * (condEnt μ (c.J S) Prod.fst / (n : ℝ)))
  let L := (2 / (n : ℝ)) * ∫ f, awgnMI (κ f) t ∂ρ
  let A f := awgnMarg (κ f) t
  let Q f := (awgnJoint (κ f) t).map Prod.swap
  let R f := gaussianProbeKernel (fun a => est (f, a)) v
  let H := ∫ f, entropyRelativeTo (Q f) ((A f).prod volume) ∂ρ
  let K := ∫ f, ∫ a, (klDiv (awgnPosterior (κ f) t a) (R f a)).toReal ∂(A f) ∂ρ
  have hnP : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd : 0 < d := Real.exp_pos _
  have hv : 0 < v := mul_pos (one_div_pos.mpr hnP) hRiskPos
  have hKL : K = -H + (n : ℝ) / 2 * Real.log (2 * Real.pi * v) + E / (2 * v) :=
    c.relayProbe_expectedGaussianKL S t π hEst hv hRisk
  have hH : (1 / (n : ℝ)) * H = (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * d) - L / 2 :=
    c.relayProbe_normalized_conditionalEntropy hn S t π
  have hEqE : E = (n : ℝ) * v := by
    dsimp only [v]
    field_simp [hnP.ne'] <;> ring
  have hNormalized : (1 / (n : ℝ)) * K =
      -((1 / (n : ℝ)) * H) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * v) + 1 / 2 := by
    rw [hKL, hEqE]
    field_simp [hnP.ne', hv.ne'] <;> ring
  have hLogG : Real.log (2 * Real.pi * v) = Real.log (2 * Real.pi) + Real.log v :=
    Real.log_mul (by positivity) hv.ne'
  have hLogH : Real.log (2 * Real.pi * Real.exp 1 * d) =
      Real.log (2 * Real.pi) + 1 + Real.log d := by
    rw [Real.log_mul (by positivity) hd.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hLogK : Real.log (v * Real.exp L / d) = Real.log v + L - Real.log d := by
    rw [Real.log_div (by positivity) hd.ne', Real.log_mul hv.ne' (Real.exp_pos _).ne', Real.log_exp]
  change (1 / (n : ℝ)) * K = _
  rw [hNormalized, hH, hLogG, hLogH, hLogK]
  ring

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
