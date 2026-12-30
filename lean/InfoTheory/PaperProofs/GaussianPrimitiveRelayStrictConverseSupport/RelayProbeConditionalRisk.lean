import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeMoments
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeRisk

/-! The operational relay probe risk as an average of risks in the actual relay cells. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- For a finite set of distinct codewords with any prior, the minimum mean squared error
given the codeword, relay index and probe equals the average error of the cell estimators. -/
theorem relayProbe_risk_eq_fibreAverage [NeZero M] [NeZero K] (hinj : Function.Injective c.x)
    (S t : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    sInf {e : ℝ | ∃ est : (V n × Fin K) × V n → V n, Measurable est ∧
      Integrable (fun p => nsq (c.Z S p - est ((c.x p.1, c.J S p), c.relayProbe S t p))) (priorLaw n π) ∧
      e = ∫ p, nsq (c.Z S p - est ((c.x p.1, c.J S p), c.relayProbe S t p)) ∂(priorLaw n π)} =
      ∫ f, awgnMMSE (c.relaySliceKernel S f) t
        ∂((priorLaw n π).map (fun p => (p.1, c.J S p))) := by
  let μ := priorLaw n π
  let ρ := μ.map (fun p => (p.1, c.J S p))
  let κ := c.relayProbeKernel S t
  let T (p : Fin M × V n × V n) := ((p.1, c.J S p), (c.Z S p, c.relayProbe S t p))
  let E (p : (Fin M × Fin K) × V n) := ((c.x p.1.1, p.1.2), p.2)
  let O (p : (Fin M × Fin K) × V n × V n) := (p.1, p.2.2)
  have hProbe : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
      (measurable_snd.comp measurable_snd)
  have hT : Measurable T := (measurable_fst.prodMk (c.measurable_J S)).prodMk
    ((c.measurable_Z S).prodMk hProbe)
  have hO : Measurable O := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hE : Measurable E := (((measurable_of_finite c.x).comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hX : MeasurableEmbedding c.x :=
    ⟨hinj, measurable_of_finite c.x, fun {s} _ => (s.toFinite.image c.x).measurableSet⟩
  let D (p : (V n × Fin K) × V n) := ((hX.invFun p.1.1, p.1.2), p.2)
  have hD : Measurable D := ((hX.measurable_invFun.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hDE (p : (Fin M × Fin K) × V n) : D (E p) = p := by
    simp only [D, E, hX.leftInverse_invFun p.1.1, Prod.eta]
  have hLaw : μ.map T = ρ ⊗ₘ κ := c.relayProbe_jointLaw_prior S t π
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (c.measurable_J S)).aemeasurable).2 inferInstance
  refine (congrArg sInf ?_).trans
    (probeRisk_eq_integral_awgnMMSE ρ κ (c.relaySliceKernel S) t
      (fun _ => rfl) (c.relaySlice_sq_integrable S))
  ext e
  constructor
  · rintro ⟨est, hEst, hInt, rfl⟩
    let g := est ∘ E
    have hg : Measurable g := hEst.comp hE
    let cost (p : (Fin M × Fin K) × V n × V n) := nsq (p.2.1 - g (O p))
    have hc : Measurable cost :=
      measurable_nsq.comp ((measurable_fst.comp measurable_snd).sub (hg.comp hO))
    have hIntG : Integrable cost (ρ ⊗ₘ κ) := by
      rw [← hLaw]
      exact (integrable_map_measure hc.aestronglyMeasurable hT.aemeasurable).2 hInt
    refine ⟨g, hg, hIntG, ?_⟩
    change (∫ p, cost (T p) ∂μ) = ∫ p, cost p ∂(ρ ⊗ₘ κ)
    rw [← hLaw, integral_map hT.aemeasurable hc.aestronglyMeasurable]
  · rintro ⟨g, hg, hIntG, rfl⟩
    let est := g ∘ D
    let cost (p : (Fin M × Fin K) × V n × V n) := nsq (p.2.1 - g (O p))
    have hc : Measurable cost :=
      measurable_nsq.comp ((measurable_fst.comp measurable_snd).sub (hg.comp hO))
    have hEq (p : Fin M × V n × V n) :
        nsq (c.Z S p - est ((c.x p.1, c.J S p), c.relayProbe S t p)) = cost (T p) := by
      change nsq (c.Z S p - g (D (E (O (T p))))) = _
      rw [hDE]
    refine ⟨est, hg.comp hD, ?_, ?_⟩
    · simp_rw [hEq]
      rw [← hLaw] at hIntG
      exact (integrable_map_measure hc.aestronglyMeasurable hT.aemeasurable).1 hIntG
    · simp_rw [hEq]
      change (∫ p, cost p ∂(ρ ⊗ₘ κ)) = ∫ p, cost (T p) ∂μ
      rw [← hLaw, integral_map hT.aemeasurable hc.aestronglyMeasurable]

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
