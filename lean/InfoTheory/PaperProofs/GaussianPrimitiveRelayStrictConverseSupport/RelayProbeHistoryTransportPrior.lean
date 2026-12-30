import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryRiskPrior
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateInnovationKL
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInformationIncrement
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationTransport

/-! The conditional coupling cost on the actual relay history. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The next centered observation of any finite relay history can be
coupled to an independent standard Gaussian at the exact I–MMSE risk-decrement
cost in the manuscript's normalization. -/
theorem relayProbeHistory_transportCost_prior [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE) (hinj : Function.Injective c.x)
    (S : ℝ) (j : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let t := (j : ℝ) * u ^ 2
    let t' := ((j + 1 : ℕ) : ℝ) * u ^ 2
    let F := Fin M × Fin K
    let H := Fin j → V n
    let O := F × H
    let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
    let κ := c.relaySliceKernel S
    let R := (relayProbeHistoryStateJoint ρ κ j u).map (fun p => (p.1, p.2.2))
    let m (p : O) := c.relayProbeStateMean S t (p.1, relayProbeHistoryStatistic p.2)
    let χ := relayProbeInnovationKernel (relayProbeHistoryStatePosterior κ t) m u
    ∃ (η : Kernel (O × V n) (V n)) (_ : IsMarkovKernel η),
      (∀ᵐ f ∂R, (χ f).bind (fun a => η (f, a)) = gam n 1) ∧
      let J := (R ⊗ₘ χ) ⊗ₘ η
      Integrable (fun p => nsq (p.1.2 - p.2)) J ∧
      (1 / (n : ℝ)) * (∫ p, nsq (p.1.2 - p.2) ∂J) ≤
        u ^ 2 * (c.relayProbeMeanRisk_prior S t π - c.relayProbeMeanRisk_prior S t' π) := by
  let t := (j : ℝ) * u ^ 2
  let t' := ((j + 1 : ℕ) : ℝ) * u ^ 2
  let F := Fin M × Fin K
  let H := Fin j → V n
  let O := F × H
  let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  let P (f : F) := relayProbeHistoryJoint j (κ f) u
  let Q (f : F) := (P f).map Prod.swap
  let J₀ := relayProbeHistoryStateJoint ρ κ j u
  let R := J₀.map (fun p => (p.1, p.2.2))
  let m (p : O) := c.relayProbeStateMean S t (p.1, relayProbeHistoryStatistic p.2)
  let χ := relayProbeInnovationKernel (relayProbeHistoryStatePosterior κ t) m u
  let D := ∫⁻ f, klDiv (χ f) (gam n 1) ∂R
  let risk (f : F) := ∫ p, nsq (p.2 - m (f, p.1)) ∂(Q f)
  let I₀ (f : F) := awgnMI (κ f) t
  let I₁ (f : F) := awgnMI (κ f) t'
  let g (p : F × V n × H) := nsq (p.2.1 - m (p.1, p.2.2))
  let B := Kernel.ofFunOfCountable P
  have hm : Measurable m := (c.measurable_relayProbeStateMean S t).comp
    (measurable_fst.prodMk (measurable_relayProbeHistoryStatistic.comp measurable_snd))
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.prodMk (c.measurable_J S)).aemeasurable).2 inferInstance
  haveI : IsMarkovKernel B := ⟨fun f => by
    change IsProbabilityMeasure (P f)
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_relayProbeHistoryShift u).aemeasurable).2 inferInstance⟩
  have hJ₀ : J₀ = ρ ⊗ₘ B := relayProbeHistoryStateJoint_eq_compProd ρ κ j u
  haveI : IsProbabilityMeasure J₀ := hJ₀.symm ▸ inferInstanceAs (IsProbabilityMeasure (ρ ⊗ₘ B))
  haveI : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).aemeasurable).2 inferInstance
  haveI : IsMarkovKernel χ := relayProbeInnovationKernel_isMarkov _ hm u
  obtain ⟨hInt, hG₀, hRisk₀⟩ := c.relayProbeHistory_residual_prior hinj S j hu π
  have hGf (f : F) : Measurable (fun p : H × V n => nsq (p.2 - m (f, p.1))) :=
    measurable_nsq.comp (measurable_snd.sub (hm.comp (measurable_const.prodMk measurable_fst)))
  have hCent (f : F) : Integrable (fun p : H × V n => nsq (p.2 - m (f, p.1))) (Q f) :=
    (integrable_map_measure (hGf f).aestronglyMeasurable measurable_swap.aemeasurable).2 (hInt f)
  have hG : Integrable g (ρ ⊗ₘ B) := hJ₀ ▸ hG₀
  have hAvg : (∫ p, g p ∂J₀) = ∫ f, risk f ∂ρ := by
    rw [hJ₀, Measure.integral_compProd hG]
    exact integral_congr_ae (ae_of_all _ fun f =>
      (integral_map measurable_swap.aemeasurable (hGf f).aestronglyMeasurable).symm)
  have hRisk : (1 / (n : ℝ)) * (∫ f, risk f ∂ρ) = c.relayProbeMeanRisk_prior S t π := by
    rw [← hAvg]
    exact hRisk₀
  obtain ⟨hFin, hD⟩ := c.relayProbeHistory_innovation_kl_prior S hu π hm hCent
  obtain ⟨η, hη, hLaw, hIntCost, hCost⟩ := conditionalGaussianT2_integrated_cost hCT R χ hFin
  have hStep : t + u ^ 2 = t' := by simp [t, t', Nat.cast_add]; ring
  have hNonneg : 0 ≤ t := by dsimp [t]; positivity
  have hSlope := c.relayProbeInformation_increment_lower hIM hinj S π hNonneg (sq_nonneg u)
  rw [hStep] at hSlope
  change u ^ 2 * c.relayProbeMeanRisk_prior S t' π ≤
    (2 / (n : ℝ)) * (∫ f, I₁ f ∂ρ) - (2 / (n : ℝ)) * (∫ f, I₀ f ∂ρ) at hSlope
  refine ⟨η, hη, hLaw, hIntCost, ?_⟩
  calc
    _ ≤ (1 / (n : ℝ)) * (2 * D.toReal) :=
      mul_le_mul_of_nonneg_left hCost (one_div_nonneg.mpr (Nat.cast_nonneg n))
    _ = u ^ 2 * c.relayProbeMeanRisk_prior S t π -
        ((2 / (n : ℝ)) * (∫ f, I₁ f ∂ρ) - (2 / (n : ℝ)) * (∫ f, I₀ f ∂ρ)) := by
      change D.toReal = (u ^ 2 / 2) * (∫ f, risk f ∂ρ) -
        ((∫ f, I₁ f ∂ρ) - ∫ f, I₀ f ∂ρ) at hD
      rw [hD, ← hRisk]
      ring
    _ ≤ _ := by rw [mul_sub]; exact sub_le_sub_left hSlope _

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
