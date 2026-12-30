import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryState
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryInnovationKL

/-! Averaging the innovation divergence over the finite relay state. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The state and history marginal is the mixture of the individual history marginals. -/
theorem relayProbeHistoryState_marginal {F : Type*} [MeasurableSpace F]
    [Countable F] [MeasurableSingletonClass F] {n j : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ] (u : ℝ) :
    (relayProbeHistoryStateJoint ρ κ j u).map (fun p => (p.1, p.2.2)) =
      ρ ⊗ₘ Kernel.ofFunOfCountable (fun f => (relayProbeHistoryJoint j (κ f) u).map Prod.snd) := by
  let K := Kernel.ofFunOfCountable (fun f => relayProbeHistoryJoint j (κ f) u)
  let R := Kernel.ofFunOfCountable (fun f => (relayProbeHistoryJoint j (κ f) u).map Prod.snd)
  haveI : IsMarkovKernel K := ⟨fun f => by
    change IsProbabilityMeasure (relayProbeHistoryJoint j (κ f) u)
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_relayProbeHistoryShift u).aemeasurable).2 inferInstance⟩
  change (relayProbeHistoryStateJoint ρ κ j u).map (Prod.map id Prod.snd) = ρ ⊗ₘ R
  rw [relayProbeHistoryStateJoint_eq_compProd]
  change (ρ ⊗ₘ K).map (Prod.map id Prod.snd) = ρ ⊗ₘ R
  rw [← Measure.compProd_map measurable_snd]
  congr 1
  ext f s hs
  rw [Kernel.map_apply _ measurable_snd]
  rfl

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The integrated innovation divergence of the actual relay history is the averaged
centered power minus the increment of the averaged probe information. -/
theorem relayProbeHistory_innovation_kl_prior [NeZero M] [NeZero K]
    (S : ℝ) {j : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (π : Measure (Fin M)) [IsProbabilityMeasure π]
    {m : (Fin M × Fin K) × (Fin j → V n) → V n} (hm : Measurable m)
    (hCentered : ∀ f : Fin M × Fin K,
      Integrable (fun p : (Fin j → V n) × V n => nsq (p.2 - m (f, p.1)))
        ((relayProbeHistoryJoint j (c.relaySliceKernel S f) u).map Prod.swap)) :
    let t := (j : ℝ) * u ^ 2
    let t' := ((j + 1 : ℕ) : ℝ) * u ^ 2
    let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
    let κ := c.relaySliceKernel S
    let R := (relayProbeHistoryStateJoint ρ κ j u).map (fun p => (p.1, p.2.2))
    let D := ∫⁻ a, klDiv (relayProbeInnovationKernel (relayProbeHistoryStatePosterior κ t) m u a)
      (gam n 1) ∂R
    D ≠ ⊤ ∧ D.toReal =
      (u ^ 2 / 2) * (∫ f, ∫ p, nsq (p.2 - m (f, p.1))
        ∂((relayProbeHistoryJoint j (κ f) u).map Prod.swap) ∂ρ) -
      ((∫ f, awgnMI (κ f) t' ∂ρ) - ∫ f, awgnMI (κ f) t ∂ρ) := by
  let F := Fin M × Fin K
  let H := Fin j → V n
  let t := (j : ℝ) * u ^ 2
  let t' := ((j + 1 : ℕ) : ℝ) * u ^ 2
  let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  let P (f : F) := relayProbeHistoryJoint j (κ f) u
  let Q (f : F) := (P f).map Prod.swap
  let B := Kernel.ofFunOfCountable (fun f => (P f).map Prod.snd)
  let κH := relayProbeHistoryStatePosterior (j := j) κ t
  let I := relayProbeInnovationKernel κH m u
  let R := (relayProbeHistoryStateJoint ρ κ j u).map (fun p => (p.1, p.2.2))
  let G (s : F × H) := klDiv (I s) (gam n 1)
  let D (f : F) := ∫⁻ a, G (f, a) ∂(B f)
  let V (f : F) := ∫ p, nsq (p.2 - m (f, p.1)) ∂(Q f)
  let L (f : F) := awgnMI (κ f) t
  let L' (f : F) := awgnMI (κ f) t'
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (c.measurable_J S)).aemeasurable).2 inferInstance
  haveI : IsMarkovKernel B := ⟨fun f => by
    haveI : IsProbabilityMeasure (P f) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_relayProbeHistoryShift u).aemeasurable).2 inferInstance
    change IsProbabilityMeasure ((P f).map Prod.snd)
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance⟩
  have hR : R = ρ ⊗ₘ B := relayProbeHistoryState_marginal ρ κ u
  have hG : Measurable G := measurable_relayProbeInnovation_klDiv κH hm hu
  have hCell (f : F) : D f ≠ ⊤ ∧ (D f).toReal = (u ^ 2 / 2) * V f - (L' f - L f) := by
    let mF (a : H) := m (f, a)
    have hmF : Measurable mF := hm.comp measurable_prodMk_left
    have hEq (a : H) : I (f, a) =
        relayProbeInnovationKernel (relayProbeHistoryPosterior (κ f) t) mF u a := by
      change relayProbeInnovationKernel κH m u (f, a) = _
      rw [relayProbeInnovationKernel_apply κH hm, relayProbeInnovationKernel_apply _ hmF]
      rfl
    have hD : D f = ∫⁻ a, klDiv
        (relayProbeInnovationKernel (relayProbeHistoryPosterior (κ f) t) mF u a) (gam n 1)
        ∂((P f).map Prod.snd) :=
      lintegral_congr fun a => congrArg (fun μ => klDiv μ (gam n 1)) (hEq a)
    rw [hD]
    exact relayProbeHistory_innovation_kl_eq (κ f) hu hmF
      (c.relaySlice_sq_integrable S f) (hCentered f)
  have hFin : (∫⁻ f, D f ∂ρ) ≠ ⊤ := by
    rw [lintegral_fintype]
    exact ENNReal.sum_ne_top.2 fun f _ => ENNReal.mul_ne_top (hCell f).1 (measure_ne_top _ _)
  change (∫⁻ s, G s ∂R) ≠ ⊤ ∧ (∫⁻ s, G s ∂R).toReal = _
  rw [hR, Measure.lintegral_compProd hG]
  change (∫⁻ f, D f ∂ρ) ≠ ⊤ ∧ (∫⁻ f, D f ∂ρ).toReal = _
  refine ⟨hFin, ?_⟩
  rw [← integral_toReal (measurable_of_finite D).aemeasurable
    (ae_of_all _ fun f => (hCell f).1.lt_top),
    integral_congr_ae (ae_of_all _ fun f => (hCell f).2)]
  change (∫ f, (u ^ 2 / 2) * V f - (L' f - L f) ∂ρ) =
    (u ^ 2 / 2) * (∫ f, V f ∂ρ) - ((∫ f, L' f ∂ρ) - ∫ f, L f ∂ρ)
  have iV : Integrable V ρ := Integrable.of_finite
  have iL : Integrable L ρ := Integrable.of_finite
  have iL' : Integrable L' ρ := Integrable.of_finite
  calc
    _ = (∫ f, (u ^ 2 / 2) * V f ∂ρ) - (∫ f, L' f - L f ∂ρ) :=
      integral_sub (iV.const_mul _) (iL'.sub iL)
    _ = _ := by rw [integral_const_mul, integral_sub iL' iL]

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
