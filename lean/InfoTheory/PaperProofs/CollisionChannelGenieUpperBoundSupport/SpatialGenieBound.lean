import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAdaptivePaddedBound
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialGenieSuccesses

/-! Drift and throughput of the actual count-two genie in a finite window. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- Every measurable adaptive query policy inside the padded ambient window
satisfies the conditional drift and terminal-potential bound. -/
theorem spatialGenieRun_drift_and_throughput
    (μ : Measure α) (C D : Set α) (hC : MeasurableSet C) (hfin : μ C ≠ ∞)
    (hDC : D ⊆ C) (hpadding : μ (C \ D) ≠ 0)
    (policy : List (List GenieReveal) → Set α)
    (hpolicy : ∀ h, MeasurableSet (policy h)) (hwindow : ∀ h, policy h ⊆ D)
    (c β : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hψ₁ : ∀ x, 0 ≤ x → 0 ≤ ψ₁ x) (hψ₂ : ∀ x, 0 ≤ x → 0 ≤ ψ₂ x)
    (hψ : ∀ x : ℝ≥0, ψ₁ x ≤ c)
    (hF : ∀ x : ℝ≥0, 0 < (x : ℝ) → shadowSup β (freshT₀ ψ₂ x) (freshB c ψ₁ x) c ≤ 0)
    (hG₁ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gOneCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0)
    (hG₂ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gTwoCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0)
    (T : ℕ) :
    let P := spatialPoissonCellLaw μ C
    let plan := spatialAdaptivePlan μ spatialPacketCount policy
    let J := spatialGenieRunSuccesses plan
    let Ψ := spatialAdaptivePotential μ spatialPacketCount policy c ψ₁ ψ₂
    (∀ t, P[operationalSlotGain J Ψ t | MeasurableSpace.comap (adaptiveCountScanHistory plan t) ⊤]
      ≤ᵐ[P] (fun _ => c)) ∧
      (∫ z, J T z ∂P) ≤ c * T - (∫ z, Ψ T z ∂P) ∧
      (∫ z, J T z ∂P) ≤ c * T := by
  let P := spatialPoissonCellLaw μ C
  let plan := spatialAdaptivePlan μ spatialPacketCount policy
  have hC₀ : μ C ≠ 0 := fun hz => hpadding (measure_mono_null sdiff_subset hz)
  letI : IsProbabilityMeasure (cond μ C) := cond_isProbabilityMeasure_of_finite hC₀ hfin
  letI : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (poissonConfigurationLaw (μ C).toNNReal (cond μ C))
    infer_instance
  exact spatialAdaptive_fixedSeed_bound μ C D hC hfin hDC hpadding policy hpolicy hwindow
    (spatialGenieRunSuccesses plan)
    (spatialGenieRunSuccesses_integrable P plan (spatialAdaptivePlan_count_measurable μ policy hpolicy))
    (Filter.Eventually.of_forall fun _ => rfl)
    (fun t => Filter.Eventually.of_forall (spatialGenieRunSuccesses_increment plan t))
    c β ψ₁ ψ₂ hc hc₁ hβ hβ₁ hψ₁ hψ₂ hψ hF hG₁ hG₂ T

open Lean Elab Command in
run_cmd do
  let n := ``spatialGenieRun_drift_and_throughput
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
