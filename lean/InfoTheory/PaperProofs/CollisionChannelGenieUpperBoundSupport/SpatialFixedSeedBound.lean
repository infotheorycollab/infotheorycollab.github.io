import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAdaptivePaddedBound
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialNullCuts
import Lean.Util.CollectAxioms

/-! The finite-window throughput bound for the actual marked packet run. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {τ η : Type*} [MeasurableSpace τ] [MeasurableSpace η]

private theorem markedPacketRunSuccesses_zero_ae
    (P : Measure (PoissonCellConfiguration (τ × η)))
    (available : ℕ → Set τ) (decision : ℕ → List ℕ → τ × η → Bool) :
    (fun z => (markedPacketRunSuccesses available decision 0 z : ℝ)) =ᵐ[P] 0 := by
  exact Filter.Eventually.of_forall fun z => by
    simp [markedPacketRunSuccesses, packetSlotSuccessCount]

private theorem markedPacketRunSuccesses_integrable_of_nullCuts
    (μ : Measure (τ × η)) (P : Measure (PoissonCellConfiguration (τ × η))) [IsProbabilityMeasure P]
    (available : ℕ → Set τ) (decision : ℕ → List ℕ → τ × η → Bool)
    (hnull : ∀ t, ∀ᵐ z ∂P, markedSpatialNullCuts μ available decision t z)
    (hcount : ∀ t h p, p ∈ (markedSpatialPlan μ available decision t h).pieces → Measurable p.count)
    (T : ℕ) :
    Integrable (fun z => (markedPacketRunSuccesses available decision T z : ℝ)) P := by
  let plan := markedSpatialPlan μ available decision
  let J := fun t z => (markedPacketRunSuccesses available decision t z : ℝ)
  have hGain := markedSpatialRun_success_increment_ae μ P available decision hnull
  change Integrable (J T) P
  induction T with
  | zero =>
    have hi : Integrable (0 : PoissonCellConfiguration (τ × η) → ℝ) P := integrable_const 0
    exact hi.congr (markedPacketRunSuccesses_zero_ae P available decision).symm
  | succ t ih =>
    let latest := fun (h : List (List GenieReveal)) => h.head?.getD []
    let gain := fun r : List GenieReveal => if genieReportFeedback r = 1 then (1 : ℝ) else 0
    let δ := fun z => gain (latest (adaptiveCountScanHistory plan (t + 1) z))
    have hg : @Measurable (List (List GenieReveal)) ℝ ⊤ _ (gain ∘ latest) :=
      Measurable.of_comap_le le_top
    have hm : Measurable δ := hg.comp (adaptiveCountScanHistory_measurable plan hcount (t + 1))
    have hi : Integrable δ P := by
      apply Integrable.of_bound hm.aestronglyMeasurable 1
      exact Filter.Eventually.of_forall fun z => by
        change ‖if genieReportFeedback (latest (adaptiveCountScanHistory plan (t + 1) z)) = 1
          then (1 : ℝ) else 0‖ ≤ 1
        split <;> simp
    refine (ih.add hi).congr ?_
    filter_upwards [hGain] with z hz
    have he := hz t
    change J (t + 1) z - J t z = δ z at he
    change J t z + δ z = J (t + 1) z
    linarith only [he]

/-- A fixed-seed marked-packet policy in a finite padded ambient window
has expected successes at most the certified constant times the horizon. -/
theorem spatialFixedSeed_expected_throughput
    (μ : Measure (τ × η)) (C D : Set (τ × η)) (hC : MeasurableSet C) (hfin : μ C ≠ ∞)
    (hDC : D ⊆ C) (hpadding : μ (C \ D) ≠ 0)
    (available : ℕ → Set τ) (decision : ℕ → List ℕ → τ × η → Bool)
    (ha : ∀ t, MeasurableSet (available t)) (hd : ∀ t h, Measurable (decision t h))
    (hquery : ∀ t h, markedPacketTestRegion available decision t h ⊆ D)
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
    (∫ z, (markedPacketRunSuccesses available decision T z : ℝ) ∂(spatialPoissonCellLaw μ C)) ≤ c * T := by
  let P := spatialPoissonCellLaw μ C
  let policy := markedSpatialPolicy available decision
  let plan := markedSpatialPlan μ available decision
  let J := fun t z => (markedPacketRunSuccesses available decision t z : ℝ)
  have hC₀ : μ C ≠ 0 := fun hz => hpadding (measure_mono_null sdiff_subset hz)
  letI : IsProbabilityMeasure (cond μ C) := cond_isProbabilityMeasure_of_finite hC₀ hfin
  letI : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (poissonConfigurationLaw (μ C).toNNReal (cond μ C))
    infer_instance
  have hpolicy (h : List (List GenieReveal)) : MeasurableSet (policy h) :=
    ((ha h.length).prod MeasurableSet.univ).inter
      ((hd h.length (h.map genieReportFeedback)) (measurableSet_singleton true))
  have hwindow (h : List (List GenieReveal)) : policy h ⊆ D :=
    hquery h.length (h.map genieReportFeedback)
  have hcount (t : ℕ) (h : List (List GenieReveal))
      (p : GenieCountPiece (PoissonCellConfiguration (τ × η)) (Set (τ × η)))
      (hp : p ∈ (plan t h).pieces) : Measurable p.count :=
    spatialAdaptivePlan_count_measurable μ policy hpolicy t h p hp
  have hnull (t : ℕ) : ∀ᵐ z ∂P, markedSpatialNullCuts μ available decision t z :=
    all_ae_of (markedSpatialNullCuts_poisson_ae μ hC hfin available decision ha hd) t
  have hJ : ∀ t, Integrable (J t) P :=
    markedPacketRunSuccesses_integrable_of_nullCuts μ P available decision hnull hcount
  have hincrement (t : ℕ) : ∀ᵐ z ∂P,
      let p := plan t (adaptiveCountScanHistory plan t z)
      J (t + 1) z - J t z =
        if (genieDecode ⟨0, none⟩ (p.pieces.map GenieCountPiece.label) (p.report z)).counter = 1
        then 1 else 0 := by
    filter_upwards [markedSpatialRun_success_increment_ae μ P available decision hnull] with z hz
    let p := plan t (adaptiveCountScanHistory plan t z)
    have hreport := p.reportFeedback_eq z
    change genieReportFeedback (p.report z) =
      (genieDecode ⟨0, none⟩ (p.pieces.map GenieCountPiece.label) (p.report z)).counter at hreport
    change J (t + 1) z - J t z =
      if (genieDecode ⟨0, none⟩ (p.pieces.map GenieCountPiece.label) (p.report z)).counter = 1
      then 1 else 0
    rw [← hreport]
    exact hz t
  exact (spatialAdaptive_fixedSeed_bound μ C D hC hfin hDC hpadding policy hpolicy hwindow J hJ
    (markedPacketRunSuccesses_zero_ae P available decision) hincrement
    c β ψ₁ ψ₂ hc hc₁ hβ hβ₁ hψ₁ hψ₂ hψ hF hG₁ hG₂ T).2.2

open Lean Elab Command in
run_cmd do
  let n := ``spatialFixedSeed_expected_throughput
  let extra := (← Lean.collectAxioms n).filter
    (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
