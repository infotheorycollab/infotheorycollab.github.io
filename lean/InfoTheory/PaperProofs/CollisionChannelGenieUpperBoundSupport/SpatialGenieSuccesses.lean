import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialPacketRun

/-! Successes of an arbitrary adaptive count-two genie policy. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

variable {Ω ι : Type*}

/-- The report-driven genie success count. A slot succeeds exactly when its
stopped scan decodes to one observed packet. -/
def spatialGenieRunSuccesses (plan : ℕ → List (List GenieReveal) → CountScanPlan Ω ι) :
    ℕ → Ω → ℝ
  | 0, _ => 0
  | t + 1, ω =>
    let p := plan t (adaptiveCountScanHistory plan t ω)
    spatialGenieRunSuccesses plan t ω + if genieReportFeedback (p.report ω) = 1 then 1 else 0

theorem spatialGenieRunSuccesses_increment
    (plan : ℕ → List (List GenieReveal) → CountScanPlan Ω ι) (t : ℕ) (ω : Ω) :
    let p := plan t (adaptiveCountScanHistory plan t ω)
    spatialGenieRunSuccesses plan (t + 1) ω - spatialGenieRunSuccesses plan t ω =
      if (genieDecode ⟨0, none⟩ (p.pieces.map GenieCountPiece.label) (p.report ω)).counter = 1
      then 1 else 0 := by
  dsimp only
  rw [spatialGenieRunSuccesses, add_sub_cancel_left, CountScanPlan.reportFeedback_eq]
  rfl

theorem spatialGenieRunSuccesses_measurable [MeasurableSpace Ω]
    (plan : ℕ → List (List GenieReveal) → CountScanPlan Ω ι)
    (hcount : ∀ t h p, p ∈ (plan t h).pieces → Measurable p.count) (T : ℕ) :
    Measurable (spatialGenieRunSuccesses plan T) := by
  induction T with
  | zero => exact measurable_const
  | succ t ih =>
    let f := fun (h : List (List GenieReveal)) =>
      if genieReportFeedback (h.head?.getD []) = 1 then (1 : ℝ) else 0
    have hm : @Measurable (List (List GenieReveal)) ℝ ⊤ _ f := Measurable.of_comap_le le_top
    exact ih.add (hm.comp (adaptiveCountScanHistory_measurable plan hcount (t + 1)))

theorem spatialGenieRunSuccesses_bounds (plan : ℕ → List (List GenieReveal) → CountScanPlan Ω ι)
    (T : ℕ) (ω : Ω) : spatialGenieRunSuccesses plan T ω ∈ Set.Icc 0 (T : ℝ) := by
  induction T with
  | zero => simp [spatialGenieRunSuccesses]
  | succ t ih =>
    rw [spatialGenieRunSuccesses, Nat.cast_succ]
    have hlo := ih.1
    have hhi := ih.2
    split <;> exact ⟨by linarith, by linarith⟩

theorem spatialGenieRunSuccesses_integrable [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (plan : ℕ → List (List GenieReveal) → CountScanPlan Ω ι)
    (hcount : ∀ t h p, p ∈ (plan t h).pieces → Measurable p.count) (T : ℕ) :
    Integrable (spatialGenieRunSuccesses plan T) P := by
  apply Integrable.of_bound (spatialGenieRunSuccesses_measurable plan hcount T).aestronglyMeasurable T
  exact Filter.Eventually.of_forall fun ω => by
    obtain ⟨h₁, h₂⟩ := spatialGenieRunSuccesses_bounds plan T ω
    rwa [Real.norm_eq_abs, abs_of_nonneg h₁]

/-- The count-one increments of an actual marked CRA agree with the genie
successes for its embedded report policy. -/
theorem markedSpatialRun_successes_eq_genie_ae
    {τ η : Type*} [MeasurableSpace τ] [MeasurableSpace η]
    (μ : Measure (τ × η)) (P : Measure (PoissonCellConfiguration (τ × η)))
    (available : ℕ → Set τ) (decision : ℕ → List ℕ → τ × η → Bool)
    (hnull : ∀ t, ∀ᵐ z ∂P, markedSpatialNullCuts μ available decision t z) :
    ∀ᵐ z ∂P, ∀ T, (markedPacketRunSuccesses available decision T z : ℝ) =
      spatialGenieRunSuccesses (markedSpatialPlan μ available decision) T z := by
  filter_upwards [markedSpatialRun_success_increment_ae μ P available decision hnull] with z hz T
  induction T with
  | zero => simp [markedPacketRunSuccesses, packetSlotSuccessCount, spatialGenieRunSuccesses]
  | succ t ih =>
    rw [spatialGenieRunSuccesses, ← ih]
    have he := hz t
    dsimp only at he
    linarith only [he]

open Lean Elab Command in
run_cmd do
  for n in [``spatialGenieRunSuccesses_increment, ``spatialGenieRunSuccesses_measurable,
      ``spatialGenieRunSuccesses_bounds, ``spatialGenieRunSuccesses_integrable,
      ``markedSpatialRun_successes_eq_genie_ae] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
