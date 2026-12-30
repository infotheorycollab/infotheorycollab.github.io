import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAdaptiveGain

/-! Assemble the observed marked-packet slot on a positive history atom. -/

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- An aligned independent family of actual counts realizes the operational gain
for any spatial query policy.
The old indices are scanned in order and the fresh index is separate. -/
theorem spatialAdaptive_slotRealization {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (P : Measure (PoissonCellConfiguration α)) [IsProbabilityMeasure P]
    (policy : List (List GenieReveal) → Set α) (J : ℕ → PoissonCellConfiguration α → ℝ)
    (hcount : ∀ t h q, q ∈ (spatialAdaptivePlan μ spatialPacketCount policy t h).pieces →
      Measurable q.count)
    (c β : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t : ℕ) (h : List (List GenieReveal))
    (hpos : P (adaptiveCountScanHistory (spatialAdaptivePlan μ spatialPacketCount policy) t ⁻¹' {h}) ≠ 0)
    (hsuccess :
      let plan := spatialAdaptivePlan μ spatialPacketCount policy
      ∀ᵐ z ∂P,
        let p := plan t (adaptiveCountScanHistory plan t z)
        J (t + 1) z - J t z =
          if (genieDecode ⟨0, none⟩ (p.pieces.map GenieCountPiece.label) (p.report z)).counter = 1
          then 1 else 0)
    (hfamily :
      let cells := spatialAdaptiveState μ policy h
      let old := spatialOldPieces μ (policy h) cells
      let fresh := spatialFreshRegion (policy h) cells
      let ν := ProbabilityTheory.cond P ((spatialAdaptivePlan μ spatialPacketCount policy t h).before)
      ∃ q : Fin old.length → SpatialAccountingPiece (fun S => (μ S).toNNReal) spatialPacketCount ν,
        (∀ i, (q i).geometry = old.get i ∧ (q i).observation.step.summary.Admissible c β ∧
          ((q i).observation.step.atZero, (q i).observation.step.atOne) =
            (q i).accounting.cell.countGains c ψ₁ ψ₂) ∧
        iIndepFun (Fin.cons (α := fun _ : Fin (old.length + 1) => PoissonCellConfiguration α → ℕ)
          (spatialPacketCount fresh) (fun i => (q i).observation.count)) ν)
    (hfresh :
      let fresh := spatialFreshRegion (policy h) (spatialAdaptiveState μ policy h)
      HasLaw (spatialPacketCount fresh) (poissonMeasure (μ fresh).toNNReal)
        (ProbabilityTheory.cond P ((spatialAdaptivePlan μ spatialPacketCount policy t h).before))) :
    let plan := spatialAdaptivePlan μ spatialPacketCount policy
    let Ψ := spatialAdaptivePotential μ spatialPacketCount policy c ψ₁ ψ₂
    Nonempty (OperationalSlotRealization (ProbabilityTheory.cond P ((plan t h).before))
      (operationalSlotGain J Ψ t) c β ψ₁ ψ₂) := by
  let plan := spatialAdaptivePlan μ spatialPacketCount policy
  let cells := spatialAdaptiveState μ policy h
  let old := spatialOldPieces μ (policy h) cells
  let fresh := spatialFreshRegion (policy h) cells
  let x : ℝ≥0 := (μ fresh).toNNReal
  let ν := ProbabilityTheory.cond P ((plan t h).before)
  have hBefore : (plan t h).before = spatialGenieStateEvent spatialPacketCount cells :=
    spatialSlotCountPlan_before μ spatialPacketCount (policy h) cells spatialPacketCount_union
  have hAtom : adaptiveCountScanHistory plan t ⁻¹' {h} =ᵐ[P] (plan t h).before := by
    rw [hBefore]
    exact spatialAdaptiveHistory_state μ P spatialPacketCount policy spatialPacketCount_union t h hpos
  have hposBefore : P ((plan t h).before) ≠ 0 := by
    rw [← measure_congr hAtom]
    exact hpos
  let _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure hposBefore
  obtain ⟨q, hq, hindep⟩ := hfamily
  let ps := List.ofFn q
  have hpieces : ps.map SpatialAccountingPiece.geometry = old := by
    have he : (fun i => (q i).geometry) = old.get := funext fun i => (hq i).1
    rw [show ps = List.ofFn q from rfl, List.map_ofFn]
    change List.ofFn (fun i => (q i).geometry) = old
    rw [he, List.ofFn_get]
  have hbranches (p : SpatialAccountingPiece (fun S => (μ S).toNNReal) spatialPacketCount ν)
      (hp : p ∈ ps) : (p.observation.step.atZero, p.observation.step.atOne) =
        p.accounting.cell.countGains c ψ₁ ψ₂ := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact (hq i).2.2
  have hzero (z : PoissonCellConfiguration α) : spatialPacketCount ∅ z = 0 := by
    have he : spatialPacketCount ∅ z = spatialPacketCount ∅ z + spatialPacketCount ∅ z := by
      simpa only [Set.union_empty] using spatialPacketCount_union z ∅ ∅ disjoint_bot_left
    omega
  have hgain := spatialAdaptive_operationalSlotGain μ P spatialPacketCount policy
    spatialPacketCount_union hzero hcount J c ψ₁ ψ₂ t h hpos hsuccess ps hpieces hbranches
  let freshObs : OperationalCountObservation ν :=
    ⟨⟨poissonMeasure x, inferInstance, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩, spatialPacketCount fresh, hfresh⟩
  let observations : Fin (old.length + 1) → OperationalCountObservation ν :=
    Fin.cons (α := fun _ => OperationalCountObservation ν) freshObs (fun i => (q i).observation)
  let order : List (Fin (old.length + 1)) := List.ofFn Fin.succ
  have hobsIndep : iIndepFun (fun i => (observations i).count) ν := by
    have he : (fun i => (observations i).count) =
        Fin.cons (α := fun _ : Fin (old.length + 1) => PoissonCellConfiguration α → ℕ)
          (spatialPacketCount fresh) (fun i => (q i).observation.count) := by
      funext i
      cases i using Fin.cases
      · simp only [observations, Fin.cons_zero, freshObs]
      · simp only [observations, Fin.cons_succ]
    rwa [he]
  have horder : order.Nodup := List.nodup_ofFn_ofInjective (Fin.succ_injective _)
  have hadmissible : ∀ i ∈ order, (observations i).step.summary.Admissible c β := by
    intro i hi
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    simpa only [observations, Fin.cons_succ] using (hq j).2.1
  have hzero : (0 : Fin (old.length + 1)) ∉ order := by
    intro hi
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hi
    exact Fin.succ_ne_zero i hi
  have hlist : order.map observations =
      (ps.map SpatialAccountingPiece.accounting).map SlotAccountingPiece.observation := by
    simp only [order, ps, List.map_ofFn, Function.comp_def, observations, Fin.cons_succ,
      SpatialAccountingPiece.accounting]
    rfl
  have hfreshLaw : HasLaw (observations 0).count (poissonMeasure x) ν := by
    simpa only [observations, Fin.cons_zero, freshObs] using hfresh
  refine ⟨OperationalSlotRealization.ofIndependentFamily observations hobsIndep order horder
    hadmissible 0 hzero x hfreshLaw ?_⟩
  rw [hlist]
  simpa only [observations, Fin.cons_zero, freshObs] using hgain

/-- An aligned independent family of the actual old counts and the fresh
Poisson count realizes the operational gain of the marked packet run.
The old indices are scanned in order and the fresh index is separate. -/
theorem markedSpatialRun_slotRealization {τ η : Type*} [MeasurableSpace τ] [MeasurableSpace η]
    (μ : Measure (τ × η)) (P : Measure (PoissonCellConfiguration (τ × η))) [IsProbabilityMeasure P]
    (available : ℕ → Set τ) (decision : ℕ → List ℕ → τ × η → Bool)
    (hnull : ∀ t, ∀ᵐ z ∂P, markedSpatialNullCuts μ available decision t z)
    (hcount : ∀ t h q, q ∈ (markedSpatialPlan μ available decision t h).pieces → Measurable q.count)
    (c β : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t : ℕ) (h : List (List GenieReveal))
    (hpos : P (adaptiveCountScanHistory (markedSpatialPlan μ available decision) t ⁻¹' {h}) ≠ 0)
    (hfamily :
      let policy := markedSpatialPolicy available decision
      let cells := spatialAdaptiveState μ policy h
      let old := spatialOldPieces μ (policy h) cells
      let fresh := spatialFreshRegion (policy h) cells
      let ν := ProbabilityTheory.cond P ((markedSpatialPlan μ available decision t h).before)
      ∃ q : Fin old.length → SpatialAccountingPiece (fun S => (μ S).toNNReal) spatialPacketCount ν,
        (∀ i, (q i).geometry = old.get i ∧ (q i).observation.step.summary.Admissible c β ∧
          ((q i).observation.step.atZero, (q i).observation.step.atOne) =
            (q i).accounting.cell.countGains c ψ₁ ψ₂) ∧
        iIndepFun (Fin.cons (α := fun _ : Fin (old.length + 1) => PoissonCellConfiguration (τ × η) → ℕ)
          (spatialPacketCount fresh) (fun i => (q i).observation.count)) ν)
    (hfresh :
      let policy := markedSpatialPolicy available decision
      let fresh := spatialFreshRegion (policy h) (spatialAdaptiveState μ policy h)
      HasLaw (spatialPacketCount fresh) (poissonMeasure (μ fresh).toNNReal)
        (ProbabilityTheory.cond P ((markedSpatialPlan μ available decision t h).before))) :
    let plan := markedSpatialPlan μ available decision
    let policy := markedSpatialPolicy available decision
    let J := fun k z => (markedPacketRunSuccesses available decision k z : ℝ)
    let Ψ := spatialAdaptivePotential μ spatialPacketCount policy c ψ₁ ψ₂
    Nonempty (OperationalSlotRealization (ProbabilityTheory.cond P ((plan t h).before))
      (operationalSlotGain J Ψ t) c β ψ₁ ψ₂) := by
  refine spatialAdaptive_slotRealization μ P (markedSpatialPolicy available decision)
    (fun k z => (markedPacketRunSuccesses available decision k z : ℝ)) hcount c β ψ₁ ψ₂ t h
    hpos ?_ hfamily hfresh
  filter_upwards [markedSpatialRun_success_increment_ae μ P available decision hnull] with z hz
  have he := hz t
  dsimp only at he ⊢
  rw [CountScanPlan.reportFeedback_eq, PacketScanReport.feedback, PacketScanReport.decode] at he
  exact he

open Lean Elab Command in
run_cmd do
  for n in [``spatialAdaptive_slotRealization, ``markedSpatialRun_slotRealization] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
