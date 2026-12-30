import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialPlannedObservations
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialConditionedAllOld
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialWindowContainment
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialSlotRealization
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAdaptiveMeasurability
import Lean.Util.CollectAxioms

/-! Conditional drift and terminal savings for adaptive spatial report policies. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

/-- A measurable report policy inside a padded window obeys the conditional
drift and terminal-potential bounds for any integrable success process
with the actual decoded success as its increment. -/
theorem spatialAdaptive_fixedSeed_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (C D : Set α) (hC : MeasurableSet C) (hfin : μ C ≠ ∞)
    (hDC : D ⊆ C) (hpadding : μ (C \ D) ≠ 0)
    (policy : List (List GenieReveal) → Set α)
    (hpolicy : ∀ h, MeasurableSet (policy h)) (hwindow : ∀ h, policy h ⊆ D)
    (J : ℕ → PoissonCellConfiguration α → ℝ)
    (hJ : ∀ t, Integrable (J t) (spatialPoissonCellLaw μ C))
    (hJ₀ : J 0 =ᵐ[spatialPoissonCellLaw μ C] 0)
    (hincrement : ∀ t, ∀ᵐ z ∂spatialPoissonCellLaw μ C,
      let plan := spatialAdaptivePlan μ spatialPacketCount policy
      let p := plan t (adaptiveCountScanHistory plan t z)
      J (t + 1) z - J t z =
        if (genieDecode ⟨0, none⟩ (p.pieces.map GenieCountPiece.label) (p.report z)).counter = 1
        then 1 else 0)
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
    let Ψ := spatialAdaptivePotential μ spatialPacketCount policy c ψ₁ ψ₂
    (∀ t, P[operationalSlotGain J Ψ t | MeasurableSpace.comap (adaptiveCountScanHistory plan t) ⊤]
      ≤ᵐ[P] (fun _ => c)) ∧
      (∫ z, J T z ∂P) ≤ c * T - (∫ z, Ψ T z ∂P) ∧ (∫ z, J T z ∂P) ≤ c * T := by
  let P := spatialPoissonCellLaw μ C
  let plan := spatialAdaptivePlan μ spatialPacketCount policy
  let state := fun (_ : ℕ) h => spatialGeniePotentialState
    (fun S => (μ S).toNNReal) (spatialAdaptiveState μ policy h)
  let Ψ := spatialAdaptivePotential μ spatialPacketCount policy c ψ₁ ψ₂
  have hC₀ : μ C ≠ 0 := fun hz => hpadding (measure_mono_null sdiff_subset hz)
  letI : IsProbabilityMeasure (cond μ C) := cond_isProbabilityMeasure_of_finite hC₀ hfin
  letI : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (poissonConfigurationLaw (μ C).toNNReal (cond μ C))
    infer_instance
  have hcount (t : ℕ) (h : List (List GenieReveal))
      (p : GenieCountPiece (PoissonCellConfiguration α) (Set α))
      (hp : p ∈ (plan t h).pieces) : Measurable p.count :=
    spatialAdaptivePlan_count_measurable μ policy hpolicy t h p hp
  have hinit : (univ : Set (PoissonCellConfiguration α)) =ᵐ[P] (plan 0 []).before := by
    have he : (plan 0 []).before = univ :=
      spatialAdaptivePlan_init μ spatialPacketCount policy spatialPacketCount_union
    rw [he]
  have hcoherent (t : ℕ) (h : List (List GenieReveal)) (r : List GenieReveal)
      (hpos : P ((plan t h).after r) ≠ 0) :
      (plan t h).after r =ᵐ[P] (plan (t + 1) (r :: h)).before := by
    have he : (plan t h).after r = (plan (t + 1) (r :: h)).before :=
      spatialAdaptivePlan_coherent μ P spatialPacketCount policy spatialPacketCount_union t h r hpos
    rw [he]
  have hrealize (t : ℕ) (h : List (List GenieReveal))
      (hatom : P (adaptiveCountScanHistory plan t ⁻¹' {h}) ≠ 0) :
      Nonempty (OperationalSlotRealization (cond P ((plan t h).before))
        (operationalSlotGain J Ψ t) c β ψ₁ ψ₂) := by
    let cells := spatialAdaptiveState μ policy h
    let A := policy h
    let ν := cond P ((plan t h).before)
    let old := spatialPositiveOldCells μ cells
    let fresh := spatialFreshRegion A cells
    let hit := fun i : Fin old.length => (old.get i).region ∩ A
    let family : Fin (old.length + 1) → PoissonCellConfiguration α → ℕ :=
      Fin.cons (spatialSlotCount fresh) (fun i => spatialSlotCount (hit i))
    have hBefore : (plan t h).before = spatialGenieStateEvent spatialSlotCount cells :=
      spatialSlotCountPlan_before μ spatialPacketCount A cells spatialPacketCount_union
    have hνeq : ν = cond P (spatialGenieStateEvent spatialSlotCount cells) := by
      change cond P ((plan t h).before) = _
      rw [hBefore]
    have hevent : adaptiveCountScanHistory plan t ⁻¹' {h} =ᵐ[P]
        spatialGenieStateEvent spatialSlotCount cells :=
      spatialAdaptiveHistory_state μ P spatialPacketCount policy spatialPacketCount_union t h hatom
    have hstate : P (spatialGenieStateEvent spatialSlotCount cells) ≠ 0 :=
      fun hz => hatom ((measure_congr hevent).trans hz)
    have hm (cell : SpatialGenieCell α) (hcell : cell ∈ cells) : MeasurableSet cell.region :=
      spatialAdaptiveState_measurable μ policy hpolicy h cell hcell
    have hsub (cell : SpatialGenieCell α) (hcell : cell ∈ cells) : cell.region ⊆ C :=
      (spatialAdaptiveState_subset μ D policy hwindow h cell hcell).trans hDC
    have hfinOld (cell : SpatialGenieCell α) (hcell : cell ∈ cells) : μ cell.region ≠ ∞ :=
      measure_ne_top_of_subset (hsub cell hcell) hfin
    have hpair : cells.Pairwise (fun a b => Disjoint a.region b.region) :=
      spatialAdaptiveState_pairwise μ policy h
    have hremain : μ (spatialFreshRegion C cells) ≠ 0 :=
      spatialAdaptiveState_fresh_nonzero μ C D policy hwindow hpadding h
    have hfamily_eq :
        (fun i => spatialSlotCount (spatialSlotInspectionRegions old fresh hit i)) = family := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> rfl
    have hobs : IsProbabilityMeasure ν ∧ iIndepFun family ν ∧
        HasLaw (family 0) (poissonMeasure (μ fresh).toNNReal) ν ∧
        ∀ i : Fin old.length, HasLaw (family i.succ)
          (spatialInspectedCountLaw μ (old.get i).region (hit i) {n | (old.get i).status.allowed n}) ν := by
      rw [hνeq, ← hfamily_eq]
      exact spatialSlot_conditioned_allOld μ C A cells hC hfin (hpolicy h)
        ((hwindow h).trans hDC) hm hsub hpair hremain hstate
    obtain ⟨hprob, hindep, hfresh, hOld⟩ := hobs
    letI : IsProbabilityMeasure ν := hprob
    have hfamily := spatialPlannedObservations_exists μ A cells ν (hpolicy h) hm hfinOld
      hpair c β ψ₁ ψ₂ hβ hG₁ hG₂ hindep hOld
    exact spatialAdaptive_slotRealization μ P policy J hcount c β ψ₁ ψ₂ t h hatom
      (hincrement t) hfamily hfresh
  let data := FixedSeedOperationalScan.ofState P J c β ψ₁ ψ₂ hc₁ hψ₁ hψ₂ plan
    hcount hinit hcoherent state rfl hJ₀ hrealize
  change (∀ t, P[operationalSlotGain J Ψ t | MeasurableSpace.comap (adaptiveCountScanHistory plan t) ⊤]
    ≤ᵐ[P] (fun _ => c)) ∧
    (∫ z, J T z ∂P) ≤ c * T - (∫ z, Ψ T z ∂P) ∧ (∫ z, J T z ∂P) ≤ c * T
  refine ⟨fun t => ?_, ?_⟩
  · exact adaptive_scan_condExp_drift P data.plan data.count_measurable data.initial_state
      data.coherent hc.le ⟨hβ.le, hβ₁⟩ ψ₁ ψ₂ hψ hF J data.potential hJ data.potential_integrable data.realize t
  · exact adaptive_scan_expected_throughput P data.plan data.count_measurable data.initial_state
      data.coherent hc.le ⟨hβ.le, hβ₁⟩ ψ₁ ψ₂ hψ hF J data.potential hJ data.potential_integrable
      data.success_zero data.potential_zero data.potential_nonnegative data.realize T

open Lean Elab Command in
run_cmd do
  let n := ``spatialAdaptive_fixedSeed_bound
  let extra := (← Lean.collectAxioms n).filter
    (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
