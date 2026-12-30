import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialSlotLaw
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAdaptiveMeasurability
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialPacketRun
import Lean.Util.CollectAxioms

/-! The concrete marked-packet replay has no packets in skipped null cuts. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- All packet positions of a local spatial Poisson configuration are
almost surely in its ambient region, even when its intensity is zero. -/
theorem spatialPoissonCell_positions_mem_ae (μ : Measure α) {C : Set α}
    (hC : MeasurableSet C) (hfin : μ C ≠ ∞) :
    ∀ᵐ z ∂spatialPoissonCellLaw μ C, ∀ i, z.2 i ∈ C := by
  let good := {z : PoissonCellConfiguration α | ∀ i, z.2 i ∈ C}
  have hg : MeasurableSet good := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    change MeasurableSet {x : Fin n → α | ∀ i, x i ∈ C}
    have he : {x : Fin n → α | ∀ i, x i ∈ C} = ⋂ i, (fun x : Fin n → α => x i) ⁻¹' C := by
      ext x
      simp
    rw [he]
    exact MeasurableSet.iInter fun i => hC.preimage (measurable_pi_apply i)
  rw [ae_iff]
  change spatialPoissonCellLaw μ C goodᶜ = 0
  by_cases hz : μ C = 0
  · rw [spatial_poisson_null_cell μ C hz, Measure.dirac_apply' _ hg.compl]
    have he : (⟨0, Fin.elim0⟩ : PoissonCellConfiguration α) ∉ goodᶜ := by
      intro hb
      exact hb (fun i => Fin.elim0 i)
    simp [he]
  · let ν := cond μ C
    letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hz hfin
    change poissonConfigurationLaw (μ C).toNNReal ν goodᶜ = 0
    rw [poissonConfigurationLaw, Measure.sum_apply _ hg.compl, tsum_eq_zero_iff]
    intro n
    let W := Measure.pi (fun _ : Fin n => ν)
    let mk := Sigma.mk (β := fun k : ℕ => Fin k → α) n
    have hmk : Measurable mk := by
      intro B hB
      exact (MeasurableSpace.measurableSet_iInf.mp hB) n
    have hcoordinate (i : Fin n) : ∀ᵐ x ∂W, x i ∈ C := by
      apply (ae_map_iff (measurable_pi_apply i).aemeasurable hC).mp
      have hval : W.map (fun x => x i) = ν :=
        (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
      rw [hval]
      exact ae_cond_mem hC
    have hlocal : W (mk ⁻¹' goodᶜ) = 0 :=
      ae_iff.mp (ae_all_iff.mpr hcoordinate)
    change ((poissonMeasure (μ C).toNNReal {n}) • W.map mk) goodᶜ = 0
    rw [smul_apply, smul_eq_mul, Measure.map_apply hmk hg.compl, hlocal, mul_zero]

/-- Every measurable null region has zero actual packet count. The region
may extend outside the ambient cell, since the configuration is supported
on the ambient cell. -/
theorem spatialPoissonCell_null_region_count_ae (μ : Measure α) {C R : Set α}
    (hC : MeasurableSet C) (hfin : μ C ≠ ∞) (hR : MeasurableSet R) (hnull : μ R = 0) :
    spatialSlotCount R =ᵐ[spatialPoissonCellLaw μ C] (fun _ => 0) := by
  let M := spatialPoissonCellLaw μ C
  letI : IsProbabilityMeasure M := by
    by_cases h₀ : μ C = 0
    · change IsProbabilityMeasure (spatialPoissonCellLaw μ C)
      rw [spatial_poisson_null_cell μ C h₀]
      infer_instance
    · letI := cond_isProbabilityMeasure_of_finite h₀ hfin
      change IsProbabilityMeasure (poissonConfigurationLaw (μ C).toNNReal (cond μ C))
      infer_instance
  have hclip : spatialSlotCount (C ∩ R) =ᵐ[M] (fun _ => 0) := by
    have hz := spatialSlot_null_count_given_state μ hC (hC.inter hR) inter_subset_left hfin
      (measure_mono_null inter_subset_right hnull) univ
    change spatialSlotCount (C ∩ R) =ᵐ[cond M univ] (fun _ => 0) at hz
    simpa only [cond_univ] using hz
  filter_upwards [spatialPoissonCell_positions_mem_ae μ hC hfin, hclip] with z hs hz
  have he : poissonPositionMarks R z.2 = poissonPositionMarks (C ∩ R) z.2 := by
    ext i
    exact ⟨fun hi => ⟨hs i, hi⟩, fun hi => hi.2⟩
  change (poissonPositionMarks R z.2).ncard = 0
  rw [he]
  exact hz

variable {τ β : Type*} [MeasurableSpace τ] [MeasurableSpace β]

/-- All skipped null cuts contain no packet, simultaneously over the full
adaptive run. Countability is needed only for the space of public count
histories. -/
theorem markedSpatialNullCuts_poisson_ae (μ : Measure (τ × β)) {C : Set (τ × β)}
    (hC : MeasurableSet C) (hfin : μ C ≠ ∞) (available : ℕ → Set τ)
    (decision : ℕ → List ℕ → τ × β → Bool) (ha : ∀ t, MeasurableSet (available t))
    (hd : ∀ t h, Measurable (decision t h)) :
    ∀ᵐ z ∂spatialPoissonCellLaw μ C, ∀ t, markedSpatialNullCuts μ available decision t z := by
  let policy := markedSpatialPolicy available decision
  let M := spatialPoissonCellLaw μ C
  have hpolicy (h : List (List GenieReveal)) : MeasurableSet (policy h) :=
    ((ha h.length).prod MeasurableSet.univ).inter
      ((hd h.length (h.map genieReportFeedback)) (measurableSet_singleton true))
  have hall : ∀ᵐ z ∂M, ∀ h : List (List GenieReveal), ∀ c ∈ spatialAdaptiveState μ policy h,
      μ (c.region ∩ policy h) = 0 → spatialPacketCount (c.region ∩ policy h) z = 0 := by
    rw [ae_all_iff]
    intro h
    let I := {c : SpatialGenieCell (τ × β) // c ∈ spatialAdaptiveState μ policy h}
    letI : Countable I := (spatialAdaptiveState μ policy h).finite_toSet.countable
    have hI : ∀ᵐ z ∂M, ∀ c : I,
        μ (c.1.region ∩ policy h) = 0 → spatialPacketCount (c.1.region ∩ policy h) z = 0 := by
      rw [ae_all_iff]
      intro c
      by_cases hz : μ (c.1.region ∩ policy h) = 0
      · have hcut : MeasurableSet (c.1.region ∩ policy h) :=
          (spatialAdaptiveState_measurable μ policy hpolicy h c.1 c.2).inter (hpolicy h)
        exact (spatialPoissonCell_null_region_count_ae μ hC hfin hcut hz).mono fun _ hzero _ => hzero
      · exact Filter.Eventually.of_forall fun _ hbad => (hz hbad).elim
    filter_upwards [hI] with z hz c hc
    exact hz ⟨c, hc⟩
  filter_upwards [hall] with z hz t
  exact hz (adaptiveCountScanHistory (markedSpatialPlan μ available decision) t z)

open Lean Elab Command in
run_cmd do
  for n in [``spatialPoissonCell_positions_mem_ae, ``spatialPoissonCell_null_region_count_ae,
      ``markedSpatialNullCuts_poisson_ae] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
