import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAdaptivePosterior

/-! The measurable closure of the adaptive spatial transcript, modulo null sets. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- The state event used for the positive transcript partition discards
the intensity-null old cells. -/
def spatialAdaptivePositiveHistoryEvent (μ : Measure α)
    (policy : List (List GenieReveal) → Set α) (h : List (List GenieReveal)) :
    Set (PoissonCellConfiguration α) :=
  spatialGenieStateEvent spatialSlotCount (spatialPositiveOldCells μ (spatialAdaptiveState μ policy h))

/-- A report with positive probability conditional on the current state
yields exactly the next reconstructed state event, up to ambient null
sets. -/
theorem spatialAdaptiveReport_positive_state_update (μ : Measure α) {C : Set α}
    (hmC : MeasurableSet C) (hfC : μ C ≠ ∞)
    (policy : List (List GenieReveal) → Set α)
    (hmPolicy : ∀ h, MeasurableSet (policy h)) (hPolicy : ∀ h, policy h ⊆ C)
    (t : ℕ) (h : List (List GenieReveal)) (r : List GenieReveal)
    (hreachable : (spatialPoissonCellLaw μ C)
      (adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t ⁻¹' {h}) ≠ 0)
    (hreport : let plan := spatialAdaptivePlan μ spatialSlotCount policy
      ProbabilityTheory.cond (spatialPoissonCellLaw μ C) (spatialAdaptivePositiveHistoryEvent μ policy h)
        ((plan t h).report ⁻¹' {r}) ≠ 0) :
    let prior := spatialPoissonCellLaw μ C
    let plan := spatialAdaptivePlan μ spatialSlotCount policy
    spatialAdaptivePositiveHistoryEvent μ policy h ∩ ((plan t h).report ⁻¹' {r}) =ᵐ[prior]
      spatialAdaptivePositiveHistoryEvent μ policy (r :: h) := by
  let prior := spatialPoissonCellLaw μ C
  let plan := spatialAdaptivePlan μ spatialSlotCount policy
  let current := spatialAdaptivePositiveHistoryEvent μ policy h
  let report := (plan t h).report ⁻¹' {r}
  let child := adaptiveCountScanHistory plan (t + 1) ⁻¹' {r :: h}
  have hmReport : MeasurableSet report :=
    genieCountTrace_measurable_fiber ⟨0, none⟩ (plan t h).pieces
      (spatialAdaptivePlan_count_measurable μ policy hmPolicy t h) r
  have hpositive : prior (current ∩ report) ≠ 0 := by
    intro hz
    apply hreport
    change ProbabilityTheory.cond prior current report = 0
    rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply hmReport,
      inter_comm report current, hz, smul_zero]
  have hCurrent : adaptiveCountScanHistory plan t ⁻¹' {h} =ᵐ[prior] current :=
    (spatialAdaptiveHistory_positive_state μ hmC hfC policy hmPolicy hPolicy t h hreachable).1
  have hchild : child =ᵐ[prior] current ∩ report := by
    change adaptiveHistory (fun u past => (plan u past).report) (t + 1) ⁻¹' {r :: h} =ᵐ[prior] current ∩ report
    rw [adaptiveHistory_fiber_succ]
    exact ae_eq_set_inter hCurrent .rfl
  have hreachableChild : prior child ≠ 0 := by
    rw [measure_congr hchild]
    exact hpositive
  exact hchild.symm.trans
    (spatialAdaptiveHistory_positive_state μ hmC hfC policy hmPolicy hPolicy (t + 1) (r :: h) hreachableChild).1

/-- The positive transcript atoms form a finite family. Almost every
configuration belongs to the state event of its own history and to no
state event of another positive history. -/
theorem spatialAdaptiveHistory_positive_partition (μ : Measure α) {C : Set α}
    (hmC : MeasurableSet C) (hfC : μ C ≠ ∞)
    (policy : List (List GenieReveal) → Set α)
    (hmPolicy : ∀ h, MeasurableSet (policy h)) (hPolicy : ∀ h, policy h ⊆ C) (t : ℕ) :
    let prior := spatialPoissonCellLaw μ C
    let f := adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t
    let positive := {h | prior (f ⁻¹' {h}) ≠ 0}
    positive.Finite ∧
      ∀ᵐ z ∂prior, f z ∈ positive ∧ ∀ h ∈ positive,
        (z ∈ spatialAdaptivePositiveHistoryEvent μ policy h ↔ f z = h) := by
  let prior := spatialPoissonCellLaw μ C
  let plan := spatialAdaptivePlan μ spatialSlotCount policy
  let f := adaptiveCountScanHistory plan t
  let positive := {h | prior (f ⁻¹' {h}) ≠ 0}
  have hRange : (range f).Finite :=
    adaptiveHistory_finite_range (fun u h => (plan u h).report)
      (fun u h => genieCountTrace_finite_range ⟨0, none⟩ (plan u h).pieces) t
  refine ⟨hRange.subset ?_, ?_⟩
  · intro h hpos
    by_contra hn
    have hempty : f ⁻¹' {h} = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => hn ⟨z, hz⟩
    exact hpos ((congrArg prior hempty).trans measure_empty)
  · have hreach (h : List (List GenieReveal)) :
        ∀ᵐ z ∂prior, f z = h → h ∈ positive := by
      by_cases hp : h ∈ positive
      · exact Filter.Eventually.of_forall fun _ _ => hp
      · have hz : prior (f ⁻¹' {h}) = 0 := by
          change ¬ prior (f ⁻¹' {h}) ≠ 0 at hp
          exact not_ne_iff.mp hp
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with z hz'
        exact fun h => (hz' h).elim
    have hstates (h : List (List GenieReveal)) : ∀ᵐ z ∂prior, h ∈ positive →
        (z ∈ spatialAdaptivePositiveHistoryEvent μ policy h ↔ f z = h) := by
      by_cases hp : h ∈ positive
      · have he : f ⁻¹' {h} =ᵐ[prior] spatialAdaptivePositiveHistoryEvent μ policy h :=
          (spatialAdaptiveHistory_positive_state μ hmC hfC policy hmPolicy hPolicy t h hp).1
        exact he.mono fun _ hx _ => hx.symm
      · exact Filter.Eventually.of_forall fun _ h => (hp h).elim
    filter_upwards [ae_all_iff.mpr hreach, ae_all_iff.mpr hstates] with z hz he
    exact ⟨hz (f z) rfl, he⟩

/-- Up to ambient null sets, membership in the transcript sigma algebra
is exactly membership in the finite-union algebra of positive state
events. This includes the converse and allows the original fibers to have
probability zero. -/
theorem spatialAdaptiveHistory_measurableSet_iff_positive_state_union_ae
    (μ : Measure α) {C : Set α} (hmC : MeasurableSet C) (hfC : μ C ≠ ∞)
    (policy : List (List GenieReveal) → Set α)
    (hmPolicy : ∀ h, MeasurableSet (policy h)) (hPolicy : ∀ h, policy h ⊆ C)
    (t : ℕ) (A : Set (PoissonCellConfiguration α)) :
    let prior := spatialPoissonCellLaw μ C
    let f := adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t
    let positive := {h | prior (f ⁻¹' {h}) ≠ 0}
    (∃ B, MeasurableSet[MeasurableSpace.comap f ⊤] B ∧ A =ᵐ[prior] B) ↔
      ∃ K : Set (List (List GenieReveal)), K.Finite ∧ K ⊆ positive ∧
        A =ᵐ[prior] ⋃ h ∈ K, spatialAdaptivePositiveHistoryEvent μ policy h := by
  let prior := spatialPoissonCellLaw μ C
  let f := adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t
  let positive := {h | prior (f ⁻¹' {h}) ≠ 0}
  obtain ⟨hfinite, hpartition⟩ := spatialAdaptiveHistory_positive_partition μ hmC hfC policy hmPolicy hPolicy t
  have hUnion (K : Set (List (List GenieReveal))) (hK : K ⊆ positive) :
      f ⁻¹' K =ᵐ[prior] ⋃ h ∈ K, spatialAdaptivePositiveHistoryEvent μ policy h := by
    filter_upwards [hpartition] with z hz
    change f z ∈ K ↔ z ∈ ⋃ h ∈ K, spatialAdaptivePositiveHistoryEvent μ policy h
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨f z, mem_iUnion.mpr ⟨h, (hz.2 _ (hK h)).mpr rfl⟩⟩
    · intro h
      obtain ⟨g, hg⟩ := mem_iUnion.mp h
      obtain ⟨hgK, hzg⟩ := mem_iUnion.mp hg
      have he : f z = g := (hz.2 g (hK hgK)).mp hzg
      rw [he]
      exact hgK
  constructor
  · rintro ⟨B, hB, hAB⟩
    obtain ⟨S, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    let K := S ∩ positive
    have hK : K ⊆ positive := inter_subset_right
    have hrestrict : f ⁻¹' S =ᵐ[prior] f ⁻¹' K := by
      filter_upwards [hpartition] with z hz
      exact ⟨fun h => ⟨h, hz.1⟩, fun h => h.1⟩
    exact ⟨K, hfinite.subset hK, hK, hAB.trans (hrestrict.trans (hUnion K hK))⟩
  · rintro ⟨K, _, hK, hA⟩
    refine ⟨f ⁻¹' K, MeasurableSpace.measurableSet_comap.mpr ⟨K, ?_, rfl⟩,
      hA.trans (hUnion K hK).symm⟩
    exact MeasurableSpace.measurableSet_top

open Lean Elab Command in
run_cmd do
  for n in [``spatialAdaptiveReport_positive_state_update, ``spatialAdaptiveHistory_positive_partition,
      ``spatialAdaptiveHistory_measurableSet_iff_positive_state_union_ae] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
