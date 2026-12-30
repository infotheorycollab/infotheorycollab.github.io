import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialOldObservation
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAdaptiveGeometry
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAdaptiveMeasurability
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialSlotLawSubregion

/-! Select the distinct old observations used by the concrete stopped scan. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

private theorem SpatialGenieCell.planPiece_data {μ : Measure α} {A : Set α}
    {c : SpatialGenieCell α} {p : SpatialGeniePiece α} (hp : c.planPiece μ A = some p) :
    p.kind ≠ .fresh ∧ p.hit = c.region ∩ A ∧ p.rest = c.region \ A ∧
    μ p.hit ≠ 0 ∧ p.hit ∪ p.rest = c.region ∧ p.kind.totalAllowed = c.status.allowed := by
  classical
  obtain ⟨C, k⟩ := c
  by_cases hz : μ (C ∩ A) = 0 <;>
    cases k <;> simp [SpatialGenieCell.planPiece, SpatialCellStatus.scanKind, hz] at hp
  all_goals
    subst p
    simp [hz, GenieCellKind.totalAllowed, SpatialCellStatus.allowed]

private theorem spatialOldPieces_parent (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α)) {p : SpatialGeniePiece α}
    (hp : p ∈ spatialOldPieces μ A cells) :
    ∃ i : Fin (spatialPositiveOldCells μ cells).length,
      ((spatialPositiveOldCells μ cells).get i).planPiece μ A = some p := by
  obtain ⟨c, hc, hplan⟩ := List.mem_filterMap.mp hp
  obtain ⟨_, hhit, _, hpos, _, _⟩ := SpatialGenieCell.planPiece_data hplan
  have hmass : μ c.region ≠ 0 := fun hz => hpos
    (measure_mono_null (hhit ▸ inter_subset_left) hz)
  have hcpos : c ∈ spatialPositiveOldCells μ cells := by
    exact List.mem_filter.mpr ⟨hc, by simp [hmass]⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hcpos
  exact ⟨i, hi ▸ hplan⟩

private theorem spatialOldPieces_nodup (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α))
    (hd : cells.Pairwise (fun c d => Disjoint c.region d.region)) :
    (spatialOldPieces μ A cells).Nodup := by
  have hpair := (List.pairwise_append.mp
    (spatialSlotPieces_footprints_pairwise μ A cells hd)).1
  refine hpair.imp_of_mem (fun {p q} hp _ hdj he => ?_)
  subst q
  obtain ⟨c, _, hplan⟩ := List.mem_filterMap.mp hp
  obtain ⟨_, _, _, hpos, _, _⟩ := SpatialGenieCell.planPiece_data hplan
  apply hpos
  have he : p.hit ∪ p.rest = ∅ := disjoint_self.mp hdj
  exact measure_mono_null subset_union_left (by rw [he, measure_empty])

set_option maxHeartbeats 1000000 in
/-- Select the planned old cells in scan order from the original independent
family. The appended fresh observation is independent of all retained cells. -/
theorem spatialPlannedObservations_exists (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α)) (ν : Measure (PoissonCellConfiguration α))
    [IsProbabilityMeasure ν] (hA : MeasurableSet A)
    (hm : ∀ c ∈ cells, MeasurableSet c.region) (hfin : ∀ c ∈ cells, μ c.region ≠ ∞)
    (hd : cells.Pairwise (fun c d => Disjoint c.region d.region))
    (c β : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (hβ : 0 < β)
    (hG₁ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gOneCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0)
    (hG₂ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gTwoCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0)
    (hindep :
      let positive := spatialPositiveOldCells μ cells
      iIndepFun (Fin.cons (spatialSlotCount (spatialFreshRegion A cells))
        (fun i : Fin positive.length => spatialSlotCount ((positive.get i).region ∩ A)) :
          Fin (positive.length + 1) → PoissonCellConfiguration α → ℕ) ν)
    (hlaw :
      let positive := spatialPositiveOldCells μ cells
      ∀ i : Fin positive.length,
        HasLaw (spatialSlotCount ((positive.get i).region ∩ A))
          (spatialInspectedCountLaw μ (positive.get i).region ((positive.get i).region ∩ A)
            {n | (positive.get i).status.allowed n}) ν) :
    let old := spatialOldPieces μ A cells
    ∃ q : Fin old.length → SpatialAccountingPiece (fun S => (μ S).toNNReal) spatialSlotCount ν,
      (∀ i, (q i).geometry = old.get i ∧ (q i).observation.step.summary.Admissible c β ∧
        ((q i).observation.step.atZero, (q i).observation.step.atOne) =
          (q i).accounting.cell.countGains c ψ₁ ψ₂) ∧
      iIndepFun (Fin.cons (spatialSlotCount (spatialFreshRegion A cells))
        (fun i => (q i).observation.count) :
          Fin (old.length + 1) → PoissonCellConfiguration α → ℕ) ν := by
  classical
  let old := spatialOldPieces μ A cells
  let positive := spatialPositiveOldCells μ cells
  have hparent (i : Fin old.length) : ∃ j : Fin positive.length,
      (positive.get j).planPiece μ A = some (old.get i) :=
    spatialOldPieces_parent μ A cells (List.get_mem old i)
  let parent (i : Fin old.length) := Classical.choose (hparent i)
  have hparent_eq (i : Fin old.length) :
      (positive.get (parent i)).planPiece μ A = some (old.get i) :=
    Classical.choose_spec (hparent i)
  have hinj : Function.Injective parent := by
    intro i j he
    apply (spatialOldPieces_nodup μ A cells hd).get_inj_iff.mp
    have hp := hparent_eq i
    rw [he, hparent_eq j] at hp
    exact (Option.some.inj hp).symm
  have hgeo (i : Fin old.length) := SpatialGenieCell.planPiece_data (hparent_eq i)
  have hmake (i : Fin old.length) :
      ∃ q : SpatialAccountingPiece (fun S => (μ S).toNNReal) spatialSlotCount ν,
        q.geometry = old.get i ∧ q.observation.step.summary.Admissible c β ∧
        (q.observation.step.atZero, q.observation.step.atOne) = q.accounting.cell.countGains c ψ₁ ψ₂ := by
    let p := old.get i
    let cell := positive.get (parent i)
    obtain ⟨hold, hhit, hrest, hpos, hregion, hkind⟩ := hgeo i
    have hcm : cell ∈ cells := (List.mem_filter.mp (List.get_mem positive (parent i))).1
    have hsplit : Disjoint p.hit p.rest :=
      spatialSlotPieces_split_disjoint μ A cells p (List.mem_append_left _ (List.get_mem old i))
    have hpLaw : HasLaw (spatialSlotCount p.hit)
        (spatialInspectedCountLaw μ (p.hit ∪ p.rest) p.hit {n | p.kind.totalAllowed n}) ν := by
      dsimp only [p]
      rw [hregion, hhit, hkind]
      exact hlaw (parent i)
    have hmp : MeasurableSet p.hit := by rw [show p.hit = cell.region ∩ A from hhit]; exact (hm cell hcm).inter hA
    have hmr : MeasurableSet p.rest := by rw [show p.rest = cell.region \ A from hrest]; exact (hm cell hcm).diff hA
    have hfp : μ (p.hit ∪ p.rest) ≠ ∞ := by rw [show p.hit ∪ p.rest = cell.region from hregion]; exact hfin cell hcm
    exact spatialOldAccountingPiece_exists μ spatialSlotCount p hold hmp hmr hsplit hpos hfp
      hpLaw c β ψ₁ ψ₂ hβ hG₁ hG₂
  let q (i : Fin old.length) := Classical.choose (hmake i)
  have hq (i : Fin old.length) := Classical.choose_spec (hmake i)
  refine ⟨q, hq, ?_⟩
  let includeIndex : Fin (old.length + 1) → Fin (positive.length + 1) :=
    Fin.cons 0 (fun i => (parent i).succ)
  have hi : Function.Injective includeIndex := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (Fin.succ_ne_zero _ hij.symm).elim
    · exact (Fin.succ_ne_zero _ hij).elim
    · simpa [includeIndex] using congrArg Fin.succ (hinj (by simpa [includeIndex] using hij))
  have hI := iIndepFun.precomp hi hindep
  apply hI.congr
  intro i
  cases i using Fin.cases with
  | zero => exact Filter.EventuallyEq.rfl
  | succ i =>
    have he : (q i).observation.count = spatialSlotCount ((positive.get (parent i)).region ∩ A) := by
      rw [(q i).count_eq, (hq i).1, (hgeo i).2.1]
    exact Filter.Eventually.of_forall fun z => congrFun he.symm z

open Lean Elab Command in
run_cmd do
  let n := ``spatialPlannedObservations_exists
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
