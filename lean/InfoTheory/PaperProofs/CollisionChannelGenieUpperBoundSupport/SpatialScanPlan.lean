import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialScanState

/-! The spatial scan plan selected by the current cells and transmission region. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α Ω : Type*} [MeasurableSpace α]

def SpatialCellStatus.scanKind : SpatialCellStatus → Option GenieCellKind
  | .empty | .delivered => none
  | .held => some .knownSingle
  | .nonempty => some .atLeastOne
  | .multiple => some .atLeastTwo

/-- Already delivered cells and cells with null intersections are never
inspected. A live positive-mass piece carries the old cell's status. -/
def SpatialGenieCell.planPiece (μ : Measure α) (A : Set α) (c : SpatialGenieCell α) :
    Option (SpatialGeniePiece α) := by
  classical
  exact c.status.scanKind.bind fun kind =>
    if μ (c.region ∩ A) = 0 then none
    else some ⟨c.region ∩ A, c.region \ A, kind⟩

def spatialOldPieces (μ : Measure α) (A : Set α) (cells : List (SpatialGenieCell α)) :
    List (SpatialGeniePiece α) :=
  cells.filterMap (SpatialGenieCell.planPiece μ A)

def spatialUntouchedCells (μ : Measure α) (A : Set α) (cells : List (SpatialGenieCell α)) :
    List (SpatialGenieCell α) :=
  cells.filter (fun c => (c.planPiece μ A).isNone)

def spatialFreshRegion (A : Set α) (cells : List (SpatialGenieCell α)) : Set α :=
  A \ ⋃ c ∈ cells, c.region

def spatialSlotPieces (μ : Measure α) (A : Set α) (cells : List (SpatialGenieCell α)) :
    List (SpatialGeniePiece α) :=
  spatialOldPieces μ A cells ++ [⟨spatialFreshRegion A cells, ∅, .fresh⟩]

theorem SpatialGenieCell.planPiece_before {μ : Measure α} {A : Set α}
    {c : SpatialGenieCell α} {p : SpatialGeniePiece α}
    (h : c.planPiece μ A = some p) : p.before = [c] := by
  classical
  obtain ⟨C, k⟩ := c
  by_cases hz : μ (C ∩ A) = 0 <;>
    cases k <;> simp [planPiece, SpatialCellStatus.scanKind, hz] at h
  all_goals
    subst p
    simp [SpatialGeniePiece.before]

omit [MeasurableSpace α] in
private theorem spatialGenieStateEvent_reorder (count : Set α → Ω → ℕ) (ω : Ω)
    (xs ys : List (SpatialGenieCell α)) (hm : ∀ c, c ∈ xs ↔ c ∈ ys) :
    ω ∈ spatialGenieStateEvent count xs ↔ ω ∈ spatialGenieStateEvent count ys := by
  change (∀ c ∈ xs, c.status.allowed (count c.region ω)) ↔
    (∀ c ∈ ys, c.status.allowed (count c.region ω))
  simp only [hm]

private theorem spatialSlotPieces_flatMap (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α)) :
    (spatialSlotPieces μ A cells).flatMap SpatialGeniePiece.before =
      (spatialOldPieces μ A cells).flatMap SpatialGeniePiece.before := by
  simp [spatialSlotPieces, SpatialGeniePiece.before]

private theorem spatialSlot_reordered_mem (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α)) (c : SpatialGenieCell α) :
    c ∈ spatialUntouchedCells μ A cells ++
        (spatialSlotPieces μ A cells).flatMap SpatialGeniePiece.before ↔ c ∈ cells := by
  rw [spatialSlotPieces_flatMap]
  induction cells with
  | nil => simp [spatialUntouchedCells, spatialOldPieces]
  | cons a cells ih =>
    cases h : a.planPiece μ A with
    | none =>
      simp [spatialUntouchedCells, spatialOldPieces, h, List.mem_append] at ih ⊢
      exact or_congr Iff.rfl ih
    | some p =>
      have hp := SpatialGenieCell.planPiece_before h
      simp [spatialUntouchedCells, spatialOldPieces, h, hp, List.mem_append] at ih ⊢
      rw [or_left_comm]
      exact or_congr Iff.rfl ih

/-- Count plan corresponding to the current spatial state and the actual
transmission region. The freshness test is the last piece. -/
def spatialSlotCountPlan (μ : Measure α) (count : Set α → Ω → ℕ) (A : Set α)
    (cells : List (SpatialGenieCell α)) : CountScanPlan Ω (Set α) :=
  ⟨(spatialSlotPieces μ A cells).map (fun p => p.toCount count),
    spatialGenieStateEvent count (spatialUntouchedCells μ A cells)⟩

/-- The next spatial state of a reachable slot is computed solely from the
report, with the successful cell marked delivered. -/
def spatialSlotNext (μ : Measure α) (A : Set α) (cells : List (SpatialGenieCell α))
    (rs : List GenieReveal) : Option (List (SpatialGenieCell α)) := by
  classical
  let ps := spatialSlotPieces μ A cells
  let winner := (genieDecode ⟨0, none⟩ (ps.map SpatialGeniePiece.hit) rs).winner
  exact (spatialGenieScanAfter ⟨0, none⟩ ps rs).map (fun selected =>
    spatialUntouchedCells μ A cells ++
      match winner with
      | none => selected
      | some Q => selected.map (fun c =>
          if c.region = Q ∧ c.status = .held then ⟨c.region, .delivered⟩ else c))

/-- The finite list representing a plan before a slot imposes the same event
as the original spatial cells. -/
theorem spatialSlotStateEvent_before (μ : Measure α) (count : Set α → Ω → ℕ)
    (A : Set α) (cells : List (SpatialGenieCell α)) :
    spatialGenieStateEvent count (spatialUntouchedCells μ A cells ++
        (spatialSlotPieces μ A cells).flatMap SpatialGeniePiece.before) =
      spatialGenieStateEvent count cells := by
  ext ω
  exact spatialGenieStateEvent_reorder count ω _ _ (spatialSlot_reordered_mem μ A cells)

omit [MeasurableSpace α] in
private theorem spatialGenieStateEvent_append (count : Set α → Ω → ℕ)
    (xs ys : List (SpatialGenieCell α)) :
    spatialGenieStateEvent count (xs ++ ys) =
      spatialGenieStateEvent count xs ∩ spatialGenieStateEvent count ys := by
  ext ω
  simp only [spatialGenieStateEvent, mem_ofPred_eq, List.mem_append, or_imp, forall_and,
    mem_inter_iff]

/-- On an observed report, the actual geometric successor carries the exact
posterior event. Impossible reports have an empty event. -/
theorem spatialSlotCountPlan_after (μ : Measure α) (count : Set α → Ω → ℕ)
    (A : Set α) (cells : List (SpatialGenieCell α)) (rs : List GenieReveal)
    (hadd : ∀ ω p, p ∈ spatialSlotPieces μ A cells →
      count (p.hit ∪ p.rest) ω = count p.hit ω + count p.rest ω) :
    (spatialSlotCountPlan μ count A cells).after rs =
      {ω | ∃ next, spatialSlotNext μ A cells rs = some next ∧
        ω ∈ spatialGenieStateEvent count next} := by
  classical
  let ps := spatialSlotPieces μ A cells
  let old := spatialUntouchedCells μ A cells
  have hb : (spatialSlotCountPlan μ count A cells).before =
      spatialGenieStateEvent count (old ++ ps.flatMap SpatialGeniePiece.before) := by
    ext ω
    change (ω ∈ spatialGenieStateEvent count old ∧
      genieScanStateBefore ω (ps.map (fun p => p.toCount count))) ↔ _
    rw [spatialGenieStateEvent_append, mem_inter_iff, and_congr_right]
    intro _
    exact (spatialGenieScan_before count ω ps (hadd ω)).symm
  rw [← CountScanPlan.before_inter_report, hb]
  change spatialGenieStateEvent count (old ++ ps.flatMap SpatialGeniePiece.before) ∩
    (fun ω => genieCountTrace ω ⟨0, none⟩ (ps.map (fun p => p.toCount count))) ⁻¹' {rs} = _
  rw [spatialGenieScan_state_update count ps old rs hadd]
  unfold spatialSlotNext
  change _ = {ω | ∃ next, (spatialGenieScanAfter ⟨0, none⟩ ps rs).map _ = some next ∧ _}
  cases he : spatialGenieScanAfter ⟨0, none⟩ ps rs with
  | none => simp
  | some selected =>
    cases hw : (genieDecode ⟨0, none⟩ (ps.map SpatialGeniePiece.hit) rs).winner with
    | none => simp [old]
    | some Q =>
      simp only [Option.map_some, Option.some.injEq, exists_eq_left']
      change spatialGenieStateEvent count (old ++ selected) = spatialGenieStateEvent count (old ++ _)
      rw [spatialGenieStateEvent_append, spatialGenieStateEvent_append,
        spatialGenieStateEvent_markDelivered]

open Lean Elab Command in
run_cmd do
  for n in [``SpatialGenieCell.planPiece_before, ``spatialSlotStateEvent_before,
      ``spatialSlotCountPlan_after] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
