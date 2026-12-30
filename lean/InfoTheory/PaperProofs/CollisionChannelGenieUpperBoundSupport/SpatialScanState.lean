import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.AdaptiveCountScan
import Lean.Util.CollectAxioms

/-! Spatial cell lists for the stopped count-two genie scan. -/

open Set

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

inductive SpatialCellStatus where
  | empty | held | delivered | nonempty | multiple
  deriving DecidableEq

def SpatialCellStatus.allowed : SpatialCellStatus → ℕ → Prop
  | .empty => fun n => n = 0
  | .held | .delivered => fun n => n = 1
  | .nonempty => fun n => 1 ≤ n
  | .multiple => fun n => 2 ≤ n

structure SpatialGenieCell (α : Type*) where
  region : Set α
  status : SpatialCellStatus

variable {α Ω : Type*}

/-- A state is a conjunction of the restrictions on its cells. -/
def spatialGenieStateEvent (count : Set α → Ω → ℕ) (cells : List (SpatialGenieCell α)) :
    Set Ω :=
  {ω | ∀ c ∈ cells, c.status.allowed (count c.region ω)}

/-- Spatial data for a planned split. The fresh piece is represented by a
fresh kind, whose old count is unrestricted. -/
structure SpatialGeniePiece (α : Type*) where
  hit : Set α
  rest : Set α
  kind : GenieCellKind

def SpatialGeniePiece.toCount (p : SpatialGeniePiece α) (count : Set α → Ω → ℕ) :
    GenieCountPiece Ω (Set α) :=
  ⟨p.hit, p.kind, count p.hit, count p.rest⟩

def SpatialGeniePiece.before (p : SpatialGeniePiece α) : List (SpatialGenieCell α) :=
  match p.kind with
  | .knownSingle => [⟨p.hit ∪ p.rest, .held⟩]
  | .atLeastOne => [⟨p.hit ∪ p.rest, .nonempty⟩]
  | .atLeastTwo => [⟨p.hit ∪ p.rest, .multiple⟩]
  | .fresh => []

def SpatialGeniePiece.restCells (p : SpatialGeniePiece α) (r : GenieReveal) :
    List (SpatialGenieCell α) :=
  match p.kind, r with
  | .knownSingle, .zero => [⟨p.rest, .held⟩]
  | .knownSingle, .one => [⟨p.rest, .empty⟩]
  | .atLeastOne, .zero | .atLeastTwo, .one => [⟨p.rest, .nonempty⟩]
  | .atLeastTwo, .zero => [⟨p.rest, .multiple⟩]
  | _, _ => []

def SpatialGeniePiece.hitStatus (r : GenieReveal) : SpatialCellStatus :=
  match r with
  | .zero => .empty
  | .one => .held
  | .nonempty => .nonempty
  | .two => .multiple

def SpatialGeniePiece.reportValid (p : SpatialGeniePiece α) (k : ℕ)
    (r : GenieReveal) : Prop :=
  match r with
  | .zero => True
  | .one => ¬ (k = 1 ∧ (p.kind = .atLeastOne ∨ p.kind = .fresh))
  | .nonempty => k = 1 ∧ (p.kind = .atLeastOne ∨ p.kind = .fresh)
  | .two => p.kind ≠ .knownSingle ∧ ¬ (k = 1 ∧ (p.kind = .atLeastOne ∨ p.kind = .fresh))

/-- The event on the two geometric subregions after an inspected report.
A remainder returning to fresh space contributes no condition. -/
def SpatialGeniePiece.after (p : SpatialGeniePiece α) (k : ℕ) (r : GenieReveal) :
    Option (List (SpatialGenieCell α)) := by
  classical
  exact if p.reportValid k r then some (⟨p.hit, SpatialGeniePiece.hitStatus r⟩ :: p.restCells r) else none

private theorem spatialGenieStateEvent_append (count : Set α → Ω → ℕ) (ω : Ω)
    (xs ys : List (SpatialGenieCell α)) :
    ω ∈ spatialGenieStateEvent count (xs ++ ys) ↔
      ω ∈ spatialGenieStateEvent count xs ∧ ω ∈ spatialGenieStateEvent count ys := by
  simp only [spatialGenieStateEvent, mem_ofPred_eq, List.mem_append, or_imp, forall_and]

private theorem SpatialGeniePiece.mem_before (p : SpatialGeniePiece α)
    (count : Set α → Ω → ℕ) (ω : Ω)
    (hadd : count (p.hit ∪ p.rest) ω = count p.hit ω + count p.rest ω) :
    ω ∈ spatialGenieStateEvent count p.before ↔
      p.kind.totalAllowed (count p.hit ω + count p.rest ω) := by
  cases p with
  | mk hit rest kind =>
    cases kind <;>
      simp [before, spatialGenieStateEvent, SpatialCellStatus.allowed,
        GenieCellKind.totalAllowed, hadd]

private theorem SpatialGeniePiece.mem_after (p : SpatialGeniePiece α)
    (count : Set α → Ω → ℕ) (ω : Ω) (k : ℕ) (r : GenieReveal) :
    (∃ cells, p.after k r = some cells ∧ ω ∈ spatialGenieStateEvent count cells) ↔
      (genieReveal p.kind k (count p.hit ω) = r ∧
        p.kind.remainderAllowed r (count p.rest ω)) := by
  classical
  cases p with
  | mk hit rest kind =>
    cases kind <;> cases r <;> by_cases hk : k = 1 <;>
      simp [after, reportValid, hitStatus, restCells, spatialGenieStateEvent,
        SpatialCellStatus.allowed, genieReveal, GenieCellKind.remainderAllowed, hk] <;>
      (try split_ifs) <;> (try simp_all) <;> omega

/-- Replay a report against the planned geometric splits, keeping the
uninspected suffix intact. Unreachable reports have no compatible state. -/
def spatialGenieScanAfter (s : GenieScanOutcome (Set α)) :
    List (SpatialGeniePiece α) → List GenieReveal → Option (List (SpatialGenieCell α))
  | [], [] => some []
  | [], _ :: _ => none
  | p :: ps, rs =>
    if 2 ≤ s.counter then
      if rs.isEmpty then some ((p :: ps).flatMap SpatialGeniePiece.before) else none
    else match rs with
      | [] => none
      | r :: tail => do
        let current ← p.after s.counter r
        let remaining ← spatialGenieScanAfter (s.addCount p.hit r.lowerBound) ps tail
        pure (current ++ remaining)

theorem spatialGenieScan_before (count : Set α → Ω → ℕ) (ω : Ω)
    (ps : List (SpatialGeniePiece α))
    (hadd : ∀ p ∈ ps, count (p.hit ∪ p.rest) ω = count p.hit ω + count p.rest ω) :
    ω ∈ spatialGenieStateEvent count (ps.flatMap SpatialGeniePiece.before) ↔
      genieScanStateBefore ω (ps.map (fun p => p.toCount count)) := by
  induction ps with
  | nil => simp [spatialGenieStateEvent, genieScanStateBefore]
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.map_cons, genieScanStateBefore,
      spatialGenieStateEvent_append]
    change _ ↔ p.kind.totalAllowed (count p.hit ω + count p.rest ω) ∧ _
    rw [p.mem_before count ω (hadd p List.mem_cons_self),
      ih (fun q hq => hadd q (List.mem_cons_of_mem _ hq))]

/-- The spatial cells reconstructed from a stopped transcript have precisely
the count-state event given by the count scan. -/
theorem spatialGenieScan_after (count : Set α → Ω → ℕ) (ω : Ω)
    (ps : List (SpatialGeniePiece α)) (s : GenieScanOutcome (Set α)) (rs : List GenieReveal)
    (hadd : ∀ p ∈ ps, count (p.hit ∪ p.rest) ω = count p.hit ω + count p.rest ω) :
    (∃ cells, spatialGenieScanAfter s ps rs = some cells ∧
      ω ∈ spatialGenieStateEvent count cells) ↔
      genieScanStateAfter ω s (ps.map (fun p => p.toCount count)) rs := by
  induction ps generalizing s rs with
  | nil => cases rs <;> simp [spatialGenieScanAfter, genieScanStateAfter, spatialGenieStateEvent]
  | cons p ps ih =>
    by_cases hstop : 2 ≤ s.counter
    · cases rs with
      | nil =>
        simpa [spatialGenieScanAfter, genieScanStateAfter, hstop] using
          spatialGenieScan_before count ω (p :: ps) hadd
      | cons r rs => simp [spatialGenieScanAfter, genieScanStateAfter, hstop]
    · cases rs with
      | nil => simp [spatialGenieScanAfter, genieScanStateAfter, hstop]
      | cons r rs =>
        have htail := ih (s.addCount p.hit r.lowerBound) rs
          (fun q hq => hadd q (List.mem_cons_of_mem _ hq))
        have hhead := p.mem_after count ω s.counter r
        simp only [List.map_cons, spatialGenieScanAfter, genieScanStateAfter, hstop, ite_false,
          SpatialGeniePiece.toCount]
        cases h₁ : p.after s.counter r <;>
          cases h₂ : spatialGenieScanAfter (s.addCount p.hit r.lowerBound) ps rs <;>
          simp [h₁, h₂, spatialGenieStateEvent_append] at hhead htail ⊢ <;>
          tauto

/-- Marking the winning single-packet cell delivered preserves its count
constraint. -/
theorem spatialGenieStateEvent_markDelivered (count : Set α → Ω → ℕ)
    (cells : List (SpatialGenieCell α)) (winner : Set α) :
    spatialGenieStateEvent count (cells.map (fun c => by
      classical
      exact if c.region = winner ∧ c.status = .held then ⟨c.region, .delivered⟩ else c)) =
      spatialGenieStateEvent count cells := by
  classical
  ext ω
  simp only [spatialGenieStateEvent, mem_ofPred_eq, List.forall_mem_map]
  refine forall₂_congr fun c _ => ?_
  split_ifs with h
  · simp [h.2, SpatialCellStatus.allowed]
  · rfl

/-- A concrete spatial slot's old state intersected with the observed
transcript equals the event of its reconstructed spatial state. -/
theorem spatialGenieScan_state_update (count : Set α → Ω → ℕ)
    (ps : List (SpatialGeniePiece α)) (untouched : List (SpatialGenieCell α))
    (rs : List GenieReveal)
    (hadd : ∀ ω p, p ∈ ps → count (p.hit ∪ p.rest) ω = count p.hit ω + count p.rest ω) :
    spatialGenieStateEvent count (untouched ++ ps.flatMap SpatialGeniePiece.before) ∩
      (fun ω => genieCountTrace ω ⟨0, none⟩ (ps.map (fun p => p.toCount count))) ⁻¹' {rs} =
      {ω | ∃ cells, spatialGenieScanAfter ⟨0, none⟩ ps rs = some cells ∧
        ω ∈ spatialGenieStateEvent count (untouched ++ cells)} := by
  ext ω
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
    spatialGenieStateEvent_append, spatialGenieScan_before count ω ps (hadd ω), and_assoc,
    genieCountTrace_state_update]
  rw [← spatialGenieScan_after count ω ps ⟨0, none⟩ rs (hadd ω)]
  tauto

open Lean Elab Command in
run_cmd do
  for n in [``spatialGenieScan_before, ``spatialGenieScan_after, ``spatialGenieStateEvent_markDelivered,
      ``spatialGenieScan_state_update] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
