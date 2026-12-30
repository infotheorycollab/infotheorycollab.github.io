import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.Transcript
import Lean.Util.CollectAxioms

/-! The count-two scan, with feedback and successful-cell reconstruction from its reports. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

inductive GenieCellKind where
  | knownSingle | atLeastOne | atLeastTwo | fresh
  deriving DecidableEq

inductive GenieReveal where
  | zero | one | nonempty | two
  deriving DecidableEq

instance : Fintype GenieReveal :=
  ⟨{.zero, .one, .nonempty, .two}, by intro r; cases r <;> simp⟩

/-- The coarsened count transmitted by the genie. The singleton-cell rule
uses only counts zero and one because the total count is one. -/
def genieReveal (kind : GenieCellKind) (k m : ℕ) : GenieReveal :=
  if m = 0 then .zero
  else if k = 1 ∧ (kind = .atLeastOne ∨ kind = .fresh) then .nonempty
  else if m = 1 then .one else .two

def GenieReveal.lowerBound : GenieReveal → ℕ
  | .zero => 0
  | .one | .nonempty => 1
  | .two => 2

def GenieCellKind.totalAllowed : GenieCellKind → ℕ → Prop
  | .knownSingle => fun n => n = 1
  | .atLeastOne => fun n => 1 ≤ n
  | .atLeastTwo => fun n => 2 ≤ n
  | .fresh => fun _ => True

/-- The remainder's new count constraint. True represents return to fresh space.
The impossible singleton or two-or-more reports have empty allowed sets. -/
def GenieCellKind.remainderAllowed : GenieCellKind → GenieReveal → ℕ → Prop
  | .knownSingle, .zero => fun n => n = 1
  | .knownSingle, .one => fun n => n = 0
  | .knownSingle, .nonempty | .knownSingle, .two => fun _ => False
  | .atLeastOne, .zero => fun n => 1 ≤ n
  | .atLeastTwo, .zero => fun n => 2 ≤ n
  | .atLeastTwo, .one => fun n => 1 ≤ n
  | .atLeastTwo, .nonempty => fun _ => False
  | _, _ => fun _ => True

/-- The update of an inspected cell factors into the report event on the
piece and its new count event on the remainder. -/
theorem genie_count_update (kind : GenieCellKind) (k m n : ℕ) (r : GenieReveal) :
    (kind.totalAllowed (m + n) ∧ genieReveal kind k m = r) ↔
      (genieReveal kind k m = r ∧ kind.remainderAllowed r n) := by
  cases kind <;> cases r <;>
    simp [GenieCellKind.totalAllowed, GenieCellKind.remainderAllowed, genieReveal] <;>
    split_ifs <;> simp_all <;> omega

structure GenieCountPiece (Ω ι : Type*) where
  label : ι
  kind : GenieCellKind
  count : Ω → ℕ
  restCount : Ω → ℕ

structure GenieScanOutcome (ι : Type*) where
  counter : ℕ
  winner : Option ι

def GenieScanOutcome.addCount {ι : Type*} (s : GenieScanOutcome ι) (i : ι) (m : ℕ) :
    GenieScanOutcome ι :=
  let k := min (s.counter + m) 2
  ⟨k, if k = 1 then (if s.counter = 0 then some i else s.winner) else none⟩

private theorem genieReveal_counter (kind : GenieCellKind) (k m : ℕ) :
    min (k + (genieReveal kind k m).lowerBound) 2 = min (k + m) 2 := by
  unfold genieReveal
  split_ifs <;> simp_all [GenieReveal.lowerBound] <;> omega

theorem genieReveal_addCount {ι : Type*} (s : GenieScanOutcome ι) (i : ι)
    (kind : GenieCellKind) (m : ℕ) :
    s.addCount i (genieReveal kind s.counter m).lowerBound = s.addCount i m := by
  simp only [GenieScanOutcome.addCount, genieReveal_counter]

variable {Ω ι : Type*}

/-- The stopped scan, with only the revealed counts included in its transcript. -/
def genieCountTrace (ω : Ω) (s : GenieScanOutcome ι) : List (GenieCountPiece Ω ι) → List GenieReveal
  | [] => []
  | p :: ps =>
    if 2 ≤ s.counter then []
    else
      let r := genieReveal p.kind s.counter (p.count ω)
      r :: genieCountTrace ω (s.addCount p.label r.lowerBound) ps

/-- The constraints on the original cells represented by the planned scan. -/
def genieScanStateBefore (ω : Ω) : List (GenieCountPiece Ω ι) → Prop
  | [] => True
  | p :: ps => p.kind.totalAllowed (p.count ω + p.restCount ω) ∧ genieScanStateBefore ω ps

/-- The state event obtained by splitting inspected cells and leaving the
uninspected suffix untouched. Delivery only relabels a singleton event. -/
def genieScanStateAfter (ω : Ω) (s : GenieScanOutcome ι) :
    List (GenieCountPiece Ω ι) → List GenieReveal → Prop
  | [], rs => rs = []
  | p :: ps, rs =>
    if 2 ≤ s.counter then rs = [] ∧ genieScanStateBefore ω (p :: ps)
    else match rs with
      | [] => False
      | r :: rs => genieReveal p.kind s.counter (p.count ω) = r ∧
          p.kind.remainderAllowed r (p.restCount ω) ∧
          genieScanStateAfter ω (s.addCount p.label r.lowerBound) ps rs

/-- Each fixed scan atom intersects the old state in exactly the split-state
event. This includes all branches that stop before reaching the fresh slice. -/
theorem genieCountTrace_state_update (ω : Ω) (s : GenieScanOutcome ι)
    (ps : List (GenieCountPiece Ω ι)) (rs : List GenieReveal) :
    (genieScanStateBefore ω ps ∧ genieCountTrace ω s ps = rs) ↔ genieScanStateAfter ω s ps rs := by
  induction ps generalizing s rs with
  | nil => simp [genieScanStateBefore, genieCountTrace, genieScanStateAfter, eq_comm]
  | cons p ps ih =>
    by_cases hs : 2 ≤ s.counter
    · simp [genieCountTrace, genieScanStateAfter, hs, eq_comm, and_comm]
    · cases rs with
      | nil => simp [genieCountTrace, genieScanStateAfter, hs]
      | cons r rs =>
        simp only [genieScanStateBefore, genieCountTrace, genieScanStateAfter, hs, ite_false,
          List.cons.injEq]
        constructor
        · rintro ⟨⟨hp, hps⟩, hr, htail⟩
          have hu := (genie_count_update p.kind s.counter (p.count ω) (p.restCount ω) r).mp ⟨hp, hr⟩
          refine ⟨hr, hu.2, (ih (s.addCount p.label r.lowerBound) rs).mp ⟨hps, ?_⟩⟩
          simpa only [hr] using htail
        · rintro ⟨hr, hn, htail⟩
          have hp := (genie_count_update p.kind s.counter (p.count ω) (p.restCount ω) r).mpr ⟨hr, hn⟩
          obtain ⟨hps, ht⟩ := (ih (s.addCount p.label r.lowerBound) rs).mpr htail
          exact ⟨⟨hp.1, hps⟩, hr, by simpa only [hr] using ht⟩

/-- The stopped scan supplied with the actual count of every inspected piece. -/
def genieCountOutcome (ω : Ω) (s : GenieScanOutcome ι) :
    List (GenieCountPiece Ω ι) → GenieScanOutcome ι
  | [] => s
  | p :: ps =>
    if 2 ≤ s.counter then s
    else genieCountOutcome ω (s.addCount p.label (p.count ω)) ps

/-- The public decoder uses only the reports and the order of the pieces. -/
def genieDecode {ι : Type*} (s : GenieScanOutcome ι) :
    List ι → List GenieReveal → GenieScanOutcome ι
  | i :: is, r :: rs => genieDecode (s.addCount i r.lowerBound) is rs
  | _, _ => s

/-- The report list determines the same capped count and winner as direct
inspection of the counts, including scans that stop immediately. -/
theorem genieDecode_eq_countOutcome (ω : Ω) (s : GenieScanOutcome ι)
    (ps : List (GenieCountPiece Ω ι)) :
    genieDecode s (ps.map GenieCountPiece.label) (genieCountTrace ω s ps) =
      genieCountOutcome ω s ps := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    by_cases hs : 2 ≤ s.counter
    · simp [genieCountTrace, genieCountOutcome, genieDecode, hs]
    · simp only [genieCountTrace, genieCountOutcome, List.map_cons, hs, ite_false, genieDecode]
      rw [ih, genieReveal_addCount]

/-- With a valid starting counter, the decoded feedback is the total number
of packets capped at two. -/
theorem genieCountOutcome_counter (ω : Ω) (s : GenieScanOutcome ι)
    (ps : List (GenieCountPiece Ω ι)) (hs : s.counter ≤ 2) :
    (genieCountOutcome ω s ps).counter = min (s.counter + (ps.map (fun p => p.count ω)).sum) 2 := by
  induction ps generalizing s with
  | nil => simpa [genieCountOutcome] using (min_eq_left hs).symm
  | cons p ps ih =>
    by_cases hstop : 2 ≤ s.counter
    · simp only [genieCountOutcome, hstop, ite_true, List.map_cons, List.sum_cons]
      omega
    · simp only [genieCountOutcome, hstop, ite_false, List.map_cons, List.sum_cons]
      rw [ih (s.addCount p.label (p.count ω))]
      · simp only [GenieScanOutcome.addCount]
        omega
      · exact min_le_right _ _

/-- A successful scan with counter initially zero identifies a piece whose
count is one. For a nonzero initial counter, it can retain an earlier winner. -/
theorem genieCountOutcome_winner (ω : Ω) (s : GenieScanOutcome ι)
    (ps : List (GenieCountPiece Ω ι)) (hs : (genieCountOutcome ω s ps).counter = 1) :
    (s.counter = 1 ∧ (genieCountOutcome ω s ps).winner = s.winner) ∨
      ∃ p ∈ ps, p.count ω = 1 ∧ (genieCountOutcome ω s ps).winner = some p.label := by
  induction ps generalizing s with
  | nil => exact Or.inl ⟨hs, rfl⟩
  | cons p ps ih =>
    by_cases hstop : 2 ≤ s.counter
    · simp only [genieCountOutcome, hstop, ite_true] at hs
      omega
    · simp only [genieCountOutcome, hstop, ite_false] at hs ⊢
      obtain ⟨hstep, hw⟩ | ⟨q, hq, hcount, hw⟩ := ih (s.addCount p.label (p.count ω)) hs
      · have hc : min (s.counter + p.count ω) 2 = 1 := hstep
        by_cases hz : s.counter = 0
        · right
          refine ⟨p, List.mem_cons_self, by omega, ?_⟩
          refine hw.trans ?_
          change (if min (s.counter + p.count ω) 2 = 1 then
            (if s.counter = 0 then some p.label else s.winner) else none) = some p.label
          rw [hc, if_pos rfl, if_pos hz]
        · left
          refine ⟨by omega, hw.trans ?_⟩
          change (if min (s.counter + p.count ω) 2 = 1 then
            (if s.counter = 0 then some p.label else s.winner) else none) = s.winner
          rw [hc, if_pos rfl, if_neg hz]
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hcount, hw⟩

/-- The range of each fixed scan is finite, independently of the number of
possible packet counts. -/
theorem genieCountTrace_finite_range (s : GenieScanOutcome ι) (ps : List (GenieCountPiece Ω ι)) :
    (range (fun ω => genieCountTrace ω s ps)).Finite := by
  induction ps generalizing s with
  | nil =>
    exact (finite_singleton []).subset (by rintro _ ⟨ω, rfl⟩; rfl)
  | cons p ps ih =>
    by_cases hs : 2 ≤ s.counter
    · exact (finite_singleton []).subset (by rintro _ ⟨ω, rfl⟩; simp [genieCountTrace, hs])
    · refine ((finite_univ (α := GenieReveal)).biUnion
        (t := fun r => List.cons r '' range (fun ω => genieCountTrace ω
          (s.addCount p.label r.lowerBound) ps))
        (fun r _ => (ih (s.addCount p.label r.lowerBound)).image _)).subset ?_
      rintro _ ⟨ω, rfl⟩
      let r := genieReveal p.kind s.counter (p.count ω)
      exact mem_iUnion.2 ⟨r, mem_iUnion.2 ⟨mem_univ r,
        ⟨_, mem_range_self ω, by simp [genieCountTrace, hs, r]⟩⟩⟩

/-- Measurable packet counts give measurable report fibers for each stopped scan. -/
theorem genieCountTrace_measurable_fiber [MeasurableSpace Ω]
    (s : GenieScanOutcome ι) (ps : List (GenieCountPiece Ω ι))
    (hcount : ∀ p ∈ ps, Measurable p.count) (rs : List GenieReveal) :
    MeasurableSet ((fun ω => genieCountTrace ω s ps) ⁻¹' {rs}) := by
  classical
  induction ps generalizing s rs with
  | nil => cases rs <;> simp [genieCountTrace, preimage_const]
  | cons p ps ih =>
    by_cases hs : 2 ≤ s.counter
    · cases rs <;> simp [genieCountTrace, hs, preimage_const]
    · cases rs with
      | nil =>
        have he : ((fun ω => genieCountTrace ω s (p :: ps)) ⁻¹' {[]}) = ∅ := by
          ext ω
          simp [genieCountTrace, hs]
        rw [he]
        exact MeasurableSet.empty
      | cons r rs =>
        have he : ((fun ω => genieCountTrace ω s (p :: ps)) ⁻¹' {r :: rs}) =
            (p.count ⁻¹' {m | genieReveal p.kind s.counter m = r}) ∩
              ((fun ω => genieCountTrace ω (s.addCount p.label r.lowerBound) ps) ⁻¹' {rs}) := by
          ext ω
          simp only [genieCountTrace, hs, ite_false, mem_preimage, mem_singleton_iff, mem_inter_iff,
            mem_ofPred_eq, List.cons.injEq]
          constructor
          · rintro ⟨hr, htail⟩
            exact ⟨hr, by simpa only [hr] using htail⟩
          · rintro ⟨hr, htail⟩
            exact ⟨hr, by simpa only [hr] using htail⟩
        rw [he]
        exact ((hcount p List.mem_cons_self) MeasurableSet.of_discrete).inter
          (ih (s := s.addCount p.label r.lowerBound) (rs := rs)
            (hcount := fun q hq => hcount q (List.mem_cons_of_mem _ hq)))

open Lean Elab Command in
run_cmd do
  for n in [``genie_count_update, ``genieReveal_addCount, ``genieCountTrace_state_update,
      ``genieDecode_eq_countOutcome,
      ``genieCountOutcome_counter, ``genieCountOutcome_winner, ``genieCountTrace_finite_range,
      ``genieCountTrace_measurable_fiber] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
