import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinVisitSource

/-! # Copy the current penalties and both axis counts into the private visit bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein

open RationalRegisters BernsteinFieldProgram TimedTransducer
open BernsteinFieldBank (persistent)
open RatePenaltyProducer (Cursor)
open ReducerCanonicalLayout (AxisBank gridFields)
open LPFieldProducer (StreamAlphabet store)

private inductive VisitAxisWord where
  | penalty (side : Bool)
  | count (side : Bool)

private def VisitAxisWord.controller : VisitAxisWord → RatePenaltyProducer.Field
  | .penalty side => .inr (.point side)
  | .count side => .inl (.count side)

private def VisitAxisWord.destination (word : VisitAxisWord) (k l : ℕ) : PhysicalBank k l :=
  match word with
  | .penalty false => persistent (core (physicalFields k l)) .penalty₁
  | .penalty true => persistent (core (physicalFields k l)) .penalty₂
  | .count false => .inr (.inr (.inr 4))
  | .count true => .inr (.inr (.inr 5))

private def VisitAxisWord.value (word : VisitAxisWord) {k l : ℕ} (s : RegisterState (AxisBank k l)) : ℚ :=
  s.bank (gridFields word.controller)

private def axisCopyLayout (solver : KhachiyanBinarySolver) (k l : ℕ) (word : VisitAxisWord) :
    SolverResultTransfer.Layout (VisitAlphabet solver k l) where
  source := .inl (slot (gridFields word.controller))
  destination := visitTape (.inr (.inl (slot (word.destination k l))))
  scratch := visitTape (.inr (.inr true))
  source_ne_destination := Sum.inl_ne_inr
  source_ne_scratch := Sum.inl_ne_inr
  destination_ne_scratch := by rintro ⟨⟩
  sourceAlphabet := Equiv.refl Bool
  destinationAlphabet := Equiv.refl Bool
  scratchAlphabet := Equiv.refl Bool

private def axisCopyState {k l : ℕ} (word : VisitAxisWord) (outer : RegisterState (AxisBank k l))
    (s : RegisterState (PhysicalBank k l)) : RegisterState (PhysicalBank k l) :=
  {s with bank := Function.update s.bank (word.destination k l) (word.value outer) }

private def axisWords : List VisitAxisWord := [.penalty false, .penalty true, .count false, .count true]

def visitAxisCopyRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (VisitAlphabet solver k l) :=
  Routine.sequence (fun word => copyRoutine (axisCopyLayout solver k l word)) axisWords

def visitAxisCopyState {k l : ℕ} (outer : RegisterState (AxisBank k l)) (s : RegisterState (PhysicalBank k l)) :
    RegisterState (PhysicalBank k l) :=
  axisWords.foldl (fun t word => axisCopyState word outer t) s

noncomputable def visitBankWiring (solver : KhachiyanBinarySolver) (k l : ℕ) :
    RoutineTapeEmbedding.Layout (StreamAlphabet solver (PhysicalBank k l)) (VisitAlphabet solver k l) where
  tape := Function.Embedding.inr.trans (visitWiring solver k l).tape
  alphabet x := (visitWiring solver k l).alphabet (.inr x)

noncomputable def withBank (solver : KhachiyanBinarySolver) {k l : ℕ} (base : ∀ t, List (VisitAlphabet solver k l t))
    (s : RegisterState (PhysicalBank k l)) (stream : List Bool) : ∀ t, List (VisitAlphabet solver k l t) :=
  RoutineTapeEmbedding.tapes (visitBankWiring solver k l) base (store solver s stream)

theorem sourceFinish_withBank (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (hk : 0 < I.k) (hl : 0 < I.l) :
    withBank solver (sourceFinish solver I v hk hl) (initialBank I hk hl) [] = sourceFinish solver I v hk hl := by
  apply RoutineTapeEmbedding.tapes_eq_of_compatible
  intro t
  exact (RoutineTapeEmbedding.tapes_at (visitWiring solver I.k I.l) (initialTapes solver I v)
    (initialBankFinish solver I hk hl) (.inr t)).trans
    (congrArg (List.map id) (initialBankFinish_store solver I hk hl t))

private theorem outerSource_kept (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (hk : 0 < I.k) (hl : 0 < I.l)
    (word : VisitAxisWord) (s : RegisterState (PhysicalBank I.k I.l)) :
    withBank solver (sourceFinish solver I v hk hl) s [] (axisCopyLayout solver I.k I.l word).source =
      encodeRational (word.value v.registers) := by
  have bankOutside : ¬ ∃ i, (visitBankWiring solver I.k I.l).tape i = (axisCopyLayout solver I.k I.l word).source := by
    rintro ⟨i, eq⟩
    cases eq
  have sourceOutside : ¬ ∃ i, (visitWiring solver I.k I.l).tape i = (axisCopyLayout solver I.k I.l word).source := by
    rintro ⟨i, eq⟩
    cases eq
  rw [withBank, RoutineTapeEmbedding.tapes_other _ _ _ bankOutside, sourceFinish,
    RoutineTapeEmbedding.tapes_other _ _ _ sourceOutside]
  exact memory_slot solver v.registers _

private theorem copyInput (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (hk : 0 < I.k) (hl : 0 < I.l)
    (word : VisitAxisWord) (s : RegisterState (PhysicalBank I.k I.l)) :
    let a := axisCopyLayout solver I.k I.l word
    let ts := withBank solver (sourceFinish solver I v hk hl) s []
    SolverResultTransfer.tapes a ts (encodeRational (word.value v.registers))
      (encodeRational (s.bank (word.destination I.k I.l))) [] = ts := by
  intro a ts
  have source : ts a.source = encodeRational (word.value v.registers) := outerSource_kept solver I v hk hl word s
  have destination : ts a.destination = encodeRational (s.bank (word.destination I.k I.l)) := by
    exact (RoutineTapeEmbedding.tapes_at (visitBankWiring solver I.k I.l) (sourceFinish solver I v hk hl)
      (store solver s []) (.inl (slot (word.destination I.k I.l)))).trans
      ((List.map_id _).trans (memory_slot solver s _))
  have scratch : ts a.scratch = [] := by
    exact RoutineTapeEmbedding.tapes_at (visitBankWiring solver I.k I.l) (sourceFinish solver I v hk hl)
      (store solver s []) (.inr true)
  funext t
  by_cases atSource : t = a.source
  · subst t
    exact (SolverResultTransfer.tapes_source a ts _ _ _).trans ((List.map_id _).trans source.symm)
  by_cases atDestination : t = a.destination
  · subst t
    exact (SolverResultTransfer.tapes_destination a ts _ _ _).trans ((List.map_id _).trans destination.symm)
  by_cases atScratch : t = a.scratch
  · subst t
    exact (SolverResultTransfer.tapes_scratch a ts _ _ _).trans scratch.symm
  exact SolverResultTransfer.tapes_other a ts _ _ _ atSource atDestination atScratch

private theorem copyOutput (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (hk : 0 < I.k) (hl : 0 < I.l)
    (word : VisitAxisWord) (s : RegisterState (PhysicalBank I.k I.l)) :
    let a := axisCopyLayout solver I.k I.l word
    let ts := withBank solver (sourceFinish solver I v hk hl) s []
    SolverResultTransfer.tapes a ts (encodeRational (word.value v.registers)) (encodeRational (word.value v.registers)) [] =
      withBank solver (sourceFinish solver I v hk hl) (axisCopyState word v.registers s) [] := by
  intro a ts
  let w := visitBankWiring solver I.k I.l
  let base := sourceFinish solver I v hk hl
  let next := axisCopyState word v.registers s
  funext t
  by_cases h : ∃ j, w.tape j = t
  · obtain ⟨j, rfl⟩ := h
    refine Eq.trans ?_ (RoutineTapeEmbedding.tapes_at w base (store solver next []) j).symm
    change SolverResultTransfer.tapes a ts (encodeRational (word.value v.registers))
      (encodeRational (word.value v.registers)) [] (w.tape j) = (store solver next [] j).map id
    have outsideSource : w.tape j ≠ a.source := by rintro ⟨⟩
    by_cases changed : j = .inl (slot (word.destination I.k I.l))
    · subst j
      change SolverResultTransfer.tapes a ts (encodeRational (word.value v.registers))
        (encodeRational (word.value v.registers)) [] a.destination =
          (memory solver (axisCopyState word v.registers s) (slot (word.destination I.k I.l))).map id
      refine (SolverResultTransfer.tapes_destination a ts _ _ _).trans ?_
      change (encodeRational (word.value v.registers)).map id =
        (memory solver (axisCopyState word v.registers s) (slot (word.destination I.k I.l))).map id
      have updated : (axisCopyState word v.registers s).bank (word.destination I.k I.l) = word.value v.registers := by
        change Function.update s.bank (word.destination I.k I.l) (word.value v.registers)
          (word.destination I.k I.l) = word.value v.registers
        exact Function.update_self _ _ _
      rw [memory_slot, updated]
    · have outsideDest : w.tape j ≠ a.destination := fun eq => changed (w.tape.injective eq)
      by_cases blank : j = .inr true
      · subst j
        exact SolverResultTransfer.tapes_scratch _ _ _ _ _
      · refine Eq.trans (SolverResultTransfer.tapes_other _ _ _ _ _ outsideSource outsideDest
          (fun eq => blank (w.tape.injective eq))) ?_
        refine Eq.trans (RoutineTapeEmbedding.tapes_at w base (store solver s []) j) ?_
        apply congrArg (List.map id)
        rcases j with ((i | (r | ⟨⟩)) | b)
        · rfl
        · have eq : r ≠ word.destination I.k I.l := fun e => changed (by subst r; rfl)
          have preserved : (axisCopyState word v.registers s).bank r = s.bank r := Function.update_of_ne eq _ _
          change memory solver s (slot r) = memory solver (axisCopyState word v.registers s) (slot r)
          rw [memory_slot, memory_slot, preserved]
        · rfl
        · cases b <;> rfl
  · change _ = RoutineTapeEmbedding.tapes w base (store solver next []) t
    rw [RoutineTapeEmbedding.tapes_other w _ _ h]
    have drift : ts t = base t := RoutineTapeEmbedding.tapes_other w _ _ h
    by_cases src : t = a.source
    · subst t
      refine (SolverResultTransfer.tapes_source a ts _ _ _).trans ?_
      exact (List.map_id _).trans ((outerSource_kept solver I v hk hl word s).symm.trans drift)
    have dest : t ≠ a.destination := fun e => h ⟨.inl (slot (word.destination I.k I.l)), e.symm⟩
    have scratch : t ≠ a.scratch := fun e => h ⟨.inr true, e.symm⟩
    exact (SolverResultTransfer.tapes_other _ _ _ _ _ src dest scratch).trans drift

private noncomputable def axisCopyInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (hk : 0 < I.k) (hl : 0 < I.l)
    (word : VisitAxisWord) (s : RegisterState (PhysicalBank I.k I.l)) :
    let base := sourceFinish solver I v hk hl
    (copyRoutine (axisCopyLayout solver I.k I.l word)).Runs (withBank solver base s [])
      (withBank solver base (axisCopyState word v.registers s) [])
      ((encodeRational (s.bank (word.destination I.k I.l))).length + 2 * (encodeRational (word.value v.registers)).length + 3) := by
  intro base
  have run := copyInTime (axisCopyLayout solver I.k I.l word) (withBank solver base s [])
    (encodeRational (word.value v.registers)) (encodeRational (s.bank (word.destination I.k I.l)))
  rw [copyInput, copyOutput] at run
  exact run

private def axisCopyTime {k l : ℕ} (outer : RegisterState (AxisBank k l)) (word : VisitAxisWord)
    (s : RegisterState (PhysicalBank k l)) : ℕ :=
  (encodeRational (s.bank (word.destination k l))).length + 2 * (encodeRational (word.value outer)).length + 3

def visitAxisCopyTime {k l : ℕ} (outer : RegisterState (AxisBank k l)) (s : RegisterState (PhysicalBank k l)) : ℕ :=
  Routine.sequenceCost (fun word t => axisCopyState word outer t) (axisCopyTime outer) axisWords s

/-- The copied penalties and counts come from the current grid registers,
while the original input and all accumulated streams remain on their tapes. -/
noncomputable def visitAxisCopyInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (hk : 0 < I.k) (hl : 0 < I.l)
    (s : RegisterState (PhysicalBank I.k I.l)) :
    let base := sourceFinish solver I v hk hl
    (visitAxisCopyRoutine solver I.k I.l).Runs (withBank solver base s [])
      (withBank solver base (visitAxisCopyState v.registers s) []) (visitAxisCopyTime v.registers s) := by
  intro base
  let update := fun w t => axisCopyState w v.registers t
  have trace (words : List VisitAxisWord) (t : RegisterState (PhysicalBank I.k I.l)) :
      Routine.validTrace update (fun _ _ => True) words t := by
    induction words generalizing t with
    | nil => trivial
    | cons _ _ ih => exact ⟨trivial, ih _⟩
  exact Routine.sequenceInTime (fun w => copyRoutine (axisCopyLayout solver I.k I.l w))
    (fun t => withBank solver base t []) update (axisCopyTime v.registers) (fun _ _ => True)
    (fun w t _ => axisCopyInTime solver I v hk hl w t) axisWords s (trace axisWords s)

theorem visitAxisCopyBounds {k l B : ℕ} (outer : RegisterState (AxisBank k l))
    (s : RegisterState (PhysicalBank k l)) (fit : BankFits B s)
    (penalty : ∀ side : Bool, BernsteinRatHeight (outer.bank (gridFields (.inr (.point side)))) B)
    (count : ∀ side : Bool, BernsteinRatHeight (outer.bank (gridFields (.inl (.count side)))) B) :
    BankFits B (visitAxisCopyState outer s) ∧ visitAxisCopyTime outer s ≤ 4 * (3 * (4 * B + 7) + 3) + 1 := by
  let update := fun w t => axisCopyState w outer t
  have read (w : VisitAxisWord) : BernsteinRatHeight (w.value outer) B := by
    cases w with
    | penalty side => exact penalty side
    | count side => exact count side
  have next (w : VisitAxisWord) (t : RegisterState (PhysicalBank k l)) (fit : BankFits B t) :
      BankFits B (update w t) := by
    refine ⟨?_, fit.held⟩
    intro r
    by_cases hit : r = w.destination k l
    · subst r
      change BernsteinRatHeight (Function.update t.bank (w.destination k l) (w.value outer) (w.destination k l)) B
      rw [Function.update_self]
      exact read w
    · change BernsteinRatHeight (Function.update t.bank (w.destination k l) (w.value outer) r) B
      rw [Function.update_of_ne hit]
      exact fit.values r
  have trace (words : List VisitAxisWord) (t : RegisterState (PhysicalBank k l)) (fit : BankFits B t) :
      Routine.validTrace update (fun _ t => BankFits B t) words t ∧
      BankFits B (words.foldl (fun t w => update w t) t) := by
    induction words generalizing t with
    | nil => exact ⟨trivial, fit⟩
    | cons w words ih =>
      obtain ⟨tail, done⟩ := ih (update w t) (next w t fit)
      exact ⟨⟨fit, tail⟩, done⟩
  have cost (w : VisitAxisWord) (t : RegisterState (PhysicalBank k l)) (fit : BankFits B t) :
      axisCopyTime outer w t ≤ 3 * (4 * B + 7) + 3 := by
    have stored : (encodeRational (t.bank (w.destination k l))).length ≤ 4 * B + 7 := by
      simpa only [encodeRational_length, bernsteinRatBitLength] using (fit.values (w.destination k l)).bitLength_le
    have incoming : (encodeRational (w.value outer)).length ≤ 4 * B + 7 := by
      simpa only [encodeRational_length, bernsteinRatBitLength] using (read w).bitLength_le
    unfold axisCopyTime
    omega
  exact ⟨(trace axisWords s fit).2, Routine.sequenceCost_le update (axisCopyTime outer)
    (fun _ t => BankFits B t) _ cost axisWords s (trace axisWords s fit).1⟩

theorem visitAxisCopyState_penalty {k l : ℕ} (outer : RegisterState (AxisBank k l))
    (s : RegisterState (PhysicalBank k l)) (side : Bool) :
    (visitAxisCopyState outer s).bank (persistent (core (physicalFields k l))
      (if side then .penalty₂ else .penalty₁)) = outer.bank (gridFields (.inr (.point side))) := by
  cases side <;> simp [visitAxisCopyState, axisWords, axisCopyState, VisitAxisWord.destination,
    VisitAxisWord.value, VisitAxisWord.controller, physicalFields, core, persistent, Function.update]

theorem visitAxisCopyState_count {k l : ℕ} (outer : RegisterState (AxisBank k l))
    (s : RegisterState (PhysicalBank k l)) (side : Bool) :
    (visitAxisCopyState outer s).bank (.inr (.inr (.inr (if side then 5 else 4)))) =
      outer.bank (gridFields (.inl (.count side))) := by
  cases side <;> simp [visitAxisCopyState, axisWords, axisCopyState, VisitAxisWord.destination,
    VisitAxisWord.value, VisitAxisWord.controller, physicalFields, core, persistent, Function.update]

theorem visitAxisCopyState_preserves {k l : ℕ} (outer : RegisterState (AxisBank k l))
    (s : RegisterState (PhysicalBank k l)) {r : PhysicalBank k l}
    (noPenalty : ∀ side : Bool, r ≠ persistent (core (physicalFields k l)) (if side then .penalty₂ else .penalty₁))
    (noCount : ∀ side : Bool, r ≠ .inr (.inr (.inr (if side then 5 else 4)))) :
    (visitAxisCopyState outer s).bank r = s.bank r := by
  have p₁ : r ≠ (VisitAxisWord.penalty false).destination k l := noPenalty false
  have p₂ : r ≠ (VisitAxisWord.penalty true).destination k l := noPenalty true
  have c₁ : r ≠ (VisitAxisWord.count false).destination k l := noCount false
  have c₂ : r ≠ (VisitAxisWord.count true).destination k l := noCount true
  simp only [visitAxisCopyState, axisWords, List.foldl_cons, List.foldl_nil, axisCopyState]
  rw [Function.update_of_ne c₂, Function.update_of_ne c₁, Function.update_of_ne p₂, Function.update_of_ne p₁]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein
