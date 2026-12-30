import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinVisitCore
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyMachine

/-! # Return one exact grid reply and recycle all of its private working tapes -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein

open StateTransition Turing TimedTransducer RationalRegisters BernsteinFieldProgram LPFieldProducer
open RatePenaltyProducer (Cursor Grid)
open ReducerCanonicalLayout (AxisBank gridFields)
open scoped BigOperators

private abbrev replyTape {solver : KhachiyanBinarySolver} {k l : ℕ} : VisitTrack solver k l :=
  .inr (.inl .word)

private def visitReplyLayout (solver : KhachiyanBinarySolver) (k l : ℕ) :
    SolverResultTransfer.Layout (VisitAlphabet solver k l) where
  source := visitTape (originalOutput solver k l)
  destination := replyTape
  scratch := visitTape (.inr (.inr true))
  source_ne_destination := by rintro ⟨⟩
  source_ne_scratch := by rintro ⟨⟩
  destination_ne_scratch := by rintro ⟨⟩
  sourceAlphabet := solver.machine.outputAlphabet
  destinationAlphabet := Equiv.refl Bool
  scratchAlphabet := Equiv.refl Bool

noncomputable def privateTapes (solver : KhachiyanBinarySolver) (k l : ℕ) : List (VisitTrack solver k l) :=
  (Finset.univ.toList : List (SourceTrack solver k l)).map visitTape

theorem visitPrivateTapeCount (solver : KhachiyanBinarySolver) (k l : ℕ) :
    (privateTapes solver k l).length = Fintype.card (SourceTrack solver k l) := by
  simp [privateTapes]

private theorem privateTapes_mem (solver : KhachiyanBinarySolver) (k l : ℕ) (t : VisitTrack solver k l) :
    t ∈ privateTapes solver k l ↔ ∃ j, visitTape j = t := by
  simp [privateTapes]

private theorem visitCoreFinish_other (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l) (p : ℚ × ℚ)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (s : RegisterState (PhysicalBank I.k I.l))
    (t : VisitTrack solver I.k I.l) (outside : ∀ j, t ≠ visitTape j) :
    visitCoreFinish solver I ix iy p v s t = initialTapes solver I v t := by
  unfold visitCoreFinish sourceFinish
  rw [RoutineTapeEmbedding.tapes_other _ _ _ (fun ⟨j, eq⟩ => outside (.inr j) eq.symm),
    RoutineTapeEmbedding.tapes_other _ _ _ (fun ⟨j, eq⟩ => outside j eq.symm)]

private theorem visitCoreFinish_scratch (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l) (p : ℚ × ℚ)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (s : RegisterState (PhysicalBank I.k I.l)) :
    visitCoreFinish solver I ix iy p v s (visitReplyLayout solver I.k I.l).scratch = [] := by
  let base := sourceFinish solver I v (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt)
  have blank : withReply solver s (I.programAt p) (.inr true) = [] := by
    rw [withReply, RoutineTapeEmbedding.tapes_other]
    · rw [readyForSolver, Function.update_of_ne]
      · rfl
      · rintro ⟨⟩
    · rintro ⟨j, eq⟩
      cases eq
  exact (RoutineTapeEmbedding.tapes_at (visitBankWiring solver I.k I.l) base
    (withReply solver s (I.programAt p)) (.inr true)).trans ((List.map_id _).trans blank)

private theorem visitReply_start (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l) (p : ℚ × ℚ)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (s : RegisterState (PhysicalBank I.k I.l)) :
    let a := visitReplyLayout solver I.k I.l
    let base := visitCoreFinish solver I ix iy p v s
    let reply := encodeRational (solver.solve (I.programAt p))
    SolverResultTransfer.tapes a base reply [] [] = base := by
  intro a base reply
  funext t
  by_cases src : t = a.source
  · subst t
    rw [SolverResultTransfer.tapes_source]
    exact (visitCoreFinish_reply solver I ix iy p v s).symm
  by_cases dest : t = a.destination
  · subst t
    rw [SolverResultTransfer.tapes_destination]
    have other := visitCoreFinish_other solver I ix iy p v s a.destination (by intro j; rintro ⟨⟩)
    have blank : initialTapes solver I v a.destination = [] := rfl
    exact blank.symm.trans other.symm
  by_cases scratch : t = a.scratch
  · subst t
    rw [SolverResultTransfer.tapes_scratch]
    simpa only [List.map_nil] using (visitCoreFinish_scratch solver I ix iy p v s).symm
  exact SolverResultTransfer.tapes_other _ _ _ _ _ src dest scratch

private noncomputable def afterCopy (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l) (p : ℚ × ℚ)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (s : RegisterState (PhysicalBank I.k I.l)) :
    ∀ t, List (VisitAlphabet solver I.k I.l t) :=
  let word := encodeRational (solver.solve (I.programAt p))
  SolverResultTransfer.tapes (visitReplyLayout solver I.k I.l) (visitCoreFinish solver I ix iy p v s) word word []

noncomputable def visitRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) (ix : Fin k) (iy : Fin l) :
    Routine (VisitAlphabet solver k l) :=
  (visitCoreRoutine solver k l ix iy).followedBy
    ((copyRoutine (visitReplyLayout solver k l)).followedBy (TimedRoutineHalt.clearRoutine (privateTapes solver k l)))

noncomputable def visitCoreCap (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l) : ℕ :=
  I.penaltyGrid.sup (visitCoreTime solver I ix iy)

noncomputable def visitTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l) (H : ℕ) : ℕ :=
  let body := visitCoreRoutine solver I.k I.l ix iy
  let tm := body.machine RateReplyFromSource.inputTape replyTape
  let cap := visitCoreCap solver I ix iy
  cap + ((2 * (4 * H + 7) + 3) + ((privateTapes solver I.k I.l).length * (cap * tm2PushBound tm + 1) + 1))

private theorem visitReply_finish (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l) (p : ℚ × ℚ)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (s : RegisterState (PhysicalBank I.k I.l)) :
    ReducerCleanup.clearTapes (privateTapes solver I.k I.l) (afterCopy solver I ix iy p v s) =
      RateReplyClient.store solver (visitExtra solver I) v.registers (encodeRational (solver.solve (I.programAt p))) v.payload := by
  let a := visitReplyLayout solver I.k I.l
  funext t
  rw [ReducerCleanup.clearTapes_apply]
  by_cases mem : t ∈ privateTapes solver I.k I.l
  · obtain ⟨j, rfl⟩ := (privateTapes_mem solver I.k I.l t).mp mem
    rw [ite_eq_left mem]
    rfl
  rw [ite_eq_right mem]
  have privateTape : ¬ ∃ j, visitTape j = t := fun h => mem ((privateTapes_mem solver I.k I.l t).mpr h)
  by_cases dest : t = a.destination
  · subst t
    let word := encodeRational (solver.solve (I.programAt p))
    exact (SolverResultTransfer.tapes_destination a (visitCoreFinish solver I ix iy p v s) word word []).trans
      (List.map_id _)
  · have src : t ≠ a.source := fun eq => privateTape ⟨originalOutput solver I.k I.l, eq.symm⟩
    have scratch : t ≠ a.scratch := fun eq => privateTape ⟨.inr (.inr true), eq.symm⟩
    rw [afterCopy, SolverResultTransfer.tapes_other _ _ _ _ _ src dest scratch,
      visitCoreFinish_other solver I ix iy p v s t (fun j he => privateTape ⟨j, he.symm⟩)]
    rcases t with t | (t | t)
    · rfl
    · cases t <;> first | rfl | exact (dest rfl).elim
    · rfl

/-- A grid visit returns the exact canonical reply and releases all its
working tapes for reuse at the next pair of penalties. -/
noncomputable def timedVisit (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l)
    (hd : 1 ≤ (I.k - 1) + (I.l - 1)) (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ₁ : I.tolerance ≤ 1)
    (hp : ∀ z, 0 ≤ I.p z) (hp₁ : ∑ z, I.p z = 1)
    (hx : ∀ x y, 0 ≤ I.d₁ x y) (hy : ∀ x y, 0 ≤ I.d₂ x y)
    (hdiagx : ∀ x, I.d₁ x x = 0) (hdiagy : ∀ y, I.d₂ y y = 0) {B H : ℕ}
    (bound : ∀ p ∈ I.penaltyGrid, (encodeRational (solver.solve (I.programAt p))).length ≤ 4 * H + 7) :
    RateReplyClient.Visit (R := AxisBank I.k I.l) solver I gridFields (visitExtra solver I) B where
  routine := visitRoutine solver I.k I.l ix iy
  time := visitTime solver I ix iy H
  run v p hGrid ctl p₁ p₂ := by
    let r := visitCoreRoutine solver I.k I.l ix iy
    let tm := r.machine RateReplyFromSource.inputTape replyTape
    let cap := visitCoreCap solver I ix iy
    let width := cap * tm2PushBound tm
    have hGridSet : p ∈ I.penaltyGrid :=
      RationalTwoWayInput.solverRequestPoints_mem.mp (by rwa [Grid.forInput_points] at hGrid)
    have clock : visitCoreTime solver I ix iy p ≤ cap := Finset.le_sup hGridSet
    obtain ⟨s, run⟩ := visitCoreInTime solver I ix iy p hd hD hγ hγ₁ hp hp₁ hx hy hdiagx hdiagy hGrid v ctl p₁ p₂
    let f := visitCoreFinish solver I ix iy p v s
    let a := visitReplyLayout solver I.k I.l
    let word := encodeRational (solver.solve (I.programAt p))
    have copied := copyInTime a f word []
    rw [visitReply_start] at copied
    have lengthBound : 0 + 2 * word.length + 3 ≤ 2 * (4 * H + 7) + 3 := by
      have len : word.length ≤ 4 * H + 7 := bound p hGridSet
      omega
    have clearWidth (t : VisitTrack solver I.k I.l) (ht : t ∈ privateTapes solver I.k I.l) :
        (afterCopy solver I ix iy p v s t).length ≤ width := by
      have ht' := (privateTapes_mem solver I.k I.l t).mp ht
      have blank : initialTapes solver I v t = [] := by
        obtain ⟨j, rfl⟩ := ht'
        exact initialTapes_visit solver I v j
      have workBound := tm2_stack_length_le_of_time tm (enlargeTime run clock) t
      change (f t).length ≤ (initialTapes solver I v t).length + width at workBound
      rw [blank, List.length_nil, Nat.zero_add] at workBound
      by_cases src : t = a.source
      · subst t
        have kept : afterCopy solver I ix iy p v s a.source = f a.source :=
          (SolverResultTransfer.tapes_source a f word word []).trans (visitCoreFinish_reply solver I ix iy p v s).symm
        exact (congrArg List.length kept).le.trans workBound
      have dest : t ≠ a.destination := by
        rintro rfl
        obtain ⟨j, eq⟩ := ht'
        cases eq
      by_cases sct : t = a.scratch
      · subst t
        have empty : afterCopy solver I ix iy p v s a.scratch = [] :=
          SolverResultTransfer.tapes_scratch a f word word []
        rw [empty, List.length_nil]
        exact Nat.zero_le _
      exact (congrArg List.length (SolverResultTransfer.tapes_other a f word word [] src dest sct)).le.trans workBound
    have cleared := TimedRoutineHalt.clearInTime (privateTapes solver I.k I.l) (afterCopy solver I ix iy p v s) clearWidth
    rw [visitReply_finish] at cleared
    exact Routine.followedByInTime _ _ (enlargeTime run clock)
      (Routine.followedByInTime _ _ (enlargeTime copied lengthBound) cleared)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein
