import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyFold

/-! # Run the prepared dual grid and reducer on a single shared tape bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyPipeline

open RationalRegisters RatePenaltyProducer
open RateReplyClient (DeliveryExtra Buffers outputTapes)

abbrev Core (solver : KhachiyanBinarySolver) := RateReplyScalarLoad.Track solver

abbrev Extra (solver : KhachiyanBinarySolver) {E : Type} (Δ : E → Type) :=
  LPCallMachine.Alphabet (RateReplyScalarLoad.Alphabet solver) Δ

abbrev Alphabet (solver : KhachiyanBinarySolver) (R : Type) {E : Type} (Δ : E → Type) :=
  RateReplyClient.Ambient solver R (DeliveryExtra (Extra solver Δ))

variable {R E : Type} [DecidableEq R] [Fintype R] [DecidableEq E] {Δ : E → Type}

instance (solver : KhachiyanBinarySolver) : DecidableEq (Core solver ⊕ E) := inferInstanceAs
  (DecidableEq (RateReplyScalarLoad.Track solver ⊕ E))

abbrev coreTape {solver : KhachiyanBinarySolver} (t : Core solver) :
    Stack solver R ⊕ (RateReplyClient.Tape ⊕ (Bool ⊕ (Core solver ⊕ E))) :=
  .inr (.inr (.inr (.inl t)))

abbrev extraTape {solver : KhachiyanBinarySolver} (t : E) :
    Stack solver R ⊕ (RateReplyClient.Tape ⊕ (Bool ⊕ (Core solver ⊕ E))) :=
  .inr (.inr (.inr (.inr t)))

private def reducerTape (solver : KhachiyanBinarySolver) :
    Core solver → Stack solver R ⊕ (RateReplyClient.Tape ⊕ (Bool ⊕ (Core solver ⊕ E)))
  | .inl (.inl (.inr b)) => RateReplyClient.deliveredTape b
  | t => coreTape t

def foldWire (solver : KhachiyanBinarySolver) :
    RoutineTapeEmbedding.Layout (RateReplyScalarLoad.Alphabet solver) (Alphabet solver R Δ) where
  tape := ⟨reducerTape solver, by
    rintro ((a | b) | c) ((d | e) | f) h
    all_goals
      (try cases a) <;> (try cases d) <;>
        simp_all [reducerTape, Sum.inr.injEq, Sum.inl.injEq]⟩
  alphabet t := by rcases t with ((t | b) | t) | t <;> exact Equiv.refl _

def gridExtra (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (extra : ∀ e, List (Δ e)) :
    ∀ t, List (Extra solver Δ t) :=
  LPCallMachine.joinTapes (fun t => match t with
    | .inr .replies => I.reducerScalarFrame
    | _ => []) extra

variable (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
variable [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]

def start (extra : ∀ e, List (Δ e)) (s : RegisterState R) : ∀ t, List (Alphabet solver R Δ t) :=
  RateReplyClient.store solver (outputTapes (gridExtra solver I extra) Buffers.empty) s [] Buffers.empty

def afterGrid (extra : ∀ e, List (Δ e)) (a : Field ↪ R) (s : RegisterState R) :
    ∀ t, List (Alphabet solver R Δ t) :=
  RateReplyClient.store solver (outputTapes (gridExtra solver I extra) (RateReplyClient.reducerBuffers solver I))
    (RateReplyClient.finalRegisters solver I a s) [] Buffers.empty

noncomputable def finish (extra : ∀ e, List (Δ e)) (a : Field ↪ R) (s : RegisterState R) :
    ∀ t, List (Alphabet solver R Δ t) :=
  RoutineTapeEmbedding.tapes (foldWire solver) (afterGrid solver I extra a s) (RateReplyFold.finish solver I)

omit [Fintype R] [DecidableEq E] in
private theorem foldStart (extra : ∀ e, List (Δ e)) (a : Field ↪ R) (s : RegisterState R) :
    RoutineTapeEmbedding.tapes (foldWire solver) (afterGrid solver I extra a s) (RateReplyFold.start solver I) =
      afterGrid solver I extra a s := by
  apply RoutineTapeEmbedding.tapes_eq_of_compatible
  intro t
  rcases t with (((f | p) | b) | t) | t
  · rfl
  · rfl
  · cases b <;> exact (List.map_id _).symm
  · rfl
  · cases t <;> first | rfl | exact (List.map_id _).symm

def routine (a : Field ↪ R) (solve : Routine (Alphabet solver R Δ)) : Routine (Alphabet solver R Δ) :=
  (RateReplyClient.gridDeliveryRoutine solver a solve).followedBy
    (RoutineTapeEmbedding.routine (foldWire solver) (RateReplyFold.routine solver))

def time (B H solveTime : ℕ) : ℕ :=
  RateReplyClient.gridDeliveryTime solver I B (4 * H + 7) solveTime + RateReplyFold.time solver I H

/-- The single backend visit is the only pending transition certificate.
Scalar preparation, ordered framing, and the exact final reducer are executed
by the composed machine on the same tapes. -/
noncomputable def inTime (a : Field ↪ R) (extra : ∀ e, List (Δ e)) {B H : ℕ}
    (solve : RateReplyClient.Visit solver I a
      (outputTapes (gridExtra solver I extra) Buffers.empty) B)
    {s : RegisterState R} (fits : GridFits (Grid.forInput I) B) (ready : Outer a s (Grid.forInput I) B 0)
    (hk : 0 < I.k) (hl : 0 < I.l) (hd : 1 ≤ (I.k - 1) + (I.l - 1)) (bound : RateReplyReduce.Height solver I H) :
    (routine solver a solve.routine).Runs (start solver I extra s)
      (finish solver I extra a s) (time solver I B H solve.time) := by
  have gridRun := RateReplyClient.gridAndDeliverInTime solver I a (gridExtra solver I extra) solve
    (RateReplyReduce.Height.words solver I bound) fits ready
  have foldRun := RoutineTapeEmbedding.inTime (foldWire solver) (RateReplyFold.routine solver)
    (afterGrid solver I extra a s) (RateReplyFold.inTime solver I hk hl hd bound)
  rw [foldStart] at foldRun
  exact Routine.followedByInTime _ _ gridRun foldRun

abbrev outputTape := fun (solver : KhachiyanBinarySolver) =>
  coreTape (R := R) (E := E) (RateReplyScalarLoad.outputTape solver)

omit [Fintype R] [DecidableEq E] in
theorem finish_output (extra : ∀ e, List (Δ e)) (a : Field ↪ R) (s : RegisterState R) :
    finish solver I extra a s (outputTape solver) = encodeRational (I.solve solver) := by
  have h := RoutineTapeEmbedding.tapes_at (foldWire solver) (afterGrid solver I extra a s)
    (RateReplyFold.finish solver I) (RateReplyScalarLoad.outputTape solver)
  change _ = (RateReplyFold.finish solver I (RateReplyScalarLoad.outputTape solver)).map id at h
  rwa [List.map_id, RateReplyFold.finish_output] at h

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyPipeline
