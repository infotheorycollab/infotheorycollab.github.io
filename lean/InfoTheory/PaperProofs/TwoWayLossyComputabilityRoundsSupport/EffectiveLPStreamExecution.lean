import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamVisit

/-! # Counted exact binary LP production from a single field machine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer

variable {R : Type} [DecidableEq R] [Fintype R]

structure FieldStep (solver : KhachiyanBinarySolver) (layout : VisitLayout R) (lp : EncodedRationalLP)
    (prepare : Routine (Alphabet solver R)) (output : ℕ → RegisterState R → RegisterState R)
    (retained : RegisterState R → Prop) (B W duration : ℕ) where
  zeroFits : BernsteinRatHeight 0 B
  run : ∀ i (_valid : i < lp.entries.length) (s : RegisterState R),
    CounterAt layout lp.entries.length i s → BankFits B s → retained s →
    prepare.Runs (memory solver s) (memory solver (output i s)) duration
  values : ∀ i (valid : i < lp.entries.length) (s : RegisterState R),
    CounterAt layout lp.entries.length i s → BankFits B s → retained s →
    (output i s).bank layout.field = lp.entries[i] ∧
      CounterAt layout lp.entries.length i (output i s) ∧ BankFits W (output i s)
  restore : ∀ i (_valid : i < lp.entries.length) (s : RegisterState R),
    CounterAt layout lp.entries.length i s → BankFits B s → retained s →
    (∀ r ∉ layout.scratch, BernsteinRatHeight ((sequenceResult (advance layout) (output i s)).bank r) B) ∧
      retained (visitResult layout (output i s))

def afterFields (layout : VisitLayout R) (output : ℕ → RegisterState R → RegisterState R)
    (initial : RegisterState R) : ℕ → RegisterState R
  | 0 => initial
  | i + 1 => visitResult layout (output i (afterFields layout output initial i))

def matrixRoutine (solver : KhachiyanBinarySolver) (layout : VisitLayout R)
    (prepare : Routine (Alphabet solver R)) : Routine (StreamAlphabet solver R) :=
  fieldLoop solver (visitRoutine solver layout prepare) layout.remaining

structure MatrixExecution (solver : KhachiyanBinarySolver) (layout : VisitLayout R) (lp : EncodedRationalLP)
    (prepare : Routine (Alphabet solver R)) (output : ℕ → RegisterState R → RegisterState R)
    (initial : RegisterState R) (retained : RegisterState R → Prop) (B W duration : ℕ) where
  run : (matrixRoutine solver layout prepare).Runs (store solver initial (LPStreamAppend.headerBuffer lp))
    (store solver (afterFields layout output initial lp.entries.length) (LPStreamAppend.finishedBuffer lp))
    (lp.entries.length * (2 + visitTime solver layout duration W) + 2)
  finalFits : BankFits B (afterFields layout output initial lp.entries.length)
  finalCounter : CounterAt layout lp.entries.length lp.entries.length
    (afterFields layout output initial lp.entries.length)
  finalRetained : retained (afterFields layout output initial lp.entries.length)

/-- All fields use one fixed program. The invariant restores a common width
after every visit, so the field count multiplies a uniform transition bound. -/
def matrixInTime (solver : KhachiyanBinarySolver) (layout : VisitLayout R) (lp : EncodedRationalLP)
    (prepare : Routine (Alphabet solver R)) (output : ℕ → RegisterState R → RegisterState R)
    (initial : RegisterState R) (retained : RegisterState R → Prop) {B W duration : ℕ}
    (client : FieldStep solver layout lp prepare output retained B W duration)
    (counts : CounterAt layout lp.entries.length 0 initial) (bankFits : BankFits B initial)
    (hRetained : retained initial) :
    MatrixExecution solver layout lp prepare output initial retained B W duration := by
  let state := afterFields layout output initial
  have visited (i : ℕ) (valid : i < lp.entries.length)
      (hCount : CounterAt layout lp.entries.length i (state i)) (hFit : BankFits B (state i))
      (hKeep : retained (state i)) :=
    let facts := client.values i valid (state i) hCount hFit hKeep
    visitInTime solver layout prepare (state i) (output i (state i)) (prefixBuffer lp i)
      (client.run i valid (state i) hCount hFit hKeep) facts.2.2 facts.1 facts.2.1 valid client.zeroFits
      (client.restore i valid (state i) hCount hFit hKeep).1
  have each (i : ℕ) (leSize : i ≤ lp.entries.length) :
      CounterAt layout lp.entries.length i (state i) ∧ BankFits B (state i) ∧ retained (state i) := by
    induction i with
    | zero => exact ⟨counts, bankFits, hRetained⟩
    | succ i ih =>
      have valid : i < lp.entries.length := by omega
      obtain ⟨hCount, hFit, hKeep⟩ := ih (by omega)
      have step := visited i valid hCount hFit hKeep
      exact ⟨step.counter, step.fits, (client.restore i valid (state i) hCount hFit hKeep).2⟩
  have steps (i : ℕ) (valid : i < lp.entries.length) : (visitRoutine solver layout prepare).Runs
      (store solver (state i) (prefixBuffer lp i))
      (store solver (state (i + 1)) ((encodeRational lp.entries[i]).reverse ++ prefixBuffer lp i))
      (visitTime solver layout duration W) := by
    obtain ⟨hCount, hFit, hKeep⟩ := each i (Nat.le_of_lt valid)
    exact (visited i valid hCount hFit hKeep).run
  have run := fieldLoopInTime solver lp (visitRoutine solver layout prepare) layout.remaining state
    (fun _ => visitTime solver layout duration W) (visitTime solver layout duration W)
    (fun i hi => (each i hi).1.remaining) steps (fun _ _ => le_rfl)
  have endState := each lp.entries.length le_rfl
  exact ⟨run, endState.2.1, endState.1, endState.2.2⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer
