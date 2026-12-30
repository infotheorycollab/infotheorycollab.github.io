import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPFieldProducer
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamAssembly
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveCountedRationalLoop

/-! # Run a single field producer over the exact contents of a serialized LP -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer

variable {R : Type} [DecidableEq R]

def prefixBuffer (lp : EncodedRationalLP) (count : ℕ) : List Bool :=
  (lp.entries.take count).foldl (fun out q => (encodeRational q).reverse ++ out) (LPStreamAppend.headerBuffer lp)

theorem prefixBuffer_succ (lp : EncodedRationalLP) {i : ℕ} (valid : i < lp.entries.length) :
    prefixBuffer lp (i + 1) = (encodeRational lp.entries[i]).reverse ++ prefixBuffer lp i := by
  rw [prefixBuffer, List.take_succ_eq_append_getElem valid, List.foldl_append]
  rfl

def fieldLoop (solver : KhachiyanBinarySolver) (body : Routine (StreamAlphabet solver R)) (counter : R) :
    Routine (StreamAlphabet solver R) :=
  CountedLoop.routine body (.inl (slot counter)) (Equiv.refl Bool)

/-- The same physical field routine runs for the whole variable-size list.
The proof of one visit supplies the exact rational stored in the field register
and the new counter; the stream retains all prior coefficients. -/
def fieldLoopInTime (solver : KhachiyanBinarySolver) (lp : EncodedRationalLP)
    (body : Routine (StreamAlphabet solver R)) (counter : R) (state : ℕ → RegisterState R)
    (visitTime : ℕ → ℕ) (bound : ℕ)
    (counterValue : ∀ i ≤ lp.entries.length, (state i).bank counter = ((lp.entries.length - i : ℕ) : ℚ))
    (visit : ∀ i (hi : i < lp.entries.length), body.Runs
      (store solver (state i) (prefixBuffer lp i))
      (store solver (state (i + 1)) ((encodeRational lp.entries[i]).reverse ++ prefixBuffer lp i)) (visitTime i))
    (bounded : ∀ i < lp.entries.length, visitTime i ≤ bound) :
    (fieldLoop solver body counter).Runs (store solver (state 0) (LPStreamAppend.headerBuffer lp))
      (store solver (state lp.entries.length) (LPStreamAppend.finishedBuffer lp))
      (lp.entries.length * (2 + bound) + 2) := by
  let n := lp.entries.length
  let snapshots := fun i => store solver (state (n - i)) (prefixBuffer lp (n - i))
  let time := fun i => visitTime (n - (i + 1))
  have words (i : ℕ) (hi : i ≤ n) : snapshots i (.inl (slot counter)) = (encodeRational (i : ℚ)).map id := by
    change encodeRational ((state (n - i)).bank counter) = (encodeRational (i : ℚ)).map id
    rw [counterValue (n - i) (Nat.sub_le _ _), List.map_id]
    have count : n - (n - i) = i := by omega
    change encodeRational ((n - (n - i) : ℕ) : ℚ) = _
    rw [count]
  have transitions (i : ℕ) (hi : i < n) : body.Runs (snapshots (i + 1)) (snapshots i) (time i) := by
    have valid : n - (i + 1) < n := by omega
    have count : n - (i + 1) + 1 = n - i := by omega
    have run := visit (n - (i + 1)) valid
    rw [← prefixBuffer_succ lp valid, count] at run
    exact run
  have times (i : ℕ) (hi : i < n) : time i ≤ bound := bounded _ (by omega)
  have run := CountedLoop.inTime body (.inl (slot counter)) (Equiv.refl Bool) snapshots time n bound
    words transitions times
  have hEmpty : prefixBuffer lp 0 = LPStreamAppend.headerBuffer lp := rfl
  have hAll : prefixBuffer lp n = LPStreamAppend.finishedBuffer lp := by
    simp only [prefixBuffer, n, List.take_length, LPStreamAppend.finishedBuffer]
  simpa only [fieldLoop, snapshots, Nat.sub_self, Nat.sub_zero, hEmpty, hAll] using run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer
