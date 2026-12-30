import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamExecution

/-! # Keep one invariant and bit height across all physical matrix fields -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer

variable {R : Type} [DecidableEq R] [Fintype R]

/-- The fixed parameter words survive the counter updates, and every scratch
word starts clear. The caller selects the parameter words relevant to its LP. -/
structure Retained (a : VisitLayout R) (parameters : R → Prop) (initial : R → ℚ)
    (s : RegisterState R) : Prop where
  fixed : ∀ r, parameters r → s.bank r = initial r
  clear : ∀ r ∈ a.scratch, s.bank r = 0

noncomputable def fieldStepOfFrame (solver : KhachiyanBinarySolver) (a : VisitLayout R)
    (lp : EncodedRationalLP) (compute : Routine (Alphabet solver R)) (result : ℕ → RegisterState R → RegisterState R)
    (parameters : R → Prop) (initial : R → ℚ) (B W duration : ℕ)
    (kept : ∀ r, parameters r → r ∉ a.scratch ∧ r ≠ a.ordinal ∧ r ≠ a.remaining)
    (height : lp.entries.length ≤ 2 ^ B) (zeroFits : BernsteinRatHeight 0 B)
    (run : ∀ i, i < lp.entries.length → ∀ s,
      CounterAt a lp.entries.length i s → BankFits B s → Retained a parameters initial s →
      compute.Runs (memory solver s) (memory solver (result i s)) duration)
    (field : ∀ i (valid : i < lp.entries.length) s,
      CounterAt a lp.entries.length i s → BankFits B s → Retained a parameters initial s →
      (result i s).bank a.field = lp.entries[i] ∧ BankFits W (result i s))
    (frame : ∀ i, i < lp.entries.length → ∀ s,
      CounterAt a lp.entries.length i s → BankFits B s → Retained a parameters initial s →
      ∀ r ∉ a.scratch, (result i s).bank r = s.bank r) :
    FieldStep solver a lp compute result (Retained a parameters initial) B W duration := by
  have counts (i : ℕ) (valid : i < lp.entries.length) (s : RegisterState R)
      (count : CounterAt a lp.entries.length i s) (fit : BankFits B s)
      (stable : Retained a parameters initial s) : CounterAt a lp.entries.length i (result i s) := by
    let same := frame i valid s count fit stable
    exact ⟨(same _ a.ordinal_kept).trans count.ordinal, (same _ a.remaining_kept).trans count.remaining,
      (same _ a.one_kept).trans count.one, (same _ a.zero_kept).trans count.zero⟩
  refine ⟨zeroFits, run, ?_, ?_⟩
  · intro i valid s count fit stable
    have h := field i valid s count fit stable
    exact ⟨h.1, counts i valid s count fit stable, h.2⟩
  · intro i valid s count fit stable
    let z := result i s
    let next := sequenceResult (advance a) z
    have before := counts i valid s count fit stable
    have after := advance_counter a z valid before
    refine ⟨?_, ?_⟩
    · intro r hr
      change BernsteinRatHeight (next.bank r) B
      by_cases ordinal : r = a.ordinal
      · rw [ordinal, after.ordinal]
        exact BernsteinRatHeight.natCast ((Nat.succ_le_of_lt valid).trans height)
      by_cases remaining : r = a.remaining
      · rw [remaining, after.remaining]
        exact BernsteinRatHeight.natCast ((Nat.sub_le _ _).trans height)
      rw [advance_other a z r ordinal remaining, frame i valid s count fit stable r hr]
      exact fit.values r
    · constructor
      · intro r h
        obtain ⟨outside, notOrdinal, notRemaining⟩ := kept r h
        exact (visitResult_keeps a z before.zero r outside notOrdinal notRemaining).trans
          ((frame i valid s count fit stable r outside).trans (stable.fixed r h))
      · intro r hr
        change (sequenceResult (RegisterReset.code a.zero a.scratch) next).bank r = 0
        rw [(RegisterReset.output a.zero a.scratch next after.zero).1, if_pos hr]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer
