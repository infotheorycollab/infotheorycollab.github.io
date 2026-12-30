import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldSelection
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldDecoderFrames
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPMatrixFieldFrame

/-! # Execute the Bernstein evaluator at the physical stream counter -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (dimension persistent flatWidth flatView output)
open BernsteinFields

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J : ℕ}

abbrev encoderReady (e : Bank k l ↪ R) (s : RegisterState R) (B : ℕ) : RegisterState R :=
  LPFieldDispatch.ready (dispatch e) (LPFlatField.result (flatView (core e)) s (flatWidth B))

noncomputable def encodeField (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l) (B H bits i : ℕ)
    (s : RegisterState R) : RegisterState R :=
  LPFieldDispatch.destination (dispatch e) ((n + 1) ^ dimension k l) i (flatWidth B)
    (fieldResult (n := n) (N := N) (J := J) e ix iy B H bits) s

noncomputable def encodeFieldInTime [Nonempty (Fin k)] [Nonempty (Fin l)]
    (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l)
    (hn : 2 ≤ n) (M ε : ℚ) (p : Fin k × Fin l → ℚ) (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ)
    (penalties : ℚ × ℚ) (s : RegisterState R) {i B H : ℕ}
    (inRange : i < (bernsteinComputedMatrix n N J hn M ε p dx dy penalties).toEncoded.entries.length)
    (fixed : FixedWords e s n N J B) (fit : BankFits B s) (ordinal : s.bank (persistent (core e) .ordinal) = (i : ℚ))
    (retained : RegisterState R → Prop) (ready : retained (encoderReady e s B))
    (inputs : SelectionInputs e ix iy retained M ε p dx dy penalties n N J B H) :
    let bits := binaryPrecision (ε / 64)
    let z := encodeField (n := n) (N := N) (J := J) e ix iy B H bits i s
    (prepare solver e ix iy).Runs (memory solver s) (memory solver z) (fieldTime solver e ix iy n B H bits) ×
      PLift (z.bank (output (core e)) = (bernsteinComputedMatrix n N J hn M ε p dx dy penalties).toEncoded.entries[i] ∧
        BankFits (fieldWidth solver e ix iy n B H bits) z) := by
  let lp := (bernsteinComputedMatrix n N J hn M ε p dx dy penalties).toEncoded
  let a := dispatch e
  have load := fixed.flatLoaded ordinal fit
  have literals (m : BernsteinRowContinuation.Mode) :
      (LPFlatField.result a.addressing s (flatWidth B)).bank (a.literal m) = (m.number : ℚ) := by
    cases m
    · exact (BernsteinFieldBank.flat_preserves_protected (core e) load (r := .persistent .zero) trivial).trans fixed.zero
    · exact (BernsteinFieldBank.flat_preserves_protected (core e) load (r := .persistent .one) trivial).trans fixed.one
    · exact (BernsteinFieldBank.flat_preserves_protected (core e) load (r := .persistent .two) trivial).trans fixed.two
    · exact (BernsteinFieldBank.flat_preserves_protected (core e) load (r := .persistent .three) trivial).trans fixed.three
  have layout : ∀ m c, a.guard m ≠ a.addressing.address c :=
    BernsteinFieldBank.dispatchGuard_ne_address (core e)
  let client := selector solver e ix iy hn retained M ε p dx dy penalties inputs
  have selects : client.result = fieldResult (n := n) (N := N) (J := J) e ix iy B H (binaryPrecision (ε / 64)) := by
    rfl
  have executed := LPFieldDispatch.inTime solver a lp _ _ _ (output (core e)) retained client s inRange load literals layout ready
  rw [selects] at executed
  exact executed

/-- The matrix loop reuses the same fixed evaluator and refreshes its scratch between visits. -/
noncomputable def matrixFieldProgram [Nonempty (Fin k)] [Nonempty (Fin l)]
    (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l)
    (hn : 2 ≤ n) (M ε : ℚ) (p : Fin k × Fin l → ℚ) (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ)
    (penalties : ℚ × ℚ) (parameters : R → Prop) (initial : R → ℚ) {B H : ℕ}
    (selectorReady : RegisterState R → Prop)
    (inputs : SelectionInputs e ix iy selectorReady M ε p dx dy penalties n N J B H)
    (fixed : ∀ s, LPFieldProducer.Retained (visit e) parameters initial s → FixedWords e s n N J B)
    (ready : ∀ (i : ℕ) s, s.bank (persistent (core e) .ordinal) = (i : ℚ) → BankFits B s →
      LPFieldProducer.Retained (visit e) parameters initial s → selectorReady (encoderReady e s B))
    (kept : ∀ r, parameters r → r ∉ (visit e).scratch ∧ r ≠ (visit e).ordinal ∧ r ≠ (visit e).remaining)
    (capacity : (bernsteinComputedMatrix n N J hn M ε p dx dy penalties).toEncoded.entries.length ≤ 2 ^ B)
    (zeroFits : BernsteinRatHeight 0 B)
    (frame : ∀ i, i < (bernsteinComputedMatrix n N J hn M ε p dx dy penalties).toEncoded.entries.length →
      ∀ s, LPFieldProducer.CounterAt (visit e) (bernsteinComputedMatrix n N J hn M ε p dx dy penalties).toEncoded.entries.length i s →
      BankFits B s → LPFieldProducer.Retained (visit e) parameters initial s →
      ∀ r ∉ (visit e).scratch, (encodeField (n := n) (N := N) (J := J) e ix iy B H
        (binaryPrecision (ε / 64)) i s).bank r = s.bank r) :
    let bits := binaryPrecision (ε / 64)
    LPFieldProducer.FieldStep solver (visit e) (bernsteinComputedMatrix n N J hn M ε p dx dy penalties).toEncoded
      (prepare solver e ix iy) (encodeField (n := n) (N := N) (J := J) e ix iy B H bits)
      (LPFieldProducer.Retained (visit e) parameters initial) B (fieldWidth solver e ix iy n B H bits)
      (fieldTime solver e ix iy n B H bits) := by
  let lp := (bernsteinComputedMatrix n N J hn M ε p dx dy penalties).toEncoded
  let bits := binaryPrecision (ε / 64)
  have step (i : ℕ) (valid : i < lp.entries.length) (s : RegisterState R)
      (count : LPFieldProducer.CounterAt (visit e) lp.entries.length i s)
      (fit : BankFits B s) (stable : LPFieldProducer.Retained (visit e) parameters initial s) :=
    encodeFieldInTime solver e ix iy hn M ε p dx dy penalties s valid (fixed s stable) fit
      count.ordinal selectorReady (ready i s count.ordinal fit stable) inputs
  exact LPFieldProducer.fieldStepOfFrame solver (visit e) lp (prepare solver e ix iy)
    (encodeField (n := n) (N := N) (J := J) e ix iy B H bits) parameters initial B
    (fieldWidth solver e ix iy n B H bits) (fieldTime solver e ix iy n B H bits) kept capacity zeroFits
    (fun i valid s count fit stable => (step i valid s count fit stable).1)
    (fun i valid s count fit stable => (step i valid s count fit stable).2.down) frame

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
