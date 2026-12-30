import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceFieldMachine
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryCodecWork

/-! # Timed field extraction on the actual rational input encoding -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceFieldMachine

open StateTransition Turing

private def wordFrame (word : List Bool) : List (Option Bool) := word.map some ++ [none]

/-- A sign field, then the absolute numerator and denominator in little-endian
binary. The output retains both magnitude field boundaries. -/
def rationalFields (q : ℚ) : List (Option Bool) :=
  wordFrame [decide (q.num < 0)] ++ wordFrame (Computability.encodeNat q.num.natAbs) ++
    wordFrame (Computability.encodeNat q.den)

/-- The two alphabet dimensions followed by the original probability table,
two distortion tables, two scalar inputs and tolerance in codec order. -/
def sourceFields (I : RationalTwoWayInput) : List (Option Bool) :=
  wordFrame (Computability.encodeNat I.k) ++ wordFrame (Computability.encodeNat I.l) ++
    (ArithmeticWork.sourcePayload I).flatMap rationalFields

private def chain {a b c : machine.Cfg} {m n : ℕ}
    (left : EvalsToInTime machine.step a (some b) m)
    (right : EvalsToInTime machine.step b (some c) n) :
    EvalsToInTime machine.step a (some c) (m + n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans machine.step m n a b (some c) left right

private def one {a b : machine.Cfg} (h : machine.step a = some b) :
    EvalsToInTime machine.step a (some b) 1 := ⟨⟨1, h⟩, le_rfl⟩

private theorem encodedNat_length (n : ℕ) :
    (encodeSizedNat n).length = 2 * (Computability.encodeNat n).length + 1 := by
  simp only [encodeSizedNat, List.length_append, List.length_replicate, List.length_singleton]
  omega

private theorem rationalFields_length_le (q : ℚ) :
    (rationalFields q).length ≤ 2 * (encodeRational q).length := by
  simp only [rationalFields, wordFrame, List.length_append, List.length_map, List.length_singleton,
    encodeRational, List.length_cons, List.length_nil, encodedNat_length]
  omega

private def readNat (f : Field) (n : ℕ) (tail : List Bool) (r o : List (Option Bool)) :
    EvalsToInTime machine.step (config (some (.prefix f)) (encodeSizedNat n ++ tail) [] r o)
      (some (config (some (afterField f)) tail [] (none :: ((Computability.encodeNat n).map some).reverse ++ r) o))
      (2 * ((Computability.encodeNat n).length + 1)) := by
  simpa only [encodeSizedNat] using readWord f (Computability.encodeNat n) tail r o

/-- Consume one encoded rational in sign phase, preserving the source suffix
and appending the three exact fields to the reversed output buffer. -/
def readRationalInTime (q : ℚ) (tail : List Bool) (r o : List (Option Bool)) :
    EvalsToInTime machine.step (config (some .sign) (encodeRational q ++ tail) [] r o)
      (some (config (some .sign) tail [] ((rationalFields q).reverse ++ r) o))
      ((encodeRational q).length + 2) := by
  let s := decide (q.num < 0)
  let u := Computability.encodeNat q.num.natAbs
  let v := Computability.encodeNat q.den
  have first := one (step_sign_bit s (encodeSizedNat q.num.natAbs ++ encodeSizedNat q.den ++ tail) r o)
  have second := readNat .numerator q.num.natAbs (encodeSizedNat q.den ++ tail) (none :: some s :: r) o
  have third := readNat .denominator q.den tail (none :: (u.map some).reverse ++ none :: some s :: r) o
  simp only [List.append_assoc] at first
  simp only [afterField] at second third
  have run := chain (chain first second) third
  have htime :
      1 + 2 * (u.length + 1) + 2 * (v.length + 1) = (encodeRational q).length + 2 := by
    simp only [encodeRational, List.length_cons, List.length_append, encodedNat_length, u, v]
    omega
  rw [htime] at run
  simpa only [s, u, v, encodeRational, encodeSizedNat, rationalFields, wordFrame, afterField,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_singleton, List.map_cons, List.map_nil, List.append_nil,
    List.cons_append, List.singleton_append, List.append_assoc, List.nil_append] using run

private def readRationals (qs : List ℚ) (tail : List Bool) (r o : List (Option Bool)) :
    EvalsToInTime machine.step
      (config (some .sign) (qs.flatMap encodeRational ++ tail) [] r o)
      (some (config (some .sign) tail [] ((qs.flatMap rationalFields).reverse ++ r) o))
      ((qs.flatMap encodeRational).length + 2 * qs.length) := by
  induction qs generalizing r with
  | nil => exact ⟨⟨0, rfl⟩, by simp⟩
  | cons q qs ih =>
    have htime : (encodeRational q).length + 2 + ((qs.flatMap encodeRational).length + 2 * qs.length) =
        (((q :: qs).flatMap encodeRational).length + 2 * (q :: qs).length) := by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
    have run := chain (readRationalInTime q (qs.flatMap encodeRational ++ tail) r o)
      (ih ((rationalFields q).reverse ++ r))
    rw [htime] at run
    simpa only [List.flatMap_cons, List.append_assoc, List.reverse_append] using run

private def readSourceFields (I : RationalTwoWayInput) :
    EvalsToInTime machine.step (initList machine I.binaryEncoding)
      (some (config (some .sign) [] [] (sourceFields I).reverse []))
      (I.binaryEncoding.length + 2 * (ArithmeticWork.sourcePayload I).length + 2) := by
  let k := Computability.encodeNat I.k
  let l := Computability.encodeNat I.l
  let qs := ArithmeticWork.sourcePayload I
  let body := qs.flatMap encodeRational
  have first := readNat .firstSize I.k (encodeSizedNat I.l ++ body) [] []
  have second := readNat .secondSize I.l body (none :: (k.map some).reverse) []
  have rest := readRationals qs [] (none :: (l.map some).reverse ++ none :: (k.map some).reverse) []
  simp only [afterField, List.append_nil] at first second rest
  have run := chain (chain first second) rest
  have htime :
      2 * (k.length + 1) + 2 * (l.length + 1) + (body.length + 2 * qs.length) =
        I.binaryEncoding.length + 2 * qs.length + 2 := by
    rw [ArithmeticWork.binaryEncoding_fields]
    simp only [List.length_append, encodedNat_length, k, l, body, qs]
    omega
  rw [htime] at run
  simpa only [initial, sourceFields, wordFrame, afterField, ArithmeticWork.binaryEncoding_fields,
    encodeSizedNat, k, l, qs, body, List.append_nil, List.cons_append, List.singleton_append,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_singleton, List.append_assoc, List.nil_append] using run

private theorem rationals_fields_length (qs : List ℚ) :
    (qs.flatMap rationalFields).length ≤ 2 * (qs.flatMap encodeRational).length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.flatMap_cons, List.length_append, Nat.mul_add]
    exact Nat.add_le_add (rationalFields_length_le q) ih

private theorem rationals_payload_length (qs : List ℚ) :
    qs.length ≤ (qs.flatMap encodeRational).length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.length_cons, List.flatMap_cons, encodeRational, List.length_append] at *
    omega

theorem sourceFields_length_le (I : RationalTwoWayInput) :
    (sourceFields I).length ≤ 2 * I.binaryEncoding.length := by
  have h := rationals_fields_length (ArithmeticWork.sourcePayload I)
  simp only [sourceFields, wordFrame, List.length_append, List.length_map, List.length_singleton,
    ArithmeticWork.binaryEncoding_fields, encodedNat_length]
  omega

/-- The finite machine emits the exact framed source fields, starting directly
from the original input tape, in time linear in its binary length. -/
def outputsInTime (I : RationalTwoWayInput) :
    TM2OutputsInTime machine I.binaryEncoding (some (sourceFields I))
      (5 * I.binaryEncoding.length + 4) := by
  have run := chain (chain (readSourceFields I) (one (step_sign_end (sourceFields I).reverse [])))
    (emit (sourceFields I).reverse [])
  have hFields := sourceFields_length_le I
  have hCount : (ArithmeticWork.sourcePayload I).length ≤ I.binaryEncoding.length := by
    rw [ArithmeticWork.binaryEncoding_fields]
    exact (rationals_payload_length _).trans (by simp only [List.length_append]; omega)
  change EvalsToInTime machine.step (initList machine I.binaryEncoding)
    (some (haltList machine (sourceFields I))) _
  rw [final]
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at run
  exact ⟨run.toEvalsTo, run.steps_le_m.trans (by omega)⟩


/-- Enter the same reader at a rational sign, without the two dimension headers. -/
def rationalMachine : FinTM2 := { machine with main := .sign }

def rationalAuxiliary : TM2ComputableAux Bool (Option Bool) where
  tm := rationalMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

private theorem rationalInitial (bits : List Bool) :
    initList rationalMachine bits = config (some .sign) bits [] [] [] := by
  unfold initList rationalMachine config
  congr 1
  funext k
  change Track at k
  cases k <;> rfl

/-- Standalone timed extraction of the canonical sign, numerator, and
denominator words from one encoded rational. -/
def rationalOutputsInTime (q : ℚ) :
    TM2OutputsInTime rationalMachine (encodeRational q) (some (rationalFields q))
      (3 * (encodeRational q).length + 4) := by
  have parse := readRationalInTime q [] [] []
  simp only [List.append_nil] at parse
  have run := chain (chain parse (one (step_sign_end (rationalFields q).reverse [])))
    (emit (rationalFields q).reverse [])
  change EvalsToInTime machine.step (initList rationalMachine (encodeRational q))
    (some (haltList machine (rationalFields q))) _
  rw [rationalInitial, final]
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at run
  have hFields := rationalFields_length_le q
  exact ⟨run.toEvalsTo, run.steps_le_m.trans (by omega)⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceFieldMachine
