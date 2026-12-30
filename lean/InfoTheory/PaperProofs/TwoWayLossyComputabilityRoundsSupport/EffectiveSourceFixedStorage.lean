import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceFieldExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceFieldDistribution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTransducerComposition

/-! # Dedicated source registers at fixed alphabet sizes -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceFixedStorage

open StateTransition Turing

/-- Two alphabet dimensions and three binary words for each rational value. -/
def fieldCount (k l : ℕ) : ℕ := 2 + 3 * (k * l + k * k + l * l + 3)

/-- Canonical binary sign, absolute numerator, and denominator words. -/
def rationalWords (q : ℚ) : List (List Bool) :=
  [[decide (q.num < 0)], Computability.encodeNat q.num.natAbs, Computability.encodeNat q.den]

/-- Dedicated words in input order. Each table uses the same mixed-radix
ordering as the rational source encoding. -/
def sourceWords (I : RationalTwoWayInput) : List (List Bool) :=
  [Computability.encodeNat I.k, Computability.encodeNat I.l] ++
    (ArithmeticWork.sourcePayload I).flatMap rationalWords

private theorem payloadWords_length (qs : List ℚ) :
    (qs.flatMap rationalWords).length = 3 * qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.flatMap_cons, List.length_append, rationalWords, List.length_cons,
      List.length_nil, Nat.zero_add, ih]
    omega

@[simp] theorem sourceWords_length (I : RationalTwoWayInput) :
    (sourceWords I).length = fieldCount I.k I.l := by
  simp only [sourceWords, List.length_append, List.length_cons, List.length_nil,
    payloadWords_length, ArithmeticWork.sourcePayload_length, fieldCount]

private theorem frames_append (left right : List (List Bool)) :
    SourceFieldDistribution.frames (left ++ right) =
      SourceFieldDistribution.frames left ++ SourceFieldDistribution.frames right :=
  List.flatMap_append

private theorem frames_rational (q : ℚ) :
    SourceFieldDistribution.frames (rationalWords q) = SourceFieldMachine.rationalFields q := by
  simp only [SourceFieldDistribution.frames, rationalWords, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  exact (List.append_assoc _ _ _).symm

private theorem frames_payload (qs : List ℚ) :
    SourceFieldDistribution.frames (qs.flatMap rationalWords) = qs.flatMap SourceFieldMachine.rationalFields := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.flatMap_cons, frames_append, frames_rational, ih]

theorem sourceWords_frames (I : RationalTwoWayInput) :
    SourceFieldDistribution.frames (sourceWords I) = SourceFieldMachine.sourceFields I := by
  rw [sourceWords, frames_append, frames_payload, SourceFieldMachine.sourceFields]
  simp only [SourceFieldDistribution.frames, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

private theorem payloadWords_nth (qs : List ℚ) (i : ℕ) (hi : i < qs.length) (j : Fin 3) :
    ((qs.flatMap rationalWords)[3 * i + j.val]?) = (rationalWords qs[i])[j.val]? := by
  induction qs generalizing i with
  | nil => simp at hi
  | cons q qs ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      exact List.getElem?_append_left (by exact j.isLt)
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by change 3 ≤ 3 * (i + 1) + j.val; omega)]
      have hOffset : (3 * (i + 1) + j.val) - (rationalWords q).length = 3 * i + j.val := by
        change (3 * (i + 1) + j.val) - 3 = 3 * i + j.val
        omega
      rw [hOffset]
      exact ih i (by simpa using hi)

/-- The three slots for each source rational hold its sign, absolute numerator,
and denominator. -/
def rationalSlot (I : RationalTwoWayInput) (i : Fin (ArithmeticWork.sourcePayload I).length)
    (j : Fin 3) : Fin (fieldCount I.k I.l) :=
  ⟨2 + 3 * i.val + j.val, by
    have hi : i.val < I.k * I.l + I.k * I.k + I.l * I.l + 3 := by
      simpa only [ArithmeticWork.sourcePayload_length] using i.isLt
    have hj := j.isLt
    unfold fieldCount
    omega⟩

theorem sourceWords_rational_slot (I : RationalTwoWayInput)
    (i : Fin (ArithmeticWork.sourcePayload I).length) (j : Fin 3) :
    (sourceWords I)[(rationalSlot I i j).val]? =
      (rationalWords (ArithmeticWork.sourcePayload I)[i.val])[j.val]? := by
  unfold sourceWords rationalSlot
  rw [List.getElem?_append_right (by change 2 ≤ 2 + 3 * i.val + j.val; omega)]
  have hOffset : (2 + 3 * i.val + j.val) -
      ([Computability.encodeNat I.k, Computability.encodeNat I.l] : List (List Bool)).length =
        3 * i.val + j.val := by change 2 + 3 * i.val + j.val - 2 = _; omega
  rw [hOffset]
  exact payloadWords_nth _ _ i.isLt j

/-- The exact binary contents of each dedicated stack. -/
def slotWord (I : RationalTwoWayInput) (i : Fin (fieldCount I.k I.l)) : List Bool :=
  (sourceWords I)[i.val]'(by simpa using i.isLt)

@[simp] theorem slotWords_list (I : RationalTwoWayInput) :
    List.ofFn (slotWord I) = sourceWords I := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  rw [List.getElem_ofFn]
  rfl

/-- The fixed-alphabet distributor installs the framed words on their own
stacks in exactly the original source ordering. -/
def installFromFramesInTime (I : RationalTwoWayInput) :
    EvalsToInTime (SourceFieldDistribution.machine (fieldCount I.k I.l)).step
      (initList (SourceFieldDistribution.machine (fieldCount I.k I.l)) (SourceFieldMachine.sourceFields I))
      (some (SourceFieldDistribution.installed (slotWord I)))
      (2 * (SourceFieldMachine.sourceFields I).length + 1) := by
  simpa only [slotWords_list, sourceWords_frames] using SourceFieldDistribution.installInTime (slotWord I)


/-- The fixed-alphabet reader consumes the original Bool source and leaves one
little-endian word on each dedicated tape. -/
def machine (k l : ℕ) : FinTM2 :=
  (TimedTransducer.compose SourceFieldMachine.auxiliary
    (SourceFieldDistribution.auxiliary (fieldCount k l))).tm

def installed (I : RationalTwoWayInput) : (machine I.k I.l).Cfg :=
  TimedTransducer.composeFinalConfig SourceFieldMachine.auxiliary
    (SourceFieldDistribution.auxiliary (fieldCount I.k I.l))
    (SourceFieldDistribution.installed (slotWord I))

@[simp] theorem installed_slot (I : RationalTwoWayInput) (j : Fin (fieldCount I.k I.l)) :
    (installed I).stk (.inr (.inl (.inl j))) = slotWord I j := rfl

/-- The installed slot contains the canonical word of its table entry or
scalar input. -/
theorem installed_rational_slot (I : RationalTwoWayInput)
    (i : Fin (ArithmeticWork.sourcePayload I).length) (j : Fin 3) :
    (installed I).stk (.inr (.inl (.inl (rationalSlot I i j)))) =
      (rationalWords (ArithmeticWork.sourcePayload I)[i.val])[j.val]'(by exact j.isLt) := by
  rw [installed_slot]
  have h := sourceWords_rational_slot I i j
  rw [List.getElem?_eq_getElem (by simpa using (rationalSlot I i j).isLt),
    List.getElem?_eq_getElem (by exact j.isLt)] at h
  exact Option.some.inj h

set_option maxHeartbeats 600000 in
/-- Read the original binary data and populate all dedicated stacks in linear
time, including both passes of the frame transfer between the finite machines. -/
def installSourceInTime (I : RationalTwoWayInput) :
    EvalsToInTime (machine I.k I.l).step (initList (machine I.k I.l) I.binaryEncoding)
      (some (installed I)) (13 * I.binaryEncoding.length + 7) := by
  let a := SourceFieldMachine.auxiliary
  let b := SourceFieldDistribution.auxiliary (fieldCount I.k I.l)
  let framed := SourceFieldMachine.sourceFields I
  have hInput : I.binaryEncoding.map a.inputAlphabet.symm = I.binaryEncoding := by
    change I.binaryEncoding.map id = I.binaryEncoding
    exact List.map_id _
  have hFramedA : framed.map a.outputAlphabet.symm = framed := by
    change framed.map id = framed
    exact List.map_id _
  have hFramedB : framed.map b.inputAlphabet.symm = framed := by
    change framed.map id = framed
    exact List.map_id _
  have hA : TimedTransducer.RunsInTime a I.binaryEncoding framed (5 * I.binaryEncoding.length + 4) := by
    unfold TimedTransducer.RunsInTime
    rw [hInput, hFramedA]
    exact SourceFieldMachine.outputsInTime I
  have hB : EvalsToInTime b.tm.step (initList b.tm (framed.map b.inputAlphabet.symm))
      (some (SourceFieldDistribution.installed (slotWord I))) (2 * framed.length + 1) := by
    rw [hFramedB]
    exact installFromFramesInTime I
  have run := TimedTransducer.composeIntoInTime a b I.binaryEncoding framed _ hA hB
  have hFramed : framed.length ≤ 2 * I.binaryEncoding.length := SourceFieldMachine.sourceFields_length_le I
  have hTime : 5 * I.binaryEncoding.length + 4 + (2 * framed.length + 1) + 2 * framed.length + 2 ≤
      13 * I.binaryEncoding.length + 7 := by omega
  change EvalsToInTime (TimedTransducer.compose a b).tm.step
    (initList (TimedTransducer.compose a b).tm I.binaryEncoding)
    (some (TimedTransducer.composeFinalConfig a b (SourceFieldDistribution.installed (slotWord I)))) _
  have hInit : initList (TimedTransducer.compose a b).tm (I.binaryEncoding.map a.inputAlphabet.symm) =
      initList (TimedTransducer.compose a b).tm I.binaryEncoding :=
    congrArg (initList (TimedTransducer.compose a b).tm) hInput
  exact hInit ▸ TimedTransducer.enlargeTime run hTime

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceFixedStorage
