import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRatePenaltyAxis

/-! # Initialize both positive dual axes and the controller counter -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RatePenaltyAxes

open RationalRegisters
open DyadicRounding (ins next_eq)
open RatePenaltyProducer (Grid GridFits Registers Outer)

variable {R : Type} [DecidableEq R] [Fintype R]

def loadCounterCode (a : Field ↪ R) : List (Instruction R) :=
  [ins a .add (.inl (.inl (.count false))) (.inl (.inl .zero)) (.inl (.inr (.remaining false)))]

def afterAxes (a : Field ↪ R) (s : RegisterState R) : RegisterState R :=
  axisResult a true (axisResult a false s)

def result (a : Field ↪ R) (s : RegisterState R) : RegisterState R :=
  sequenceResult (loadCounterCode a) (afterAxes a s)

def bothHeight (B S : ℕ) : ℕ := axisHeight (axisHeight B S) S

def resultHeight (B S : ℕ) : ℕ := listHeight 1 (bothHeight B S)

/-- The exact loaded state of the dual-grid controller, with the source metadata retained. -/
structure Ready (a : Field ↪ R) (s : RegisterState R) (I : RationalTwoWayInput) (B : ℕ) : Prop where
  inputs : Inputs a s I
  fits : BankFits B s
  gridFits : GridFits (Grid.forInput I) B
  controller : Outer (controllerFields a) s (Grid.forInput I) B 0

omit [Fintype R] in
private theorem keepCounterLoad (a : Field ↪ R) (s : RegisterState R) (f : Field)
    (h : f ≠ .inl (.inr (.remaining false))) :
    (sequenceResult (loadCounterCode a) s).bank (a f) = s.bank (a f) := by
  apply RatePenaltyProducer.preserves
  intro i hi
  simp only [loadCounterCode, List.mem_singleton] at hi
  subst i
  exact a.injective.ne h

omit [Fintype R] in
private theorem result_values {a : Field ↪ R} {s : RegisterState R} {I : RationalTwoWayInput}
    (h : Inputs a s I) (hp : Positive I) (side : Bool) :
    (result a s).bank (controllerFields a (.inl (.count side))) = ((Grid.forInput I).count side : ℚ) ∧
      (result a s).bank (controllerFields a (.inl (.step side))) = (Grid.forInput I).step side := by
  let count := (.inl (.inl (.count side)) : Field)
  let step := (.inl (.inl (.step side)) : Field)
  have hc := keepCounterLoad a (afterAxes a s) count (by simp [count])
  have hs := keepCounterLoad a (afterAxes a s) step (by simp [step])
  have values :
      (afterAxes a s).bank (controllerFields a (.inl (.count side))) = ((Grid.forInput I).count side : ℚ) ∧
      (afterAxes a s).bank (controllerFields a (.inl (.step side))) = (Grid.forInput I).step side := by
    cases side with
    | false =>
      have hLeft := axis_values h hp false
      refine ⟨?_, ?_⟩
      · exact (axis_preserves a true (axisResult a false s) (controllerFields a (.inl (.count false)))
          (fun f hf he => (by decide : (.inl (.inl (.count false)) : Field) ∉ axisWrites true)
            ((a.injective he).symm ▸ hf))).trans hLeft.1
      · exact (axis_preserves a true (axisResult a false s) (controllerFields a (.inl (.step false)))
          (fun f hf he => (by decide : (.inl (.inl (.step false)) : Field) ∉ axisWrites true)
            ((a.injective he).symm ▸ hf))).trans hLeft.2
    | true => exact axis_values (axis_inputs h false) hp true
  exact ⟨hc.trans values.1, hs.trans values.2⟩

omit [Fintype R] in
theorem result_inputs {a : Field ↪ R} {s : RegisterState R} {I : RationalTwoWayInput}
    (h : Inputs a s I) : Inputs a (result a s) I := by
  have hBoth := axis_inputs (axis_inputs h false) true
  have keep (f : Input) : (result a s).bank (source a f) = (afterAxes a s).bank (source a f) :=
    keepCounterLoad a (afterAxes a s) (.inr (.inl f)) Sum.inr_ne_inl
  have hz := keepCounterLoad a (afterAxes a s) (.inl (.inl .zero)) (by decide)
  have ho := keepCounterLoad a (afterAxes a s) (.inl (.inl .one)) (by decide)
  exact ⟨(keep .cutoff).trans hBoth.cutoff, fun axis => (keep (.target axis)).trans (hBoth.targets axis),
    (keep .tolerance).trans hBoth.tolerance, (keep .distortion).trans hBoth.distortion,
    (keep .sixteen).trans hBoth.sixteen, hz.trans hBoth.zero, ho.trans hBoth.one⟩

omit [Fintype R] in
private theorem result_remaining {a : Field ↪ R} {s : RegisterState R} {I : RationalTwoWayInput}
    (h : Inputs a s I) (hp : Positive I) :
    (result a s).bank (controllerFields a (.inr (.remaining false))) = ((Grid.forInput I).count false : ℚ) := by
  have value := (result_values h hp false).1
  have hSame := keepCounterLoad a (afterAxes a s) (.inl (.inl (.count false))) (by decide)
  have hi : Inputs a (afterAxes a s) I := axis_inputs (axis_inputs h false) true
  have count : (afterAxes a s).bank (controllerFields a (.inl (.count false))) = ((Grid.forInput I).count false : ℚ) :=
    hSame.symm.trans value
  change ((afterAxes a s).next (ins a .add (.inl (.inl (.count false))) (.inl (.inl .zero))
    (.inl (.inr (.remaining false))))).bank (a (.inl (.inr (.remaining false)))) = _
  rw [next_eq]
  change (afterAxes a s).bank (controllerFields a (.inl (.count false))) +
    (afterAxes a s).bank (controllerFields a (.inl .zero)) = _
  rw [count, hi.zero, add_zero]

omit [Fintype R] in
theorem result_ready {a : Field ↪ R} {s : RegisterState R} {I : RationalTwoWayInput} {B S : ℕ}
    (h : Inputs a s I) (hp : Positive I) (bound : I.GridMeshBound S) (hw : BankFits B s) :
    Ready a (result a s) I (resultHeight B S) := by
  have hBoth := axis_fits (axis_inputs h false) hp bound (axis_fits h hp bound hw false) true
  have hFinal : BankFits (resultHeight B S) (result a s) :=
    (fixedList_bounds (loadCounterCode a) (afterAxes a s) hBoth).2
  have hInputs := result_inputs h
  have hValues := result_values h hp
  refine ⟨hInputs, hFinal, ⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro side
    have hb := hFinal.values (controllerFields a (.inl (.count side)))
    rw [(hValues side).1] at hb
    simpa using hb.1
  · intro side
    rw [← (hValues side).2]
    exact hFinal.values _
  · intro f
    cases f with
    | count axis => exact (hValues axis).1
    | step axis => exact (hValues axis).2
    | zero => exact hInputs.zero
    | one => exact hInputs.one
  · refine ⟨fun f => (hFinal.values _).mono ?_, fun side => (hFinal.held side).trans ?_⟩
    · unfold RatePenaltyProducer.width
      omega
    · unfold RatePenaltyProducer.width
      omega
  · simpa only [Nat.sub_zero] using result_remaining h hp

omit [Fintype R] in
theorem result_preservesOutside (a : Field ↪ R) (s : RegisterState R) (r : R) (hr : ∀ f, r ≠ a f) :
    (result a s).bank r = s.bank r := by
  unfold result
  rw [RatePenaltyProducer.preserves (loadCounterCode a) (afterAxes a s) r (by
    intro instr hi
    simp only [loadCounterCode, List.mem_singleton] at hi
    subst instr
    exact hr _)]
  exact (axis_preserves a true _ r (fun f _ => hr f)).trans (axis_preserves a false _ r (fun f _ => hr f))

def routine (solver : KhachiyanBinarySolver) (a : Field ↪ R) : Routine (Alphabet solver R) :=
  (axisRoutine solver a false).followedBy
    ((axisRoutine solver a true).followedBy (RationalRegisters.routine solver (loadCounterCode a)))

def budget (solver : KhachiyanBinarySolver) (B S : ℕ) : ℕ :=
  axisBudget solver B S + (axisBudget solver (axisHeight B S) S + (stepBudget solver (resultHeight B S) + 1))

/-- Execute two exact positive subdivision ceilings and load the next controller. -/
def inTime (solver : KhachiyanBinarySolver) (a : Field ↪ R) {s : RegisterState R}
    {I : RationalTwoWayInput} {B S : ℕ} (h : Inputs a s I) (hp : Positive I)
    (bound : I.GridMeshBound S) (hw : BankFits B s) :
    (routine solver a).Runs (memory solver s) (memory solver (result a s)) (budget solver B S) := by
  have hFirst := axisInTime solver a false h hp bound hw
  have hwFirst := axis_fits h hp bound hw false
  have hSecond := axisInTime solver a true (axis_inputs h false) hp bound hwFirst
  have hwBoth := axis_fits (axis_inputs h false) hp bound hwFirst true
  have hLoad := fixedListInTime solver (loadCounterCode a) (afterAxes a s) hwBoth
  have run := Routine.followedByInTime _ _ hFirst (Routine.followedByInTime _ _ hSecond hLoad)
  simpa only [routine, result, budget, resultHeight, bothHeight, loadCounterCode, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.one_mul] using run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RatePenaltyAxes
