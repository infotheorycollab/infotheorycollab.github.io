import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinVisitWidth

/-! # Prepare exact per-visit slope, tolerance, and numeric axis width -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (persistent)
open BernsteinFieldBank.Prefix (Inputs)
open BernsteinFields (readView)
open TimedTransducer

variable {k l B : ℕ}

private def scalarFields (k l : ℕ) : List (PhysicalBank k l) :=
  [visitInputFields k l .eight, visitInputFields k l .alphabetProduct]

private def scalarValue (k l : ℕ) (r : PhysicalBank k l) : ℚ :=
  if r = visitInputFields k l .eight then 8 else ((k * l : ℕ) : ℚ)

private theorem scalarFields_nodup (k l : ℕ) : (scalarFields k l).Nodup := by
  simp [scalarFields, (visitInputFields k l).injective.eq_iff]

private def scalarLoaded {k l : ℕ} (s : RegisterState (PhysicalBank k l)) :=
  LoadedBernsteinLiterals.initialized (scalarValue k l) (scalarFields k l) s

private def scalarCopied {k l : ℕ} (s : RegisterState (PhysicalBank k l)) :=
  replaceRegister (scalarLoaded s) (visitInputFields k l .epsilon) (visitInputFields k l .tolerance)

private theorem toleranceSeparate (k l : ℕ) :
    visitInputFields k l .epsilon ≠ visitInputFields k l .tolerance :=
  (visitInputFields k l).injective.ne (by decide : RateEnvelopeInput.Field.epsilon ≠ .tolerance)

private def axisSumCode (k l : ℕ) : List (Instruction (PhysicalBank k l)) :=
  [⟨.add, .inr (.inr (.inr 4)), .inr (.inr (.inr 5)), (physicalHeight k l).arithmetic .right⟩]

def visitScalarsState {k l : ℕ} (s : RegisterState (PhysicalBank k l)) : RegisterState (PhysicalBank k l) :=
  sequenceResult (axisSumCode k l) (sequenceResult (visitInputCode k l) (scalarCopied s))

noncomputable def visitScalarsRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (Alphabet solver (PhysicalBank k l)) :=
  (LoadedBernsteinLiterals.routine solver (scalarValue k l) (scalarFields k l)).followedBy
    ((copyRoutine (registerCopyLayout solver (visitInputFields k l .epsilon) (visitInputFields k l .tolerance)
      (toleranceSeparate k l))).followedBy
      ((routine solver (visitInputCode k l)).followedBy (routine solver (axisSumCode k l))))

def visitScalarsTime (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ :=
  LoadedBernsteinLiterals.budget 2 B + ((3 * (4 * B + 7) + 3) +
    (RateEnvelopeInput.time solver B + (stepBudget solver (listHeight 1 (RateEnvelopeInput.width B)) + 1)))

/-- All operations implementing the six scalar equations and axis sum are
counted from incoming bit heights. The final state has an eight-step width. -/
noncomputable def visitScalarsInTime (solver : KhachiyanBinarySolver) (s : RegisterState (PhysicalBank k l))
    (fit : BankFits B s) (hK : k * l ≤ B) (h8 : 3 ≤ B) :
    (visitScalarsRoutine solver k l).Runs (memory solver s) (memory solver (visitScalarsState s))
      (visitScalarsTime solver B) × PLift (BankFits (listHeight 1 (RateEnvelopeInput.width B)) (visitScalarsState s)) := by
  let a := visitInputFields k l
  let t := scalarLoaded s
  let u := scalarCopied s
  let m := sequenceResult (visitInputCode k l) u
  have hLiteral : ∀ r ∈ scalarFields k l, BernsteinRatHeight (scalarValue k l r) B := by
    intro r _
    unfold scalarValue
    split
    · exact (BernsteinRatHeight.natCast (n := 8) (B := 3) (by decide)).mono h8
    · exact BernsteinRatHeight.natCast (hK.trans Nat.lt_two_pow_self.le)
  have tFit : BankFits B t := LoadedBernsteinLiterals.initialized_fits fit le_rfl hLiteral
  have first := LoadedBernsteinLiterals.inTime solver (scalarValue k l) (scalarFields k l) s fit
    (scalarFields_nodup k l)
  have copied := registerCopyInTime solver (toleranceSeparate k l) t
  have width (r : PhysicalBank k l) : (encodeRational (t.bank r)).length ≤ 4 * B + 7 := by
    simpa only [encodeRational_length, bernsteinRatBitLength] using (tFit.values r).bitLength_le
  have copyBound : (encodeRational (t.bank (a .tolerance))).length +
      2 * (encodeRational (t.bank (a .epsilon))).length + 3 ≤ 3 * (4 * B + 7) + 3 := by
    have h₁ := width (a .tolerance)
    have h₂ := width (a .epsilon)
    omega
  have uFit : BankFits B u := by
    refine ⟨?_, tFit.held⟩
    intro r
    change BernsteinRatHeight (Function.update t.bank (a .tolerance) (t.bank (a .epsilon)) r) B
    by_cases hr : r = a .tolerance
    · subst r
      rw [Function.update_self]
      exact tFit.values (a .epsilon)
    · rw [Function.update_of_ne hr]
      exact tFit.values r
  have mFit : BankFits (RateEnvelopeInput.width B) m := by
    simpa [m, RateEnvelopeInput.width, visitInputCode] using (fixedList_bounds (visitInputCode k l) u uFit).2
  have third := fixedListInTime solver (visitInputCode k l) u uFit
  have final := fixedListInTime solver (axisSumCode k l) m mFit
  have run := Routine.followedByInTime _ _ first
    (Routine.followedByInTime _ _ (enlargeTime copied copyBound) (Routine.followedByInTime _ _ third final))
  refine ⟨?_, ⟨?_⟩⟩
  · simpa [visitScalarsRoutine, visitScalarsState, visitScalarsTime, RateEnvelopeInput.time, RateEnvelopeInput.width,
      scalarFields, visitInputCode, axisSumCode, t, u, m, a] using run
  · simpa [visitScalarsState, m, axisSumCode] using (fixedList_bounds (axisSumCode k l) m mFit).2

private theorem scalarCopied_other (s : RegisterState (PhysicalBank k l)) {r : PhysicalBank k l}
    (notEight : r ≠ visitInputFields k l .eight)
    (notProduct : r ≠ visitInputFields k l .alphabetProduct)
    (notTolerance : r ≠ visitInputFields k l .tolerance) :
    (scalarCopied s).bank r = s.bank r := by
  refine (Function.update_of_ne notTolerance _ _).trans ?_
  apply LoadedBernsteinLiterals.initialized_other
  simp [scalarFields, notEight, notProduct]

private theorem scalarCopied_input (I : RationalTwoWayInput) (p : ℚ × ℚ) (s : RegisterState (PhysicalBank I.k I.l))
    (cutoff : s.bank (visitInputFields I.k I.l .cutoff) = I.penaltyCutoff)
    (distortion : s.bank (visitInputFields I.k I.l .distortion) = I.Dmax)
    (penalty₁ : s.bank (visitInputFields I.k I.l .penalty₁) = p.1)
    (penalty₂ : s.bank (visitInputFields I.k I.l .penalty₂) = p.2)
    (tolerance : s.bank (visitInputFields I.k I.l .epsilon) = I.tolerance) :
    RateEnvelopeInput.Inputs I p (readView (visitInputFields I.k I.l) (scalarCopied s)) := by
  let e := visitInputFields I.k I.l
  have keep (r : RateEnvelopeInput.Field) (h₈ : r ≠ .eight) (hK : r ≠ .alphabetProduct)
      (hγ : r ≠ .tolerance) : (scalarCopied s).bank (e r) = s.bank (e r) :=
    scalarCopied_other s (e.injective.ne h₈) (e.injective.ne hK) (e.injective.ne hγ)
  refine ⟨(keep .cutoff (by decide) (by decide) (by decide)).trans cutoff,
    (keep .distortion (by decide) (by decide) (by decide)).trans distortion,
    (keep .penalty₁ (by decide) (by decide) (by decide)).trans penalty₁,
    (keep .penalty₂ (by decide) (by decide) (by decide)).trans penalty₂, ?_, ?_, ?_⟩
  · change Function.update (scalarLoaded s).bank (e .tolerance)
      ((scalarLoaded s).bank (e .epsilon)) (e .tolerance) = _
    rw [Function.update_self]
    have outside : e .epsilon ∉ scalarFields I.k I.l := by
      change e .epsilon ∉ [e .eight, e .alphabetProduct]
      simp [e.injective.eq_iff]
    exact (LoadedBernsteinLiterals.initialized_other _ _ outside).trans tolerance
  · change Function.update (scalarLoaded s).bank (e .tolerance)
      ((scalarLoaded s).bank (e .epsilon)) (e .alphabetProduct) = _
    have installed : e .alphabetProduct ∈ scalarFields I.k I.l := by
      change e .alphabetProduct ∈ [e .eight, e .alphabetProduct]
      simp
    have separate := e.injective.ne (by decide : RateEnvelopeInput.Field.alphabetProduct ≠ .tolerance)
    have value : scalarValue I.k I.l (e .alphabetProduct) = ((I.k * I.l : ℕ) : ℚ) :=
      if_neg (e.injective.ne (by decide : RateEnvelopeInput.Field.alphabetProduct ≠ .eight))
    rw [Function.update_of_ne separate, scalarLoaded, LoadedBernsteinLiterals.initialized_at _ _ installed, value]
  · change Function.update (scalarLoaded s).bank (e .tolerance)
      ((scalarLoaded s).bank (e .epsilon)) (e .eight) = _
    have installed : e .eight ∈ scalarFields I.k I.l := by
      change e .eight ∈ [e .eight, e .alphabetProduct]
      simp
    have separate := e.injective.ne (by decide : RateEnvelopeInput.Field.eight ≠ .tolerance)
    have value : scalarValue I.k I.l (e .eight) = 8 := if_pos rfl
    rw [Function.update_of_ne separate, scalarLoaded, LoadedBernsteinLiterals.initialized_at _ _ installed, value]

private theorem envelope_keeps_external {r : PhysicalBank k l} (s : RegisterState (PhysicalBank k l))
    (outside : r ∉ Set.range (visitInputFields k l)) :
    (sequenceResult (visitInputCode k l) s).bank r = s.bank r := by
  apply BernsteinRowValidity.result_other
  intro i hi he
  obtain ⟨j, _, eq⟩ := List.mem_map.mp hi
  subst i
  exact outside ⟨j.destination, he.symm⟩

private theorem scalarResult_axisSum (s : RegisterState (PhysicalBank k l)) :
    (visitScalarsState s).bank ((physicalHeight k l).arithmetic .right) =
      s.bank (.inr (.inr (.inr 4))) + s.bank (.inr (.inr (.inr 5))) := by
  let e := visitInputFields k l
  have outside₄ : (.inr (.inr (.inr 4)) : PhysicalBank k l) ∉ Set.range e := by
    rintro ⟨j, eq⟩
    cases j <;> cases eq
  have outside₅ : (.inr (.inr (.inr 5)) : PhysicalBank k l) ∉ Set.range e := by
    rintro ⟨j, eq⟩
    cases j <;> cases eq
  have keep {r : PhysicalBank k l} (outside : r ∉ Set.range e) :
      (sequenceResult (visitInputCode k l) (scalarCopied s)).bank r = s.bank r :=
    (envelope_keeps_external _ outside).trans
      (scalarCopied_other s (fun h => outside ⟨_, h.symm⟩) (fun h => outside ⟨_, h.symm⟩) (fun h => outside ⟨_, h.symm⟩))
  let m := sequenceResult (visitInputCode k l) (scalarCopied s)
  have added : (sequenceResult (axisSumCode k l) m).bank ((physicalHeight k l).arithmetic .right) =
      m.bank (.inr (.inr (.inr 4))) + m.bank (.inr (.inr (.inr 5))) := by
    simp [axisSumCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval]
  exact added.trans (congrArg₂ (· + ·) (keep outside₄) (keep outside₅))

/-- Every word outside the private scalar slots, in particular the source
tables and measured input length, is unchanged. -/
theorem visitScalarsState_preserves (s : RegisterState (PhysicalBank k l)) {r : PhysicalBank k l}
    (outside : r ∉ Set.range (visitInputFields k l)) :
    (visitScalarsState s).bank r = s.bank r := by
  let m := sequenceResult (visitInputCode k l) (scalarCopied s)
  have notCount : r ≠ (physicalHeight k l).arithmetic .right := fun h => outside ⟨.distortion, h.symm⟩
  have keep : (visitScalarsState s).bank r = m.bank r := by
    change (sequenceResult (axisSumCode k l) m).bank r = _
    simp [axisSumCode, sequenceResult_bank, Instruction.execute, Function.update_of_ne notCount]
  exact keep.trans ((envelope_keeps_external _ outside).trans
    (scalarCopied_other s (fun h => outside ⟨_, h.symm⟩) (fun h => outside ⟨_, h.symm⟩) (fun h => outside ⟨_, h.symm⟩)))

/-- The prepared header and width operands use the exact current penalty,
distortion maximum, tolerance, and both axis counts. -/
theorem visitScalarsState_loaded (I : RationalTwoWayInput) (p : ℚ × ℚ) (s : RegisterState (PhysicalBank I.k I.l))
    (cutoff : s.bank (visitInputFields I.k I.l .cutoff) = I.penaltyCutoff)
    (distortion : s.bank (visitInputFields I.k I.l .distortion) = I.Dmax)
    (penalty₁ : s.bank (visitInputFields I.k I.l .penalty₁) = p.1)
    (penalty₂ : s.bank (visitInputFields I.k I.l .penalty₂) = p.2)
    (tolerance : s.bank (visitInputFields I.k I.l .epsilon) = I.tolerance)
    (count₁ : s.bank (.inr (.inr (.inr 4))) = ((RatePenaltyProducer.Grid.forInput I).count false : ℚ))
    (count₂ : s.bank (.inr (.inr (.inr 5))) = ((RatePenaltyProducer.Grid.forInput I).count true : ℚ)) :
    let t := visitScalarsState s
    Inputs (physicalPrefix I.k I.l) t (I.penaltySlope p) I.penaltyCutoff I.envelopeTolerance ∧
      t.bank ((physicalHeight I.k I.l).arithmetic .right) = (visitAxisCap I : ℚ) ∧
      t.bank (visitInputFields I.k I.l .penalty₁) = p.1 ∧ t.bank (visitInputFields I.k I.l .penalty₂) = p.2 := by
  intro t
  let m := sequenceResult (visitInputCode I.k I.l) (scalarCopied s)
  let a := visitInputFields I.k I.l
  have inputs := scalarCopied_input I p s cutoff distortion penalty₁ penalty₂ tolerance
  have keep (f : RateEnvelopeInput.Field) (h : f ≠ .distortion) : t.bank (a f) = m.bank (a f) := by
    have ne : a f ≠ (physicalHeight I.k I.l).arithmetic .right := a.injective.ne h
    change (sequenceResult (axisSumCode I.k I.l) m).bank (a f) = _
    simp [axisSumCode, sequenceResult_bank, Instruction.execute, Function.update_of_ne ne]
  have view (f : RateEnvelopeInput.Field) : m.bank (a f) =
      (RateEnvelopeInput.result (readView a (scalarCopied s))).bank f :=
    visitInputState_values I (scalarCopied s) f
  have retained := RateEnvelopeInput.result_inputs inputs
  refine ⟨⟨(keep .slope (by decide)).trans ((view _).trans (RateEnvelopeInput.result_slope inputs)),
    (keep .cutoff (by decide)).trans ((view _).trans retained.cutoff),
    (keep .epsilon (by decide)).trans ((view _).trans (RateEnvelopeInput.result_epsilon inputs))⟩, ?_,
    (keep .penalty₁ (by decide)).trans ((view _).trans retained.penalty₁),
    (keep .penalty₂ (by decide)).trans ((view _).trans retained.penalty₂)⟩
  change (visitScalarsState s).bank ((physicalHeight I.k I.l).arithmetic .right) = _
  rw [scalarResult_axisSum, count₁, count₂, visitAxisCap, Nat.cast_add]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
