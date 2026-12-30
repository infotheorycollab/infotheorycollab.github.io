import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCanonicalFrame
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRatePenaltyAxisInitialization

/-! # Reuse the canonical metadata registers in the two penalty-axis initializers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout

open RationalRegisters

local instance (solver : KhachiyanBinarySolver) : DecidableEq solver.machine.tm.K :=
  solver.machine.tm.kDecidableEq

instance rateParameterFintype : Fintype RatePenaltyProducer.Parameter :=
  ⟨{.count false, .count true, .step false, .step true, .zero, .one}, by
    rintro (a | a | _ | _)
    · cases a <;> simp
    · cases a <;> simp
    · simp
    · simp⟩

instance rateVariableFintype : Fintype RatePenaltyProducer.Variable :=
  ⟨{.remaining false, .remaining true, .index false, .index true, .point false, .point true}, by
    rintro (a | a | a) <;> cases a <;> simp⟩

instance axisWorkFintype : Fintype RatePenaltyAxes.Work :=
  ⟨{.cap, .residual, .candidate}, by intro f; cases f <;> simp⟩

abbrev AxisSpare := RatePenaltyProducer.Field ⊕ RatePenaltyAxes.Work
abbrev AxisBank (k l : ℕ) := Register k l ⊕ AxisSpare

instance axisBankDecidableEq (k l : ℕ) : DecidableEq (AxisBank k l) := by
  letI : DecidableEq (Register k l) := inferInstance
  letI : DecidableEq AxisSpare := inferInstance
  exact instDecidableEqSum

instance axisStackDecidableEq (solver : KhachiyanBinarySolver) (k l : ℕ) :
    DecidableEq (Stack solver (AxisBank k l)) := by
  letI : DecidableEq (ArithmeticStack solver) := inferInstance
  letI : DecidableEq (AxisBank k l) := axisBankDecidableEq k l
  letI : DecidableEq (AxisBank k l ⊕ Unit) := instDecidableEqSum
  exact instDecidableEqSum

variable {k l : ℕ}

/-- The same physical target, tolerance and distortion words are read in both axis runs. -/
def axisInputSlot : RatePenaltyAxes.Input → Register k l
  | .cutoff => cutoff
  | .target false => firstTarget
  | .target true => secondTarget
  | .tolerance => tolerance
  | .distortion => maximum
  | .sixteen => sixteen

private theorem axisInputSlot_injective : Function.Injective (axisInputSlot (k := k) (l := l)) := by
  rintro (a | b | c | d | e) (f | g | h | i | j) e'
  all_goals try cases b
  all_goals try cases g
  all_goals cases e'
  all_goals rfl

/-- The traversal and axis ceiling work use fresh, disjoint slots. -/
def axisFields : RatePenaltyAxes.Field ↪ AxisBank k l :=
  ⟨fun
    | .inl f => .inr (.inl f)
    | .inr (.inl f) => .inl (axisInputSlot f)
    | .inr (.inr f) => .inr (.inr f), by
    rintro (a | (b | c)) (d | (e | f)) h
    · cases h; rfl
    · cases h
    · cases h
    · cases h
    · exact congrArg (Sum.inr ∘ Sum.inl) (axisInputSlot_injective (Sum.inl.inj h))
    · cases h
    · cases h
    · cases h
    · cases h; rfl⟩

abbrev gridFields : RatePenaltyProducer.Field ↪ AxisBank k l := RatePenaltyAxes.controllerFields axisFields

private def freshLiteral : AxisSpare → ℚ
  | .inl (.inl .one) => 1
  | _ => 0

private def seedLiteral : AxisBank k l → ℚ
  | .inl _ => 0
  | .inr f => freshLiteral f

noncomputable def axesSeed (I : RationalTwoWayInput) : RegisterState (AxisBank I.k I.l) :=
  ⟨fun r => match r with
      | .inl a => (result I).bank a
      | .inr s => freshLiteral s,
    (result I).held⟩

theorem axesSeed_fits (I : RationalTwoWayInput) {B : ℕ} (fit : BankFits B (result I)) :
    BankFits B (axesSeed I) := by
  refine ⟨?_, fit.held⟩
  rintro (r | ((p | v) | w))
  · exact fit.values r
  · cases p <;> first
    | exact BernsteinRatHeight.zero.mono (Nat.zero_le _)
    | exact BernsteinRatHeight.one.mono (Nat.zero_le _)
  · exact BernsteinRatHeight.zero.mono (Nat.zero_le _)
  · exact BernsteinRatHeight.zero.mono (Nat.zero_le _)

theorem axisInputs (I : RationalTwoWayInput) (h : ReducerSourceMetadata.ResultWords I layout (result I)) :
    RatePenaltyAxes.Inputs axisFields (axesSeed I) I := by
  refine ⟨h.cutoff, ?_, h.tolerance, h.maximum, result_sixteen I, rfl, rfl⟩
  intro axis
  cases axis
  · exact h.first
  · exact h.second

noncomputable def axesResult (I : RationalTwoWayInput) : RegisterState (AxisBank I.k I.l) :=
  RatePenaltyAxes.result axisFields (axesSeed I)

theorem axesReady (I : RationalTwoWayInput) {B S : ℕ} (fit : BankFits B (result I))
    (h : ReducerSourceMetadata.ResultWords I layout (result I)) (pos : RatePenaltyAxes.Positive I)
    (bound : I.GridMeshBound S) :
    RatePenaltyAxes.Ready axisFields (axesResult I) I (RatePenaltyAxes.resultHeight B S) :=
  RatePenaltyAxes.result_ready (axisInputs I h) pos bound (axesSeed_fits I fit)

/-- The shared axis inputs are read-only and all other canonical metadata slots are outside the axis layout. -/
theorem axesResult_preserves (I : RationalTwoWayInput)
    (words : ReducerSourceMetadata.ResultWords I layout (result I)) (r : Register I.k I.l) :
    (axesResult I).bank (.inl r) = (result I).bank r := by
  have hInput := axisInputs I words
  have hFinal := RatePenaltyAxes.result_inputs hInput
  by_cases h : ∃ f, axisInputSlot f = r
  · obtain ⟨f, rfl⟩ := h
    cases f
    · exact hFinal.cutoff.trans hInput.cutoff.symm
    · exact (hFinal.targets _).trans (hInput.targets _).symm
    · exact hFinal.tolerance.trans hInput.tolerance.symm
    · exact hFinal.distortion.trans hInput.distortion.symm
    · exact hFinal.sixteen.trans hInput.sixteen.symm
  · refine RatePenaltyAxes.result_preservesOutside axisFields (axesSeed I) (.inl r) ?_
    rintro (f | (f | w)) e
    · cases e
    · exact h ⟨f, (Sum.inl.inj e).symm⟩
    · cases e

noncomputable def paddedBank (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    ∀ t, List (Alphabet solver (AxisBank I.k I.l) t)
  | .inl t => memory solver (axesSeed I) (.inl t)
  | .inr (.inl (.inl r)) => encodeRational ((result I).bank r)
  | .inr (.inl (.inr _)) => []
  | .inr (.inr _) => []

noncomputable def axisLiterals (k l : ℕ) : List (AxisBank k l) :=
  (Finset.univ : Finset AxisSpare).toList.map Sum.inr

private theorem mem_axisLiterals (f : AxisSpare) : (.inr f : AxisBank k l) ∈ axisLiterals k l :=
  List.mem_map.mpr ⟨f, by simp, rfl⟩

private theorem axisLiterals_nodup (k l : ℕ) : (axisLiterals k l).Nodup :=
  (Finset.nodup_toList _).map Sum.inr_injective

private theorem notWritten {solver : KhachiyanBinarySolver} {t : Stack solver (AxisBank k l)}
    (h : ∀ f : AxisSpare, t ≠ slot (.inr f)) : ∀ r ∈ axisLiterals k l, t ≠ slot r := by
  intro r hr
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
  exact h s

private theorem seeded_eq (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    ReducerLiteralInstall.sequenceResult solver seedLiteral (axisLiterals I.k I.l) (paddedBank solver I) =
      memory solver (axesSeed I) := by
  funext t
  rcases t with t | ((r | f) | ⟨⟩)
  · exact ReducerLiteralInstall.sequence_other solver _ _ _
      (notWritten (t := (.inl t : Stack solver (AxisBank I.k I.l))) (fun _ => Sum.inl_ne_inr))
  · exact ReducerLiteralInstall.sequence_other solver _ _ _
      (notWritten (t := (slot (.inl r) : Stack solver (AxisBank I.k I.l))) (by intro f e; cases e))
  · exact ReducerLiteralInstall.sequence_at solver seedLiteral _ (paddedBank solver I)
      (axisLiterals_nodup I.k I.l) (mem_axisLiterals f) rfl
  · exact ReducerLiteralInstall.sequence_other solver _ _ _
      (notWritten (t := (scratch : Stack solver (AxisBank I.k I.l))) (by intro f e; cases e))

noncomputable def axisSeedRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (Alphabet solver (AxisBank k l)) :=
  ReducerLiteralInstall.sequence solver seedLiteral (axisLiterals k l)

noncomputable def axisSeedInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    (axisSeedRoutine solver I.k I.l).Runs (paddedBank solver I) (memory solver (axesSeed I))
      ((axisLiterals I.k I.l).length + 1) := by
  have h := ReducerLiteralInstall.sequenceInTime solver seedLiteral (axisLiterals I.k I.l) (paddedBank solver I)
  rw [seeded_eq] at h
  exact h

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout
