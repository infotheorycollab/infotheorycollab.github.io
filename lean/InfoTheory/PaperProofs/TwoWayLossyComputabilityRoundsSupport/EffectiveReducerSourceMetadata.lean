import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateAlgorithm
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCutSetSource
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerDistortionSlots
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerThresholdPreamble

/-! # Same-bank source metadata for the timed dual penalty axes and reply reducer -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerSourceMetadata

open RationalRegisters SourceRationalTemplate
open ReducerEntropyLayout (constant truncationBits traversalBudget cutSetQueries sum sumIndex localAt)
open scoped BigOperators

variable {R : Type} [DecidableEq R] [Fintype R]

/-- The axis initializer can read the two threshold slots and Dmax in place.
The reply reducer can read the cut-set slot in the same canonical store. -/
structure Layout (k l : ℕ) (R : Type) where
  cutSet : ReducerCutSetPreparation.SourceLayout k l R
  threshold : ReducerThresholdPreamble.Layout R
  original : RationalField k l ↪ R
  Dmax : R
  maximumScratch : R
  cutoff : R
  tolerance : R
  source_ne_Dmax : ∀ i, original i ≠ Dmax
  source_ne_scratch : ∀ i, original i ≠ maximumScratch
  Dmax_ne_scratch : Dmax ≠ maximumScratch

variable {k l : ℕ}

abbrev cutSetSlot (a : Layout k l R) : R := a.cutSet.entropyFields (constant 5)
abbrev firstTarget (a : Layout k l R) : R := a.threshold.source.first
abbrev secondTarget (a : Layout k l R) : R := a.threshold.source.second

structure CutSetReadOnly (a : Layout k l R) (f : R) : Prop where
  preamble : ReducerCutSetPreparation.StableField a.cutSet.inputFields a.cutSet.widthFields f
  entropy : ∀ j, a.cutSet.entropyFields j = f → j ≠ constant 5 ∧
    ∀ q ∈ cutSetQueries k l, j ≠ sum (sumIndex q) ∧ ∀ g, j ≠ localAt q g

def thresholdWrites (a : Layout k l R) : List R :=
  [a.threshold.source.pMin, a.threshold.source.dMin, a.threshold.source.difference, a.threshold.fields .cap,
    a.threshold.fields .zeroCount, firstTarget a, secondTarget a, a.threshold.fields .powerWork,
    a.threshold.fields .denominatorWork, a.threshold.fields .candidate]

structure BeforeThresholdReadOnly (a : Layout k l R) (f : R) : Prop where
  cutSet : CutSetReadOnly a f
  maximum : f ≠ a.Dmax
  maximumScratch : f ≠ a.maximumScratch

structure ReadOnly (a : Layout k l R) (f : R) : Prop where
  preceding : BeforeThresholdReadOnly a f
  threshold : f ∉ thresholdWrites a

abbrev maximumInputs (a : Layout k l R) :=
  ReducerSourceMaximum.distortionSources a.original a.Dmax a.maximumScratch a.source_ne_Dmax a.source_ne_scratch

/-- Canonical input data and a static layout certificate. The external source
parser supplies the original rational fields and the full encoded input length. -/
structure Loaded (I : RationalTwoWayInput) (a : Layout I.k I.l R) (s : RegisterState R) : Prop where
  cutSet : ReducerCutSetPreparation.LoadedSource I a.cutSet s
  threshold : ReducerThresholdPreamble.LoadedInput a.threshold s I
  sourceReadOnly : ∀ i, ReadOnly a (a.original i)
  sourceValue : ∀ i, s.bank (a.original i) = fieldValue I i
  maximumZero : s.bank a.Dmax = 0
  seedMaximum : CutSetReadOnly a a.Dmax
  thresholdReadOnly : ∀ f, ReducerThresholdPreamble.ReadSlot a.threshold f → BeforeThresholdReadOnly a f
  cutSetDistinct : cutSetSlot a ≠ a.Dmax ∧ cutSetSlot a ≠ a.maximumScratch
  cutSetFinal : cutSetSlot a ∉ thresholdWrites a
  maximumFinal : a.Dmax ∉ thresholdWrites a
  cutoffValue : s.bank a.cutoff = I.penaltyCutoff
  toleranceValue : s.bank a.tolerance = I.tolerance
  cutoffReadOnly : ReadOnly a a.cutoff
  toleranceReadOnly : ReadOnly a a.tolerance

def routine (solver : KhachiyanBinarySolver) (a : Layout k l R) : Routine (Alphabet solver R) :=
  (ReducerCutSetPreparation.sourceRoutine solver a.cutSet).followedBy
    ((ReducerSourceMaximum.routine solver (maximumInputs a)).followedBy
      (ReducerThresholdPreamble.completeRoutine solver a.threshold))

noncomputable def beforeThreshold (I : RationalTwoWayInput) (a : Layout I.k I.l R) (s : RegisterState R) :
    RegisterState R :=
  ReducerSourceMaximum.result (maximumInputs a) (ReducerCutSetPreparation.sourceResult I a.cutSet s)

noncomputable def result (I : RationalTwoWayInput) (a : Layout I.k I.l R) (s : RegisterState R) : RegisterState R :=
  ReducerThresholdPreamble.completeResult a.threshold (beforeThreshold I a s)

def finalWidth (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (B : ℕ) : ℕ :=
  let C := ReducerCutSetPreparation.sourceResultWidth solver I B
  8192 * (ReducerThresholdPreamble.finalWidth (2 * C + 1) + 1)

def time (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (a : Layout I.k I.l R) (B : ℕ) : ℕ :=
  let C := ReducerCutSetPreparation.sourceResultWidth solver I B
  let prepTime := ReducerCutSetPreparation.timeBudget solver (I.binaryEncoding.length + 5) B
  let t := traversalBudget solver I.cutSetWordHeight (truncationBits I) (cutSetQueries I.k I.l)
    (ReducerCutSetPreparation.finalHeight B)
  (prepTime + (t.1 + (4 * stepBudget solver (16 * (t.2 + 1)) + 1))) +
    (((maximumInputs a).length * ReducerSourceMaximum.visitTime solver C + 1) +
      ReducerThresholdPreamble.completeTime solver a.threshold (2 * C + 1))

omit [Fintype R] in
private theorem beforeThreshold_other (I : RationalTwoWayInput) (a : Layout I.k I.l R) (s : RegisterState R)
    {f : R} (h : BeforeThresholdReadOnly a f) : (beforeThreshold I a s).bank f = s.bank f :=
  (ReducerSourceMaximum.result_other _ _ h.maximum h.maximumScratch).trans
    (ReducerCutSetPreparation.sourceResult_other I a.cutSet s h.cutSet.preamble h.cutSet.entropy)

omit [Fintype R] in
private theorem threshold_other (a : Layout k l R) (s : RegisterState R) {f : R}
    (h : f ∉ thresholdWrites a) :
    (ReducerThresholdPreamble.completeResult a.threshold s).bank f = s.bank f := by
  have keep (g : R) (hg : g ∈ thresholdWrites a) : f ≠ g := fun he => h (he.symm ▸ hg)
  apply ReducerThresholdPreamble.completeResult_other
  all_goals apply keep; simp [thresholdWrites]

/-- The complete metadata routine preserves the original canonical source
tapes. Only declared metadata outputs and arithmetic work slots change. -/
theorem result_other (I : RationalTwoWayInput) (a : Layout I.k I.l R) (s : RegisterState R)
    {f : R} (h : ReadOnly a f) : (result I a s).bank f = s.bank f :=
  (threshold_other a _ h.threshold).trans (beforeThreshold_other I a s h.preceding)

structure ResultWords (I : RationalTwoWayInput) (a : Layout I.k I.l R) (s : RegisterState R) : Prop where
  cutSet : s.bank (cutSetSlot a) = cutSetApproximation I.tolerance I.p
  maximum : s.bank a.Dmax = I.Dmax
  first : s.bank (firstTarget a) = I.interiorBudget.1
  second : s.bank (secondTarget a) = I.interiorBudget.2
  cutoff : s.bank a.cutoff = I.penaltyCutoff
  tolerance : s.bank a.tolerance = I.tolerance
  original : ∀ i, s.bank (a.original i) = fieldValue I i

/-- On one shared bank, the three physical stages compute all metadata
required by the positive penalty axes and the exact ordered reply reducer. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (a : Layout I.k I.l R) (s : RegisterState R) {B : ℕ} (input : Loaded I a s) (fit : BankFits B s)
    (hk : 0 < I.k) (hl : 0 < I.l) (hγ : 0 < I.tolerance)
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1) :
    (routine solver a).Runs (memory solver s) (memory solver (result I a s)) (time solver I a B) ×
    PLift (ResultWords I a (result I a s) ∧ BankFits (finalWidth solver I B) (result I a s)) := by
  let cp := ReducerCutSetPreparation.sourceResult I a.cutSet s
  let mid := beforeThreshold I a s
  have cpRun := ReducerCutSetPreparation.sourceInTime solver I a.cutSet s input.cutSet fit hk hl hγ hP0 hP1
  have cpFit := ReducerCutSetPreparation.sourceResult_fits solver I a.cutSet s input.cutSet fit hk hl hγ hP0 hP1
  have cpOriginal (i : RationalField I.k I.l) : cp.bank (a.original i) = fieldValue I i := by
    have h := (input.sourceReadOnly i).preceding.cutSet
    exact (ReducerCutSetPreparation.sourceResult_other I a.cutSet s h.preamble h.entropy).trans (input.sourceValue i)
  have cpZero : cp.bank a.Dmax = 0 :=
    (ReducerCutSetPreparation.sourceResult_other I a.cutSet s input.seedMaximum.preamble input.seedMaximum.entropy).trans
      input.maximumZero
  have maxRun := ReducerSourceMaximum.distortionInTime solver I a.original a.Dmax a.maximumScratch
    a.source_ne_Dmax a.source_ne_scratch a.Dmax_ne_scratch cp cpFit cpZero cpOriginal
  have hBefore : ReducerThresholdPreamble.LoadedInput a.threshold mid I :=
    input.threshold.transport (fun f hf => beforeThreshold_other I a s (input.thresholdReadOnly f hf))
  have endRun := ReducerThresholdPreamble.completeInTime solver I a.threshold mid maxRun.2.down.1 hBefore
  have endFit := ReducerThresholdPreamble.completeResult_fits solver a.threshold mid maxRun.2.down.1
  have hCP : cp.bank (cutSetSlot a) = cutSetApproximation I.tolerance I.p := by
    have hEncoded : encodeRational (cp.bank (cutSetSlot a)) = encodeRational (cutSetApproximation I.tolerance I.p) :=
      cpRun.2.down
    have decode (q : ℚ) : decodeRational (encodeRational q) = some (q, []) := by
      simpa using decodeRational_encode q []
    have hDecoded := congrArg decodeRational hEncoded
    rw [decode, decode] at hDecoded
    exact congrArg Prod.fst (Option.some.inj hDecoded)
  have hMax : mid.bank a.Dmax = I.Dmax := maxRun.2.down.2.1
  have hMidCP : mid.bank (cutSetSlot a) = cutSetApproximation I.tolerance I.p :=
    (maxRun.2.down.2.2 (cutSetSlot a) input.cutSetDistinct.1 input.cutSetDistinct.2).trans hCP
  have hWords : ResultWords I a (result I a s) :=
    ⟨(threshold_other a mid input.cutSetFinal).trans hMidCP,
      (threshold_other a mid input.maximumFinal).trans hMax, endRun.2.down.1, endRun.2.down.2,
      (result_other I a s input.cutoffReadOnly).trans input.cutoffValue,
      (result_other I a s input.toleranceReadOnly).trans input.toleranceValue,
      fun i => (result_other I a s (input.sourceReadOnly i)).trans (input.sourceValue i)⟩
  exact ⟨Routine.followedByInTime _ _ cpRun.1 (Routine.followedByInTime _ _ maxRun.1 endRun.1), ⟨hWords, endFit⟩⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerSourceMetadata
