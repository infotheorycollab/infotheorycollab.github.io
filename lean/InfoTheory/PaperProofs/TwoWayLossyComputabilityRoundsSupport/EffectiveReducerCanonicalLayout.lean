import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerSourceMetadata
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceCanonicalSlots

/-! # A common register layout for the canonical source and reducer metadata -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout

open RationalRegisters SourceRationalTemplate
open ReducerSourcePrecision (Field)
open ReducerNormalizedLog (WidthField)
open ReducerEntropyLayout (constant localAt probability sum)
open scoped BigOperators

instance sourcePrecisionFintype : Fintype Field :=
  ⟨{.inputLength, .alphabetSize, .tolerance, .height, .ratio, .difference, .precision, .termCount,
    .work, .one, .two, .eight, .thirtyTwo}, by intro f; cases f <;> simp⟩

instance logWidthFintype : Fintype WidthField :=
  ⟨{.height, .terms, .one, .two, .three, .four, .five, .eight, .twelve, .termBound, .part, .factor},
    by intro f; cases f <;> simp⟩

abbrev Register (k l : ℕ) := RationalField k l ⊕
  (Fin 9 ⊕ (Field ⊕ (WidthField ⊕ (ReducerEntropyLayout.Register k l ⊕ ReducerThresholds.Register))))

variable {k l : ℕ}

abbrev original : RationalField k l ↪ Register k l := Function.Embedding.inl
abbrev extra (i : Fin 9) : Register k l := .inr (.inl i)
abbrev inputWork (f : Field) : Register k l := .inr (.inr (.inl f))
abbrev widthWork (f : WidthField) : Register k l := .inr (.inr (.inr (.inl f)))
abbrev entropyWork (f : ReducerEntropyLayout.Register k l) : Register k l := .inr (.inr (.inr (.inr (.inl f))))
abbrev thresholdWork (f : ReducerThresholds.Register) : Register k l := .inr (.inr (.inr (.inr (.inr f))))

abbrev inputLength : Register k l := extra 0
abbrev firstTarget : Register k l := extra 1
abbrev secondTarget : Register k l := extra 2
abbrev minimumScratch : Register k l := extra 3
abbrev maximum : Register k l := extra 4
abbrev maximumScratch : Register k l := extra 5
abbrev cutoff : Register k l := extra 6
abbrev one : Register k l := extra 7
abbrev sixteen : Register k l := extra 8

abbrev tolerance : Register k l := original (SourceCanonicalFields.scalar 2)

def inputAddress : Field → Register k l
  | .inputLength => inputLength
  | .tolerance => tolerance
  | f => inputWork f

def inputFields : Field ↪ Register k l :=
  ⟨inputAddress, by rintro a b h; cases a <;> cases b <;> cases h <;> rfl⟩

def widthAddress : WidthField → Register k l
  | .height => inputFields .height
  | .terms => inputFields .termCount
  | f => widthWork f

def widthFields : WidthField ↪ Register k l :=
  ⟨widthAddress, by rintro a b h; cases a <;> cases b <;> cases h <;> rfl⟩

abbrev probabilitySlot (z : Fin k × Fin l) : Register k l :=
  original (SourceCanonicalFields.probability (finProdFinEquiv z))

private theorem probabilitySlot_injective :
    Function.Injective (probabilitySlot (k := k) (l := l)) := by
  intro a b h
  apply finProdFinEquiv.injective
  exact Fin.ext (congrArg (fun i : RationalField k l => i.val) (original.injective h))

def entropyAddress : ReducerEntropyLayout.Register k l → Register k l
  | .inl (.inl z) => probabilitySlot z
  | .inl (.inr i) =>
      if i = 4 then widthFields .terms
      else if i = 5 then widthFields .termBound
      else entropyWork (constant i)
  | .inr i => entropyWork (.inr i)

def entropyFields : ReducerEntropyLayout.Register k l ↪ Register k l :=
  ⟨entropyAddress, by
    rintro ((a | i) | a) ((b | j) | b) h
    · exact congrArg (fun z => Sum.inl (Sum.inl z)) (probabilitySlot_injective h)
    · fin_cases j <;> cases h
    · cases h
    · fin_cases i <;> cases h
    · fin_cases i <;> fin_cases j <;> cases h <;> rfl
    · fin_cases i <;> cases h
    · cases h
    · fin_cases j <;> cases h
    · cases h; rfl⟩

def cutSet : ReducerCutSetPreparation.SourceLayout k l (Register k l) where
  inputFields := inputFields
  widthFields := widthFields
  entropyFields := entropyFields
  heightAlias := rfl
  termsAlias := rfl
  termsOutput := rfl
  heightOutput := rfl

def thresholdAddress : ReducerThresholds.Register → Register k l
  | .tolerance => tolerance
  | f => thresholdWork f

def thresholdFields : ReducerThresholds.Register ↪ Register k l :=
  ⟨thresholdAddress, by rintro a b h; cases a <;> cases b <;> cases h <;> rfl⟩

def probabilitySlots (k l : ℕ) : List (RationalField k l) :=
  (List.ofFn fun x : Fin k => List.ofFn
    fun y : Fin l => SourceCanonicalFields.probability (finProdFinEquiv (x, y))).flatten

def minSources (fields : List (RationalField k l)) (best : ReducerThresholds.Register)
    (hb : best ≠ .tolerance) : List (ReducerPositiveMinimum.Source (thresholdFields best) (minimumScratch : Register k l)) :=
  fields.map (fun i => ⟨original i, by
    refine ⟨?_, by simp [minimumScratch]⟩
    cases best <;> first | exact False.elim (hb rfl) | intro h; cases h⟩)

def minima : ReducerPositiveMinimum.MinimaLayout (Register k l) where
  pMin := thresholdFields .sourceMinimum
  dMin := thresholdFields .distortionMinimum
  difference := minimumScratch
  one := one
  first := firstTarget
  second := secondTarget
  probabilities := minSources (probabilitySlots k l) .sourceMinimum (by decide)
  dOne := minSources (ReducerSourceMaximum.firstTableSlots k l) .distortionMinimum (by decide)
  dTwo := minSources (ReducerSourceMaximum.secondTableSlots k l) .distortionMinimum (by decide)
  pDiff := by intro h; cases h
  dDiff := by intro h; cases h
  oneProb := by intro h; cases h
  oneDist := by intro h; cases h
  oneDiff := by intro h; cases h

def threshold : ReducerThresholdPreamble.Layout (Register k l) where
  fields := thresholdFields
  source := minima
  probAlias := rfl
  distAlias := rfl
  firstOutside := by rintro ⟨f, h⟩; cases f <;> cases h
  secondOutside := by rintro ⟨f, h⟩; cases f <;> cases h
  targetsSeparate := by intro h; cases h
  scratchOutside := by intro f h; cases f <;> cases h
  oneCount := by intro h; cases h
  oneCap := by intro h; cases h

def layout : ReducerSourceMetadata.Layout k l (Register k l) where
  cutSet := cutSet
  threshold := threshold
  original := original
  Dmax := maximum
  maximumScratch := maximumScratch
  cutoff := cutoff
  tolerance := tolerance
  source_ne_Dmax := by intro i h; cases h
  source_ne_scratch := by intro i h; cases h
  Dmax_ne_scratch := by intro h; cases h

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout
