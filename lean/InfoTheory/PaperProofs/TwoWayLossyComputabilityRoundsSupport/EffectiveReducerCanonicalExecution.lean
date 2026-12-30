import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCanonicalSourceWiring
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCanonicalReady
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerMetadataPolynomial

/-! # Execute the reducer metadata preamble from the original binary source -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout

open RationalRegisters TimedTransducer SourceRationalTemplate

local instance (solver : KhachiyanBinarySolver) : DecidableEq solver.machine.tm.K :=
  solver.machine.tm.kDecidableEq
open ReducerEntropyLayout.Timing
open scoped BigOperators

noncomputable def result (I : RationalTwoWayInput) : RegisterState (Register I.k I.l) :=
  ReducerSourceMetadata.result I layout (seed I)

/-- Preserve the encoded input while producing the six canonical metadata registers. -/
noncomputable def routine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (MemoryAlphabet solver k l) :=
  (RoutineTapeEmbedding.routine (sourceWiring solver) (SourceCanonicalParsing.measuredRoutine k l)).followedBy
    ((RoutineTapeEmbedding.routine (metadataWiring solver) (prepareRoutine solver k l)).followedBy
      (RoutineTapeEmbedding.routine (metadataWiring solver) (ReducerSourceMetadata.routine solver layout)))

@[simp] theorem result_length (I : RationalTwoWayInput) :
    (result I).bank inputLength = I.binaryEncoding.length :=
  (ReducerSourceMetadata.result_other I layout (seed I) (lengthReadOnly I.k I.l)).trans (seed_length I)

@[simp] theorem result_sixteen (I : RationalTwoWayInput) : (result I).bank sixteen = 16 :=
  (ReducerSourceMetadata.result_other I layout (seed I) (sixteenReadOnly I.k I.l)).trans (seed_sixteen I)

noncomputable def time (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) : ℕ :=
  SourceCanonicalParsing.measuredTime I (fun _ => []) +
    (prepareTime I + ReducerSourceMetadata.time solver I layout (seedHeight I))

/-- Start with the original binary words. The measured length, both source
tables, writable thresholds, and fixed cut-off are installed physically. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (hγ : 0 < I.tolerance) (hD₁ : 0 ≤ I.D.1) (hD₂ : 0 ≤ I.D.2)
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1) :
    (routine solver I.k I.l).Runs (startMemory solver I) (storeWith solver I (memory solver (result I)))
      (time solver I) ×
    PLift (ReducerSourceMetadata.ResultWords I layout (result I) ∧
      BankFits (ReducerSourceMetadata.finalWidth solver I (seedHeight I)) (result I)) := by
  have prepare := RoutineTapeEmbedding.inTime (metadataWiring solver) (prepareRoutine solver I.k I.l)
    (storeWith solver I (parsedStore solver I)) (prepareInTime solver I)
  rw [metadataStorage, metadataStorage] at prepare
  have metadataRun := ReducerSourceMetadata.inTime solver I layout (seed I) (loaded I hD₁ hD₂)
    (seed_fits I) hk hl hγ hP0 hP1
  have execution := RoutineTapeEmbedding.inTime (metadataWiring solver)
    (ReducerSourceMetadata.routine solver layout) (storeWith solver I (parsedStore solver I)) metadataRun.1
  rw [metadataStorage, metadataStorage] at execution
  exact ⟨Routine.followedByInTime _ _ (measuredOnBankInTime solver I)
    (Routine.followedByInTime _ _ prepare execution), metadataRun.2⟩

/-- The auxiliary charge depends only on fixed alphabets and the original input length. -/
noncomputable def auxiliaryClock (k l : ℕ) (L : Poly (Fin 4)) : Poly (Fin 4) :=
  (16 * L + 12 + (MvPolynomial.C (payloadCount k l) * (6 * L + 20) + 1) +
    (L * (2 * L + 3) + L + 2 + (6 * L + 29))) +
  (MvPolynomial.C (fixedFields k l).length + 4 * L + 17)

noncomputable def fullClock (solver : KhachiyanBinarySolver) (k l : ℕ) : Poly (Fin 4) :=
  auxiliaryClock k l (MvPolynomial.X 0) +
    ReducerSourceMetadata.clock solver (layout (k := k) (l := l)) (MvPolynomial.X 0)
      (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)

/-- At fixed alphabet sizes each evaluation coordinate is affine in the full
encoded input length, which includes the tolerance. -/
def clockInput (k l L : ℕ) : Fin 4 → ℕ :=
  ![L, (k * l + 2) * (L + 1) + 8, L + 5, L + 1 + literalHeight k l]

theorem time_le (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (hγ : 0 < I.tolerance) :
    time solver I ≤
      MvPolynomial.eval (clockInput I.k I.l I.binaryEncoding.length) (fullClock solver I.k I.l) := by
  let L := I.binaryEncoding.length
  let x : Fin 4 → ℕ := ![L, I.cutSetWordHeight, L + 5, seedHeight I]
  let y := clockInput I.k I.l L
  let p : Poly (Fin 4) := ReducerSourceMetadata.clock solver (layout (k := I.k) (l := I.l))
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
  have hm : ReducerSourceMetadata.time solver I layout (seedHeight I) ≤ MvPolynomial.eval x p :=
    ReducerSourceMetadata.clock_encodedLength_bound solver I layout (seedHeight I) hγ
  have hxy : ∀ i, x i ≤ y i := by
    intro i
    fin_cases i
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · change max (L + 1) (literalHeight I.k I.l) ≤ L + 1 + literalHeight I.k I.l
      exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hPrep := prepareTime_le I
  have hInput := SourceCanonicalParsing.measuredTime_le I (fun _ => []) (fun _ => Nat.zero_le _)
  have hHead : SourceCanonicalParsing.measuredTime I (fun _ => []) + prepareTime I ≤
      MvPolynomial.eval y (auxiliaryClock I.k I.l (MvPolynomial.X 0)) := by
    simpa [auxiliaryClock, y, clockInput, L, SourceCanonicalParsing.measureTime] using Nat.add_le_add hInput hPrep
  have h := Nat.add_le_add hHead (hm.trans (timing_eval_mono p hxy))
  simpa [time, fullClock, y, p, L, Nat.add_assoc] using h

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout
