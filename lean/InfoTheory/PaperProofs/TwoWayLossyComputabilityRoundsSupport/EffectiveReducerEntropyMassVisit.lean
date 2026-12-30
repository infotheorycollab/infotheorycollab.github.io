import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerSelection
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerEntropyVisit
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerLogPreparation
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerMass
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRegisterBounds

/-! # One timed entropy contribution from the original probability registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyMassVisit

open RationalRegisters

variable {R : Type} [DecidableEq R] [Fintype R]

abbrev WeightField := ReducerEntropyAccumulate.Field
abbrev LogField := ReducerNormalizedLog.Register
abbrev InputField := ReducerLogPreparation.InputField
abbrev RoundField := DyadicRounding.InputField

/-- A mass query names the source slots summed before division by the alphabet
product, as well as the separately wired numerical work banks. -/
structure Layout (R : Type) where
  source : List R
  scale : R
  weight : WeightField ↪ R
  initial : InputField ↪ R
  log : LogField ↪ R
  round : RoundField ↪ R

def reset (r : Layout R) (s : RegisterState R) : RegisterState R :=
  replaceRegister s (r.weight .zero) (r.weight .mass)

def normalized (r : Layout R) (s : RegisterState R) : RegisterState R :=
  sequenceResult (ReducerMass.massCode (r.weight .mass) r.scale r.source) (reset r s)

def prepared (r : Layout R) (s : RegisterState R) : RegisterState R :=
  sequenceResult (ReducerLogPreparation.instructions r.initial r.log) (normalized r s)

/-- The unscaled numerator is the original source probability in the query's slice. -/
def mass (r : Layout R) (s : RegisterState R) : ℚ := (r.source.map s.bank).sum / s.bank r.scale

omit [Fintype R] in
theorem normalized_mass (r : Layout R) (s : RegisterState R)
    (hSrc : ∀ f ∈ r.source, f ≠ r.weight .mass) (hScale : r.scale ≠ r.weight .mass)
    (hZero : s.bank (r.weight .zero) = 0) : (normalized r s).bank (r.weight .mass) = mass r s := by
  have hMap : r.source.map (reset r s).bank = r.source.map s.bank := by
    apply List.map_congr_left
    intro f hf
    exact Function.update_of_ne (hSrc f hf) _ _
  have hV := ReducerMass.massCode_value (r.weight .mass) r.scale r.source (reset r s) hScale hSrc
    (by simp [reset, replaceRegister, hZero])
  rw [normalized, hV, hMap]
  simp [mass, reset, replaceRegister, Function.update_of_ne hScale]

omit [Fintype R] in
theorem prepared_mass (r : Layout R) (s : RegisterState R)
    (hSrc : ∀ f ∈ r.source, f ≠ r.weight .mass) (hScale : r.scale ≠ r.weight .mass)
    (hZero : s.bank (r.weight .zero) = 0) (hMass : ∀ f, r.weight .mass ≠ r.log f) :
    (prepared r s).bank (r.weight .mass) = mass r s := by
  have hKeep := sequenceResult_other (ReducerLogPreparation.instructions r.initial r.log) (normalized r s)
    (r.weight .mass) (by
      intro i hi
      change i ∈ List.map _ _ at hi
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hi
      exact hMass f)
  exact hKeep.trans (normalized_mass r s hSrc hScale hZero)

omit [Fintype R] in
theorem normalized_other (r : Layout R) (s : RegisterState R) {f : R} (hf : f ≠ r.weight .mass) :
    (normalized r s).bank f = s.bank f := by
  have keep : ∀ i ∈ ReducerMass.massCode (r.weight .mass) r.scale r.source, f ≠ i.destination := by
    intro i hi
    rw [ReducerMass.massCode, List.mem_append] at hi
    rcases hi with hi | hi
    · rw [ReducerMass.sumCode] at hi
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
      exact hf
    · obtain rfl := List.mem_singleton.mp hi
      exact hf
  rw [normalized, sequenceResult_other _ _ _ keep]
  exact Function.update_of_ne hf _ _

omit [Fintype R] in
theorem prepared_other (r : Layout R) (s : RegisterState R) {f : R} (hf : f ≠ r.weight .mass)
    (hLog : ∀ t, f ≠ r.log t) : (prepared r s).bank f = s.bank f := by
  unfold prepared
  rw [sequenceResult_other _ _ f (by
    intro i hi
    change i ∈ List.map _ _ at hi
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi
    exact hLog t)]
  exact normalized_other r s hf

/-- Reset the mass register, read the source slice, prepare the actual log
fields, and update the entropy accumulator on one common finite machine. -/
def routine (solver : KhachiyanBinarySolver) (r : Layout R) (upper : Bool) : Routine (Alphabet solver R) :=
  let separate : r.weight .zero ≠ r.weight .mass := r.weight.injective.ne (by decide)
  (copyRoutine (registerCopyLayout solver (r.weight .zero) (r.weight .mass) separate)).followedBy
    ((RationalRegisters.routine solver (ReducerMass.massCode (r.weight .mass) r.scale r.source)).followedBy
      ((RationalRegisters.routine solver (ReducerLogPreparation.instructions r.initial r.log)).followedBy
        (ReducerEntropyVisit.routine solver r.log r.round r.weight upper)))

noncomputable def result (r : Layout R) (s : RegisterState R) (H bits : ℕ) (upper : Bool) : RegisterState R :=
  ReducerEntropyVisit.stateAfter r.log r.round r.weight (prepared r s) H bits upper

omit [Fintype R] in
theorem result_other (r : Layout R) (s : RegisterState R) (H bits : ℕ) (upper : Bool) {f : R}
    (hMass : f ≠ r.weight .mass) (hScratch : f ≠ r.weight .scratch)
    (hSum : f ≠ r.weight .sum) (hLog : ∀ t, f ≠ r.log t) (hRound : ∀ t, f ≠ r.round t) :
    (result r s H bits upper).bank f = s.bank f := by
  change (ReducerEntropyVisit.stateAfter r.log r.round r.weight (prepared r s) H bits upper).bank f = _
  dsimp only [ReducerEntropyVisit.stateAfter]
  split
  · rw [sequenceResult_other _ _ f (by
      intro i hi
      simp only [ReducerEntropyAccumulate.addWeighted, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact hScratch
      · exact hScratch
      · exact hSum)]
    rw [ReducerRoundedLog.result_other _ _ _ _ _ _ _
      (by rintro ⟨t, ht⟩; exact hLog t ht.symm) (by rintro ⟨t, ht⟩; exact hRound t ht.symm)]
    exact prepared_other r s hMass hLog
  · exact prepared_other r s hMass hLog

omit [Fintype R] in
/-- This update adds the exact rational entropy term of the original source
slice, even when all its entries are zero. -/
theorem result_sum (solver : KhachiyanBinarySolver) (r : Layout R) (s : RegisterState R)
    {H : ℕ} (bits : ℕ) (upper : Bool) (hSource : ∀ f ∈ r.source, f ≠ r.weight .mass)
    (hScale : r.scale ≠ r.weight .mass) (hZero : s.bank (r.weight .zero) = 0)
    (hMassHeight : BernsteinRatHeight (mass r s) H) (hMassOne : mass r s ≤ 1)
    (hOut : r.round (.inl DyadicRounding.output) = r.weight .logarithm)
    (hLog : ∀ f ∈ ([ReducerEntropyAccumulate.Field.mass, .zero, .sum] : List WeightField),
      ¬ ∃ t, r.log t = r.weight f)
    (hRound : ∀ f ∈ ([ReducerEntropyAccumulate.Field.mass, .zero, .sum] : List WeightField),
      ¬ ∃ t, r.round t = r.weight f)
    (ready : 0 < (prepared r s).bank (r.weight .mass) →
      ReducerEntropyVisit.Ready r.log r.round r.weight (prepared r s) H bits upper) :
    (result r s H bits upper).bank (r.weight .sum) = s.bank (r.weight .sum) +
      (if upper then entropyTermUpper bits (mass r s) else entropyTermLower bits (mass r s)) := by
  have outside (f : WeightField) (hf : f ∈ ([ReducerEntropyAccumulate.Field.mass, .zero, .sum] : List WeightField)) :
      ∀ t, r.weight f ≠ r.log t := fun t ht => hLog f hf ⟨t, ht.symm⟩
  have hMass := prepared_mass r s hSource hScale hZero (outside .mass (by decide))
  have hZeroSlot := prepared_other r s (r.weight.injective.ne (by decide : ReducerEntropyAccumulate.Field.zero ≠ .mass))
    (outside .zero (by decide))
  have hSumSlot := prepared_other r s (r.weight.injective.ne (by decide : ReducerEntropyAccumulate.Field.sum ≠ .mass))
    (outside .sum (by decide))
  have h := ReducerEntropyVisit.visit_exact solver r.log r.round r.weight (prepared r s) bits upper
    (by rwa [hMass]) (by rwa [hMass]) (hZeroSlot.trans hZero) hOut hLog hRound ready
  simpa only [result, hSumSlot, hMass] using h

/-- A single query's transition bound charges the actual field reset, mass
normalization, range-reduction preparation, and outward log arithmetic. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) (r : Layout R) (s : RegisterState R)
    {L H M B : ℕ} (bits : ℕ) (upper : Bool) (hH : 1 ≤ H) (hTerms : bits + 2 ≤ H)
    (hZero : s.bank (r.weight .zero) = 0) (hSrc : ∀ f ∈ r.source, f ≠ r.weight .mass)
    (hScale : r.scale ≠ r.weight .mass)
    (hSource : ∀ f ∈ r.source, BernsteinRatHeight ((reset r s).bank f) L)
    (hScaleWidth : BernsteinRatHeight ((reset r s).bank r.scale) L)
    (hResetHeld : ∀ side, ((reset r s).held side).length ≤ 4 * L + 7)
    (hNorm : BankFits M (normalized r s)) (hMass : BernsteinRatHeight ((prepared r s).bank (r.weight .mass)) H)
    (hPrepHeld : ∀ side, ((prepared r s).held side).length ≤ 4 * H + 7)
    (ready : 0 < (prepared r s).bank (r.weight .mass) →
      ReducerEntropyVisit.Ready r.log r.round r.weight (prepared r s) H bits upper)
    (hStep : ∀ _ : 0 < (prepared r s).bank (r.weight .mass),
      ∀ f, BernsteinRatHeight ((ReducerRoundedLog.result r.log r.round (prepared r s)
        ((prepared r s).bank (r.weight .mass)) H bits (!upper)).bank f) B)
    (hStepHeld : ∀ _ : 0 < (prepared r s).bank (r.weight .mass),
      ∀ side, ((ReducerRoundedLog.result r.log r.round (prepared r s)
        ((prepared r s).bank (r.weight .mass)) H bits (!upper)).held side).length ≤ 4 * B + 7) :
    (routine solver r upper).Runs (memory solver s) (memory solver (result r s H bits upper))
      (((encodeRational (s.bank (r.weight .mass))).length + 2 * (encodeRational (s.bank (r.weight .zero))).length + 3) +
        (((r.source.length + 1) * stepBudget solver (L + r.source.length * (L + 1)) + 1) +
          ((18 * stepBudget solver (262144 * (M + 1)) + 1) +
            ReducerEntropyVisit.visitTime solver ((prepared r s).bank (r.weight .mass)) H bits B))) := by
  have hDistinct : r.weight .zero ≠ r.weight .mass := r.weight.injective.ne (by decide)
  have hReset := registerCopyInTime solver hDistinct s
  have hNormalize := ReducerMass.massInTime solver (r.weight .mass) r.scale r.source (reset r s)
    (by simp [reset, replaceRegister, hZero]) hSource hScaleWidth hResetHeld hSrc hScale
  have hPrep := ReducerLogPreparation.inTime solver r.initial r.log (normalized r s) hNorm.values hNorm.held
  have hVisit := ReducerEntropyVisit.visitInTime solver r.log r.round r.weight (prepared r s) bits upper
    hH hTerms hMass hPrepHeld ready hStep hStepHeld
  simpa only [routine, result, reset, normalized, prepared] using
    Routine.followedByInTime _ _ hReset (Routine.followedByInTime _ _ hNormalize (Routine.followedByInTime _ _ hPrep hVisit))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyMassVisit
