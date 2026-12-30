import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerEntropyVisitReady
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRoundedBankHeight

/-! # Explicit widths and uniform transition count for one source entropy visit -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyMassVisit

open RationalRegisters TimedTransducer

variable {R : Type} [DecidableEq R] [Fintype R]

def normalizedWidth (C count : ℕ) : ℕ := 2 ^ (count + 1) * (C + 1)

def preparedWidth (C count : ℕ) : ℕ := 262144 * (normalizedWidth C count + 1)

def weightedWidth (C count H bits : ℕ) : ℕ :=
  preparedWidth C count + ReducerRoundedLog.localWidth H bits

def finalWidth (C count H bits : ℕ) : ℕ := 8 * (weightedWidth C count H bits + 1)

omit [Fintype R] in
theorem reset_fits (r : Layout R) (s : RegisterState R) {C : ℕ} (h : BankFits C s) :
    BankFits C (reset r s) := by
  constructor
  · intro f
    by_cases hf : f = r.weight .mass
    · subst f
      simpa [reset, replaceRegister] using h.values (r.weight .zero)
    · simpa [reset, replaceRegister, Function.update_of_ne hf] using h.values f
  · exact h.held

omit [Fintype R] in
theorem normalized_fits (r : Layout R) (s : RegisterState R) {C : ℕ} (h : BankFits C s) :
    BankFits (normalizedWidth C r.source.length) (normalized r s) := by
  simpa only [listHeight, normalizedWidth, normalized, ReducerMass.massCode_length] using
    (fixedList_bounds (ReducerMass.massCode (r.weight .mass) r.scale r.source) (reset r s) (reset_fits r s h)).2

omit [Fintype R] in
theorem prepared_fits (r : Layout R) (s : RegisterState R) {C : ℕ} (h : BankFits C s) :
    BankFits (preparedWidth C r.source.length) (prepared r s) := by
  have hLen : (ReducerLogPreparation.instructions r.initial r.log).length = 18 := rfl
  simpa only [listHeight, preparedWidth, prepared, hLen, show (2 : ℕ) ^ 18 = 262144 by decide] using
    (fixedList_bounds (ReducerLogPreparation.instructions r.initial r.log) (normalized r s) (normalized_fits r s h)).2

omit [Fintype R] in
theorem result_fits (r : Layout R) (s : RegisterState R) {C H bits : ℕ} {upper : Bool}
    (hBank : BankFits C s) (hMass : BernsteinRatHeight ((prepared r s).bank (r.weight .mass)) H)
    (ready : 0 < (prepared r s).bank (r.weight .mass) →
      ReducerEntropyVisit.Ready r.log r.round r.weight (prepared r s) H bits upper) :
    BankFits (finalWidth C r.source.length H bits) (result r s H bits upper) := by
  have hPre := prepared_fits r s hBank
  let q := (prepared r s).bank (r.weight .mass)
  dsimp only [result, ReducerEntropyVisit.stateAfter]
  split
  · rename_i hq
    have hMid := ReducerRoundedLog.result_fits r.log r.round (prepared r s) hq hMass bits (!upper) hPre (ready hq).2
    simpa only [listHeight, finalWidth, weightedWidth, ReducerEntropyAccumulate.addWeighted_length, show (2 : ℕ) ^ 3 = 8 by decide] using
      (fixedList_bounds (ReducerEntropyAccumulate.addWeighted r.weight) _ hMid).2
  · have hBound : preparedWidth C r.source.length ≤ finalWidth C r.source.length H bits := by
      unfold finalWidth weightedWidth
      omega
    exact hPre.mono hBound

/-- One query costs a polynomial in the original width, the common truncation
count, and the ambient bank width for each fixed source slice size. -/
def queryTime (solver : KhachiyanBinarySolver) (C H bits count : ℕ) : ℕ :=
  let terms := bits + 2
  let h := 2 * H + 1
  let raw := ReducerRawLog.rawHeight h terms
  3 * (4 * C + 7) + 3 +
    (((count + 1) * stepBudget solver (C + count * (C + 1)) + 1) +
    ((18 * stepBudget solver (preparedWidth C count) + 1) +
    (((H * (3 * stepBudget solver (16 * H + 16) + 3) + 2) +
      ((ReducerAtanhPair.clockBound solver h terms + ReducerAtanhPair.clockBound solver h terms) +
        (6 * stepBudget solver (64 * (ReducerRawLog.ratioHeight h terms + 1)) + 1))) +
      (DyadicRounding.initializationBudget solver raw terms + DyadicRounding.roundingBudget solver (raw + terms + 1)) +
      (3 * stepBudget solver (finalWidth C count H bits) + 1) + 3)))

/-- Read the canonical source table and run its rounded entropy update with
explicit input and output bounds. -/
noncomputable def inTimeWithBounds (solver : KhachiyanBinarySolver) (r : Layout R) (s : RegisterState R)
    {C H bits : ℕ} {upper : Bool} (hH : 1 ≤ H) (hTerms : bits + 2 ≤ H)
    (hBank : BankFits C s) (w : Wiring r upper) (setup : Settings r s H bits)
    (hZero : s.bank (r.weight .zero) = 0) (hSrc : ∀ f ∈ r.source, f ≠ r.weight .mass)
    (hScale : r.scale ≠ r.weight .mass)
    (hMass : BernsteinRatHeight (mass r s) H) (hNonnegative : 0 ≤ mass r s) :
    (routine solver r upper).Runs (memory solver s) (memory solver (result r s H bits upper))
      (queryTime solver C H bits r.source.length) := by
  have hReset := reset_fits r s hBank
  have hNorm := normalized_fits r s hBank
  have hPrep := prepared_fits r s hBank
  let q := (prepared r s).bank (r.weight .mass)
  have hQ : q = mass r s := prepared_mass r s hSrc hScale hZero w.weightMass
  have hHeight : BernsteinRatHeight q H := by rwa [hQ]
  have hReady := prepared_ready r s w setup hSrc hScale hZero hMass
  let B := weightedWidth C r.source.length H bits
  have hWork (h : 0 < q) : BankFits B (ReducerRoundedLog.result r.log r.round (prepared r s) q H bits (!upper)) :=
    ReducerRoundedLog.result_fits r.log r.round (prepared r s) h hHeight bits (!upper) hPrep (hReady h).2
  have hRun := inTime solver r s bits upper hH hTerms hZero hSrc hScale
    (fun f _ => hReset.values f) (hReset.values r.scale) hReset.held
    hNorm hHeight (prepared_held r s w setup hSrc hScale hZero hMass) hReady
    (fun h => (hWork h).values) (fun h => (hWork h).held)
  have hPrecision : binaryPrecision q ≤ H := by
    rcases lt_or_eq_of_le (show 0 ≤ q by rwa [hQ]) with hp | hz
    · exact binaryPrecision_bound hp hHeight.2
    · simp [← hz, binaryPrecision]
  have hLeft := (hBank.values (r.weight .mass)).bitLength_le
  have hRight := (hBank.values (r.weight .zero)).bitLength_le
  have hClock := Nat.mul_le_mul_right (3 * stepBudget solver (16 * H + 16) + 3) hPrecision
  apply enlargeTime hRun
  change binaryPrecision ((prepared r s).bank (r.weight .mass)) ≤ H at hPrecision
  change binaryPrecision ((prepared r s).bank (r.weight .mass)) *
      (3 * stepBudget solver (16 * H + 16) + 3) ≤ _ at hClock
  simp only [queryTime, ReducerEntropyVisit.visitTime, ReducerRoundedLog.logTime, preparedWidth, finalWidth,
    weightedWidth, normalizedWidth, B, encodeRational_length]
  simp only [bernsteinRatBitLength] at hLeft hRight
  omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyMassVisit
