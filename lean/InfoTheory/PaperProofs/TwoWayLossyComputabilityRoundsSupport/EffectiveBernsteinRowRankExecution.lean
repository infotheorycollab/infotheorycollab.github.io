import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowRanks
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinIndexExecution

/-! # Timed decoding of each padded LP row ordinal -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowRegisters

open RationalRegisters

variable {R : Type} [DecidableEq R]

abbrev DecoderLayout (R : Type) := EuclideanLayout DyadicRounding.InputField R

/-- The Euclidean width word itself fits in the initial bank for every width at least fourteen. -/
theorem setupHeight_word_fits {B : ℕ} (h : 14 ≤ B) : BernsteinRatHeight (setupHeight B : ℚ) B := by
  have formula (n : ℕ) : setupHeight n = 512 * n + 520 := by
    norm_num [setupHeight, listHeight] <;> omega
  apply BernsteinRatHeight.natCast
  rw [formula]
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le h
  induction extra with
  | zero => decide
  | succ e ih =>
    have he := ih (Nat.le_add_right 14 e)
    change 512 * ((14 + e) + 1) + 520 ≤ (2 : ℕ) ^ ((14 + e) + 1)
    rw [pow_succ]
    omega

/-- A preloaded serialized ordinal, dimensions, and the certified Euclidean workspace. -/
structure LoadedRow (L : DecoderLayout R) (s : RegisterState R)
    (ordinal columns leftCount rightCount B H : ℕ) : Prop where
  input : Inputs L.row s ordinal columns leftCount (1 + (leftCount + rightCount))
  fits : BankFits B s
  enough : setupHeight B ≤ H
  height_eq : s.bank (L.euclidean (.inl DyadicRounding.heightField)) = (H : ℚ)
  precision_eq : s.bank (L.euclidean (.inl DyadicRounding.precisionField)) = 0
  zero_eq : s.bank (L.euclidean (.inl (.inl (.inl .zero)))) = 0
  one_eq : s.bank (L.euclidean (.inl (.inl (.inl .one)))) = 1
  two_eq : s.bank (L.euclidean (.inl (.inl (.inl .two)))) = 2

theorem LoadedRow.euclidean {L : DecoderLayout R} {s : RegisterState R}
    {ordinal columns leftCount rightCount B H : ℕ}
    (h : LoadedRow L s ordinal columns leftCount rightCount B H) :
    BernsteinIndexExecution.Loaded L.euclidean (setup L.row s)
      (rowDividend ordinal columns) (rowDivisor ordinal columns (1 + (leftCount + rightCount))) H := by
  obtain ⟨_, hn, hd, _, _⟩ := setup_values L.row s h.input
  have hFit := (setup_fits L.row s h.fits).mono h.enough
  exact ⟨by simpa only [BernsteinIndexExecution.numerator, L.input_eq] using hn,
    by simpa only [BernsteinIndexExecution.divisor, L.divisor_eq] using hd,
    (L.setup_workspace s _).trans h.precision_eq, (L.setup_workspace s _).trans h.height_eq,
    (L.setup_workspace s _).trans h.zero_eq, (L.setup_workspace s _).trans h.one_eq,
    (L.setup_workspace s _).trans h.two_eq, ⟨hFit.values, hFit.held⟩⟩

variable [Fintype R]

/-- The result of the finite routine, including the exact four public row-rank words. -/
def decoderResult (L : DecoderLayout R) (s : RegisterState R) (H : ℕ) : RegisterState R :=
  finish L.row (BernsteinIndexExecution.result L.euclidean (setup L.row s) H)

theorem decoder_outputs {L : DecoderLayout R} {s : RegisterState R}
    {ordinal columns leftCount rightCount B H : ℕ}
    (h : LoadedRow L s ordinal columns leftCount rightCount B H) :
    Outputs L.row (decoderResult L s H) (rowWords columns leftCount rightCount ordinal) := by
  apply finish_outputs L.row s _ h.input
  refine L.endpoint (BernsteinIndexExecution.result_quotient h.euclidean)
    (BernsteinIndexExecution.result_remainder h.euclidean) ?_ ?_ ?_
  · exact (BernsteinIndexExecution.result_numerator h.euclidean).trans h.euclidean.numerator_eq.symm
  · exact (BernsteinIndexExecution.result_divisor h.euclidean).trans h.euclidean.divisor_eq.symm
  · intro r hr
    exact BernsteinIndexExecution.result_preservesOutside h.euclidean r (fun f he => hr ⟨f, he.symm⟩)

/-- The endpoint agrees with the actual padded serializer, including rows checked as inert. -/
theorem decoder_serializer {L : DecoderLayout R} {s : RegisterState R} {k l n N J B H : ℕ}
    (i : Fin (paddedBernsteinRowCount k l n N J))
    (h : LoadedRow L s i.val ((n + 1) ^ ((k - 1) + (l - 1)))
      ((2 * J + 1) ^ (k - 1)) ((2 * J + 1) ^ (l - 1)) B H) :
    let d := (k - 1) + (l - 1)
    let columns := (n + 1) ^ d
    let X := (2 * J + 1) ^ (k - 1)
    let Y := (2 * J + 1) ^ (l - 1)
    let w := rowWords columns X Y i.val
    Outputs L.row (decoderResult L s H) w ∧ w.ranks = paddedBernsteinRanksAt i ∧
      w.Within columns ((N + 1) ^ d) X Y :=
  ⟨decoder_outputs h, rowWords_exact i, rowWords_serializer_within i⟩

theorem decoder_fits {L : DecoderLayout R} {s : RegisterState R}
    {ordinal columns leftCount rightCount B H : ℕ}
    (h : LoadedRow L s ordinal columns leftCount rightCount B H) :
    BankFits (finishHeight H) (decoderResult L s H) := by
  have hw := BernsteinIndexExecution.result_width h.euclidean
  exact finish_fits L.row _ ⟨hw.1, hw.2⟩

theorem decoder_preservesOutside {L : DecoderLayout R} {s : RegisterState R}
    {ordinal columns leftCount rightCount B H : ℕ}
    (h : LoadedRow L s ordinal columns leftCount rightCount B H) {r : R}
    (hrow : r ∉ Set.range L.row) (heuclid : r ∉ Set.range L.euclidean) :
    (decoderResult L s H).bank r = s.bank r := by
  have hr (f : Cell) : r ≠ L.row f := fun he => hrow ⟨f, he.symm⟩
  have hsetup := setup_preserves L.row s r (by simp [hr])
  have hdiv := BernsteinIndexExecution.result_preservesOutside h.euclidean r
    (fun f he => heuclid ⟨f, he.symm⟩)
  have hfinish := finish_preserves L.row (BernsteinIndexExecution.result L.euclidean (setup L.row s) H) r
    (by simp [hr])
  exact hfinish.trans (hdiv.trans hsetup)

def decoderRoutine (solver : KhachiyanBinarySolver) (L : DecoderLayout R) : Routine (Alphabet solver R) :=
  rowRoutine solver L.row (BernsteinIndexExecution.routine solver L.euclidean)

def decoderTime (solver : KhachiyanBinarySolver) (B H : ℕ) : ℕ :=
  rowTime solver B (BernsteinIndexExecution.budget solver H) H

/-- One physical Euclidean call and a bounded number of canonical register operations decode the row. -/
def decoderInTime (solver : KhachiyanBinarySolver) (L : DecoderLayout R) (s : RegisterState R)
    {ordinal columns leftCount rightCount B H : ℕ}
    (h : LoadedRow L s ordinal columns leftCount rightCount B H) :
    (decoderRoutine solver L).Runs (memory solver s) (memory solver (decoderResult L s H))
      (decoderTime solver B H) :=
  let hw := BernsteinIndexExecution.result_width h.euclidean
  rowInTime solver L.row _ s _ h.fits ⟨hw.1, hw.2⟩ (BernsteinIndexExecution.inTime solver L.euclidean h.euclidean)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowRegisters
