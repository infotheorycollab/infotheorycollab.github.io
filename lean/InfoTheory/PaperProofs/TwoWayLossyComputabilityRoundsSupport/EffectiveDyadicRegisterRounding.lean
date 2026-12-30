import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDyadicRegisterBounds

/-! # Timed signed midpoint scanning on canonical rational registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.DyadicRounding

open StateTransition Turing TimedTransducer RationalRegisters

variable {R : Type} [DecidableEq R] [Fintype R]

/-- The exact arithmetic and cached operands after the specified number of completed digits. -/
def stateAfter (a : Field ↪ R) (s : RegisterState R) : ℕ → RegisterState R
  | 0 => s
  | n + 1 => stepState a (stateAfter a s n)

private def Invariant (a : Field ↪ R) (s : RegisterState R) (q : ℚ) (M n : ℕ) : Prop :=
  ∃ lo, ScanModel a s q n lo ∧ Bracket q n lo ∧ Bounded M n lo ∧ Width a (2 * M + 3) s

omit [Fintype R] in
private theorem invariant_step {a : Field ↪ R} {s : RegisterState R} {q : ℚ} {M n : ℕ}
    (hQ : BernsteinRatHeight q M) (hn : n ≤ M) (h : Invariant a s q M (n + 1)) :
    Invariant a (stepState a s) q M n := by
  obtain ⟨lo, hModel, hBracket, hBound, hWidth⟩ := h
  exact ⟨advance q n lo, step_model hModel, advance_bracket hBracket, advance_bounded hBound,
    (digit_fits_of_model hModel hBound hQ hn hWidth).2⟩

omit [Fintype R] in
private theorem fits_of_invariant {a : Field ↪ R} {s : RegisterState R} {q : ℚ} {M n : ℕ}
    (hQ : BernsteinRatHeight q M) (hn : n ≤ M) (h : Invariant a s q M (n + 1)) :
    digitFits a (2 * M + 3) s := by
  obtain ⟨_, hModel, _, hBound, hWidth⟩ := h
  exact (digit_fits_of_model hModel hBound hQ hn hWidth).1

omit [Fintype R] in
private theorem invariant_after {a : Field ↪ R} {s : RegisterState R} {q : ℚ} {M n : ℕ}
    (hQ : BernsteinRatHeight q M) (hn : n ≤ M + 1) (h : Invariant a s q M n) (j : ℕ) (hj : j ≤ n) :
    Invariant a (stateAfter a s j) q M (n - j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have hp := ih (by omega)
    rw [show n - j = (n - (j + 1)) + 1 by omega] at hp
    exact invariant_step hQ (by omega) hp

/-- The machine contains one copy of the digit routine and repeats it using the
canonical integer counter already in the addressed register. -/
def scanRoutine (solver : KhachiyanBinarySolver) (a : Field ↪ R) : Routine (Alphabet solver R) :=
  CountedLoop.routine (stepRoutine solver a) (slot (a .counter)) (Equiv.refl Bool)

def scanBudget (solver : KhachiyanBinarySolver) (M visits : ℕ) : ℕ :=
  visits * (2 + digitBudget solver (2 * M + 3)) + 2

/-- Run the exact signed scan from any valid initial cell. The whole bound charges
both each actual arithmetic visit and each test of the canonical counter. -/
def scanInTime (solver : KhachiyanBinarySolver) (a : Field ↪ R) (s : RegisterState R)
    {q : ℚ} {M n : ℕ} {lo : ℤ} (hQ : BernsteinRatHeight q M) (hn : n ≤ M + 1)
    (hModel : ScanModel a s q n lo) (hBracket : Bracket q n lo) (hBound : Bounded M n lo)
    (hWidth : Width a (2 * M + 3) s) :
    (scanRoutine solver a).Runs (memory solver s) (memory solver (stateAfter a s n)) (scanBudget solver M n) := by
  let remaining (i : ℕ) := stateAfter a s (n - i)
  have inv (i : ℕ) (hi : i ≤ n) : Invariant a (remaining i) q M i := by
    have h := invariant_after hQ hn ⟨lo, hModel, hBracket, hBound, hWidth⟩ (n - i) (by omega)
    rwa [show n - (n - i) = i by omega] at h
  have words (i : ℕ) (hi : i ≤ n) :
      memory solver (remaining i) (slot (a .counter)) = (encodeRational (i : ℚ)).map (Equiv.refl Bool).symm := by
    obtain ⟨_, h, _, _, _⟩ := inv i hi
    simp [h.counter]
  have runs (i : ℕ) (hi : i < n) :
      (stepRoutine solver a).Runs (memory solver (remaining (i + 1))) (memory solver (remaining i))
        (digitBudget solver (2 * M + 3)) := by
    have hFit := fits_of_invariant hQ (by omega) (inv (i + 1) (by omega))
    have ht := digitInTime solver a _ hFit
    have hStep : remaining i = stepState a (remaining (i + 1)) := by
      have hIndex : n - i = (n - (i + 1)) + 1 := by omega
      simp only [remaining, hIndex, stateAfter]
    rw [hStep]
    exact ht
  have h := CountedLoop.inTime (stepRoutine solver a) (slot (a .counter)) (Equiv.refl Bool)
    (fun i => memory solver (remaining i)) (fun _ => digitBudget solver (2 * M + 3))
    n (digitBudget solver (2 * M + 3)) words runs (fun _ _ => le_rfl)
  simpa [remaining, stateAfter, scanRoutine, scanBudget] using h

omit [Fintype R] in
theorem scanResult_floor {a : Field ↪ R} {s : RegisterState R} {q : ℚ} {M n : ℕ} {lo : ℤ}
    (hQ : BernsteinRatHeight q M) (hn : n ≤ M + 1)
    (hModel : ScanModel a s q n lo) (hBracket : Bracket q n lo) (hBound : Bounded M n lo)
    (hWidth : Width a (2 * M + 3) s) :
    (stateAfter a s n).bank (a .lower) = (⌊q⌋ : ℤ) := by
  have h := invariant_after hQ hn ⟨lo, hModel, hBracket, hBound, hWidth⟩ n le_rfl
  rw [Nat.sub_self] at h
  obtain ⟨a', hReady, hBracket', _, _⟩ := h
  have hFloor := (Int.floor_eq_iff (a := q) (z := a')).mpr (by simpa [Bracket] using hBracket')
  rw [hReady.lower, hFloor]

omit [Fintype R] in
/-- The floor of the scaled input appears as a canonical word on the lower-bound register. -/
theorem scanOutput_floor (solver : KhachiyanBinarySolver) {a : Field ↪ R} {s : RegisterState R}
    {q : ℚ} {M n : ℕ} {lo : ℤ} (hQ : BernsteinRatHeight q M) (hn : n ≤ M + 1)
    (hModel : ScanModel a s q n lo) (hBracket : Bracket q n lo) (hBound : Bounded M n lo)
    (hWidth : Width a (2 * M + 3) s) :
    memory solver (stateAfter a s n) (slot (a .lower)) = encodeRational (⌊q⌋ : ℤ) := by
  rw [memory_slot, scanResult_floor hQ hn hModel hBracket hBound hWidth]

omit [Fintype R] in
theorem scanFinal_width {a : Field ↪ R} {s : RegisterState R} {q : ℚ} {M n : ℕ} {lo : ℤ}
    (hQ : BernsteinRatHeight q M) (hn : n ≤ M + 1)
    (hModel : ScanModel a s q n lo) (hBracket : Bracket q n lo) (hBound : Bounded M n lo)
    (hWidth : Width a (2 * M + 3) s) :
    Width a (2 * M + 3) (stateAfter a s n) ∧
      BernsteinRatHeight ((stateAfter a s n).bank (a .lower)) M := by
  have h := invariant_after hQ hn ⟨lo, hModel, hBracket, hBound, hWidth⟩ n le_rfl
  obtain ⟨_, hModel', _, hBound', hWidth'⟩ := h
  refine ⟨hWidth', ?_⟩
  rw [hModel'.lower]
  exact lower_height hBound'

omit [Fintype R] in
theorem scanResult_zero {a : Field ↪ R} {s : RegisterState R} {q : ℚ} {M n : ℕ} {lo : ℤ}
    (hQ : BernsteinRatHeight q M) (hn : n ≤ M + 1)
    (hModel : ScanModel a s q n lo) (hBracket : Bracket q n lo) (hBound : Bounded M n lo)
    (hWidth : Width a (2 * M + 3) s) : (stateAfter a s n).bank (a .zero) = 0 := by
  obtain ⟨_, hh, _, _, _⟩ := invariant_after hQ hn ⟨lo, hModel, hBracket, hBound, hWidth⟩ n le_rfl
  exact hh.zero

omit [Fintype R] in
private theorem step_preserves_other (a : Field ↪ R) (s : RegisterState R) (r : R)
    (hr : ∀ f, r ≠ a f) : (stepState a s).bank r = s.bank r := by
  have hCmp : (compared a s).bank r = s.bank r := by
    rw [compared_bank, Function.update_of_ne (hr .difference), Function.update_of_ne (hr .candidate)]
  have hAccept : (accepted a s).bank r = s.bank r := by
    unfold accepted
    split
    · rw [accept_bank, Function.update_of_ne (hr .lower), hCmp]
    · exact hCmp
  rw [stepState, advance_bank, Function.update_of_ne (hr .counter), Function.update_of_ne (hr .step), hAccept]

omit [Fintype R] in
theorem stateAfter_preserves_other (a : Field ↪ R) (s : RegisterState R) (r : R)
    (hr : ∀ f, r ≠ a f) (n : ℕ) : (stateAfter a s n).bank r = s.bank r := by
  induction n with
  | zero => rfl
  | succ j ih =>
    exact (step_preserves_other a (stateAfter a s j) r hr).trans ih

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.DyadicRounding
