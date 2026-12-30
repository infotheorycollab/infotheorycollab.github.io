import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowContinuationDigits

/-! # Exact validation words from the raw simplex and direction ranks -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation

open RationalRegisters

variable {R : Type} [DecidableEq R] [Fintype R] {k l : ℕ}

def stateMode : Option Side → Mode
  | none => .plain
  | some .left => .left
  | some .right => .right

theorem stateMode_ne_box (side : Option Side) : stateMode side ≠ .box := by
  cases side with
  | none => decide
  | some side => cases side <;> decide

abbrev Words := BernsteinRowRegisters.RowWords

def rawLeft (k l N : ℕ) (w : Words) : List ℕ :=
  List.ofFn fun i : Fin (k - 1) =>
    (paddedCoordinateDigitsAt N ((k - 1) + (l - 1)) w.quotient (Fin.castAdd (l - 1) i)).val

def rawRight (k l N : ℕ) (w : Words) : List ℕ :=
  List.ofFn fun i : Fin (l - 1) =>
    (paddedCoordinateDigitsAt N ((k - 1) + (l - 1)) w.quotient (Fin.natAdd (k - 1) i)).val

def rawDirection (k l J : ℕ) (w : Words) (side : Side) : List ℕ :=
  List.ofFn fun i : Fin (side.dimension k l) => (paddedCoordinateDigitsAt (2 * J) (side.dimension k l) w.localRank i).val

def rawDigits (k l J : ℕ) (w : Words) (side : Option Side) : List ℕ :=
  (side.map (rawDirection k l J w)).getD []

def validationStart (L : Layout k l R) (p : RegisterState R) (K : ℕ) : Option Side → RegisterState R
  | none => p
  | some side => directionStage L side p K

omit [DecidableEq R] [Fintype R] in
private theorem simplex_digit_outside_direction (L : Layout k l R) (side : Side) (i : Fin ((k - 1) + (l - 1))) :
    L.simplexDigit i ∉ Set.range (L.direction side) := by
  rintro ⟨f, hf⟩
  exact L.direction_outside_simplex side f ⟨BernsteinUnrankExecution.digit i, hf.symm⟩

theorem validationStart_fit {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (side : Option Side) :
    BankFits K (validationStart L (simplexStage L (prepared L s H) K) K side) := by
  cases side
  · exact simplex_fit h
  · exact direction_fit h _

theorem validationStart_guards {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (side : Option Side) :
    GuardWords L.guard (validationStart L (simplexStage L (prepared L s H) K) K side) (activeMode k l n J ordinal) := by
  cases side
  · exact simplex_guards h
  · exact direction_guards h _

theorem validationStart_rank_keeps {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (side : Option Side) (c : BernsteinRowRegisters.Cell) :
    (validationStart L (simplexStage L (prepared L s H) K) K side).bank (L.rank.row c) =
      (simplexStage L (prepared L s H) K).bank (L.rank.row c) := by
  cases side
  · rfl
  · exact direction_keeps_rank h _ c

theorem validationStart_keeps {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (side : Option Side) {r : R}
    (hr : ∀ t, r ∉ Set.range (L.direction t)) :
    (validationStart L (simplexStage L (prepared L s H) K) K side).bank r =
      (simplexStage L (prepared L s H) K).bank r := by
  cases side with
  | none => rfl
  | some t => exact direction_keeps h t (hr t)

theorem validationStart_literals {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (side : Option Side) :
    ValidationLiterals L (validationStart L (simplexStage L (prepared L s H) K) K side) N J :=
  (prepared_validation h).congr (fun c =>
    (validationStart_keeps h side (fun t => L.validity_outside_direction t c)).trans
      (simplex_keeps h (L.validity_outside_simplex c)))

private theorem simplex_from_validationStart {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (side : Option Side) (hb : activeMode k l n J ordinal ≠ .box)
    (hq : (words k l n J ordinal).quotient < (N + 1) ^ ((k - 1) + (l - 1)))
    (i : Fin ((k - 1) + (l - 1))) :
    (validationStart L (simplexStage L (prepared L s H) K) K side).bank (L.simplexDigit i) =
      ((paddedCoordinateDigitsAt N ((k - 1) + (l - 1)) (words k l n J ordinal).quotient i).val : ℚ) :=
  (validationStart_keeps h side (fun t => simplex_digit_outside_direction L t i)).trans (simplex_digit h hb hq i)

private theorem stateTag {side : Option Side} {n J ordinal : ℕ} (h : activeMode k l n J ordinal = stateMode side) :
    (words k l n J ordinal).tag = (stateMode side).number := by
  rw [← activeMode_number, h]

private theorem stateRanks (w : Words) (side : Option Side) (h : w.tag = (stateMode side).number) :
    w.ranks = .state w.quotient (match side with
      | none => .plain
      | some .left => .left w.localRank
      | some .right => .right w.localRank) := by
  cases side with
  | none => simp [BernsteinRowRegisters.RowWords.ranks, h, stateMode, Mode.number]
  | some t => cases t <;> simp [BernsteinRowRegisters.RowWords.ranks, h, stateMode, Mode.number]

/-- The list order supplied to the validator is the exact order of the raw padded digits. -/
theorem stateDigitsAt {n N J : ℕ}
    (i : Fin (paddedBernsteinRowCount k l n N J)) {side : Option Side}
    (h : activeMode k l n J i.val = stateMode side) :
    let w := words k l n J i.val
    paddedBernsteinRowDigitsAt i = .state (rawLeft k l N w) (rawRight k l N w)
      (side.map (rawDirection k l J w)) := by
  have hr : (words k l n J i.val).ranks = paddedBernsteinRanksAt i := BernsteinRowRegisters.rowWords_exact i
  rw [paddedBernsteinRowDigitsAt_eq_ranks, ← hr, stateRanks _ side (stateTag h)]
  cases side with
  | none => rfl
  | some side => cases side <;> rfl

theorem boxDigitsAt {n N J : ℕ} (i : Fin (paddedBernsteinRowCount k l n N J))
    (h : activeMode k l n J i.val = .box) : paddedBernsteinRowDigitsAt i = .box := by
  have ht : (words k l n J i.val).tag = 0 := by rw [← activeMode_number, h]; rfl
  have hr : (words k l n J i.val).ranks = paddedBernsteinRanksAt i := BernsteinRowRegisters.rowWords_exact i
  rw [paddedBernsteinRowDigitsAt_eq_ranks, ← hr, BernsteinRowRegisters.RowWords.ranks, ht]
  rfl

private theorem state_bounds {n N J : ℕ} (i : Fin (paddedBernsteinRowCount k l n N J)) {side : Option Side}
    (hm : activeMode k l n J i.val = stateMode side) :
    (words k l n J i.val).quotient < (N + 1) ^ ((k - 1) + (l - 1)) ∧
      (∀ t, side = some t → (words k l n J i.val).localRank < (2 * J + 1) ^ t.dimension k l) := by
  have hw : (words k l n J i.val).Within ((n + 1) ^ ((k - 1) + (l - 1))) ((N + 1) ^ ((k - 1) + (l - 1)))
      ((2 * J + 1) ^ (k - 1)) ((2 * J + 1) ^ (l - 1)) := BernsteinRowRegisters.rowWords_serializer_within i
  rw [BernsteinRowRegisters.RowWords.Within, stateTag hm] at hw
  cases side with
  | none =>
    refine ⟨hw.1, ?_⟩
    intro t ht
    cases ht
  | some t =>
    cases t <;> refine ⟨hw.1, ?_⟩ <;> intro t ht <;> cases ht <;> exact hw.2

/-- The incoming validity bank contains exactly the raw digits of this padded row. -/
theorem validation_loaded {L : Layout k l R} {s : RegisterState R} {n N J B H K : ℕ}
    (i : Fin (paddedBernsteinRowCount k l n N J)) {side : Option Side}
    (h : Loaded L s n N J i.val B H K) (hm : activeMode k l n J i.val = stateMode side) :
    let w := words k l n J i.val
    BernsteinRowValidity.Loaded (L.validation side) (validationStart L (simplexStage L (prepared L s H) K) K side)
      N J (rawLeft k l N w) (rawRight k l N w) (rawDigits k l J w side) := by
  let p := validationStart L (simplexStage L (prepared L s H) K) K side
  have hl := validationStart_literals h side
  obtain ⟨hs, hd⟩ := state_bounds i hm
  have hn : activeMode k l n J i.val ≠ .box := fun he => stateMode_ne_box side (hm.symm.trans he)
  refine ⟨hl.zero_eq, hl.one_eq, hl.two_eq, hl.grid_eq, hl.directions_eq, ?_, ?_, ?_⟩
  · simp only [Layout.validation, Layout.leftDigits, rawLeft, List.map_ofFn, Function.comp_def]
    apply congrArg List.ofFn
    funext j
    exact simplex_from_validationStart h side hn hs (Fin.castAdd (l - 1) j)
  · simp only [Layout.validation, Layout.rightDigits, rawRight, List.map_ofFn, Function.comp_def]
    apply congrArg List.ofFn
    funext j
    exact simplex_from_validationStart h side hn hs (Fin.natAdd (k - 1) j)
  · change (L.directionDigits side).map p.bank = (rawDigits k l J (words k l n J i.val) side).map (fun d : ℕ => (d : ℚ))
    cases side with
    | none => rfl
    | some t =>
      simp only [Layout.directionDigits, rawDigits, rawDirection, Option.map_some, Option.getD_some,
        List.map_ofFn, Function.comp_def]
      apply congrArg List.ofFn
      funext j
      exact direction_digit h t (hd t rfl) j

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation
