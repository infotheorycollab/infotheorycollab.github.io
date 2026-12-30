import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowContinuationRoute

/-! # Shared-bank simplex and direction unranking for the row continuation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation

open RationalRegisters

variable {R : Type} [DecidableEq R] [Fintype R] {k l : ℕ}

/-- Boxes bypass simplex unranking. Every state row unpacks the same number of simplex digits. -/
def simplexStage (L : Layout k l R) (p : RegisterState R) (K : ℕ) : RegisterState R :=
  if 0 < p.bank (L.rank.row .tag) then BernsteinUnrankExecution.result L.simplex p K else p

def simplexRoutine (solver : KhachiyanBinarySolver) (L : Layout k l R) : Routine (Alphabet solver R) :=
  PositiveGuard.routine (BernsteinUnrankExecution.routine solver L.simplex) (slot (L.rank.row .tag)) (Equiv.refl Bool)

def simplexTime (solver : KhachiyanBinarySolver) (k l K : ℕ) : ℕ :=
  BernsteinUnrankExecution.budget solver ((k - 1) + (l - 1)) K + 3

theorem simplex_loaded {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) : BernsteinUnrankExecution.Loaded L.simplex (prepared L s H)
      (words k l n J ordinal).quotient (N + 1) K :=
  (prepared_simplex h).loaded (prepared_fit h) (by simpa only [L.simplex_rank] using (prepared_outputs h).quotient_eq)

private theorem unrank_rank_keeps {d m B n : ℕ} {e : BernsteinUnrankExecution.Field d ↪ R}
    {a : BernsteinRowRegisters.Address (R := R)} {s : RegisterState R} {c : BernsteinRowRegisters.Cell}
    (h : BernsteinUnrankExecution.Loaded e s n m B) (rankAlias : e BernsteinUnrankExecution.rank = a c)
    (houtside : ∀ f, f ≠ BernsteinUnrankExecution.rank → e f ∉ Set.range a)
    (r : BernsteinRowRegisters.Cell) : (BernsteinUnrankExecution.result e s B).bank (a r) = s.bank (a r) := by
  by_cases hr : r = c
  · subst r
    rw [← rankAlias, BernsteinUnrankExecution.result_rank h, h.rank_eq]
  · apply BernsteinUnrankExecution.result_preservesOutside h
    intro f he
    by_cases hf : f = BernsteinUnrankExecution.rank
    · exact hr (a.injective (he.trans (by simpa [hf] using rankAlias)))
    · exact houtside f hf ⟨r, he⟩

theorem simplex_keeps_rank {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (r : BernsteinRowRegisters.Cell) :
    (simplexStage L (prepared L s H) K).bank (L.rank.row r) = (prepared L s H).bank (L.rank.row r) := by
  simp only [simplexStage]
  split
  · exact unrank_rank_keeps (simplex_loaded h) L.simplex_rank
      (fun f hf he => L.simplex_outside_rank f hf (Or.inl he)) r
  · rfl

theorem simplex_keeps {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) {r : R} (hr : r ∉ Set.range L.simplex) :
    (simplexStage L (prepared L s H) K).bank r = (prepared L s H).bank r := by
  simp only [simplexStage]
  split
  · exact BernsteinUnrankExecution.result_preservesOutside (simplex_loaded h) r (fun f hf => hr ⟨f, hf.symm⟩)
  · rfl

theorem simplex_fit {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) : BankFits K (simplexStage L (prepared L s H) K) := by
  simp only [simplexStage]
  split
  · have hw := BernsteinUnrankExecution.result_width (simplex_loaded h)
    exact ⟨hw.1, hw.2⟩
  · exact prepared_fit h

theorem simplex_guards {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) : GuardWords L.guard (simplexStage L (prepared L s H) K)
      (activeMode k l n J ordinal) := by
  intro m
  have he : (simplexStage L (prepared L s H) K).bank (L.guard m) = (prepared L s H).bank (L.guard m) := by
    cases m
    · exact simplex_keeps_rank h .tag
    · exact simplex_keeps h (L.routing_outside_simplex .plain)
    · exact simplex_keeps h (L.routing_outside_simplex .left)
    · exact simplex_keeps h (L.routing_outside_simplex .right)
  exact he.trans (prepared_guards h m)

def simplexInTime (solver : KhachiyanBinarySolver) (L : Layout k l R) (s : RegisterState R)
    {n N J ordinal B H K : ℕ} (h : Loaded L s n N J ordinal B H K) :
    (simplexRoutine solver L).Runs (memory solver (prepared L s H)) (memory solver (simplexStage L (prepared L s H) K))
      (simplexTime solver k l K) := by
  let p := prepared L s H
  have run := PositiveGuard.inTime (BernsteinUnrankExecution.routine solver L.simplex)
    (slot (L.rank.row .tag)) (Equiv.refl Bool) (q := p.bank (L.rank.row .tag))
    (by simp [p]) (fun _ => BernsteinUnrankExecution.inTime solver L.simplex (simplex_loaded h))
  change (simplexRoutine solver L).Runs (memory solver p)
    (memory solver (if 0 < p.bank (L.rank.row .tag) then BernsteinUnrankExecution.result L.simplex p K else p)) _
  by_cases hg : 0 < p.bank (L.rank.row .tag) <;> simpa [simplexRoutine, simplexTime, hg] using run

/-- An addressed row's direction digits occupy the selected side's canonical slots. -/
def directionStage (L : Layout k l R) (side : Side) (p : RegisterState R) (K : ℕ) : RegisterState R :=
  BernsteinUnrankExecution.result (L.direction side) p K

theorem direction_loaded {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (side : Side) :
    BernsteinUnrankExecution.Loaded (L.direction side) (simplexStage L (prepared L s H) K)
      (words k l n J ordinal).localRank (2 * J + 1) K := by
  have hl := (prepared_direction h side).congr (fun f _ => simplex_keeps h (L.direction_outside_simplex side f))
  apply hl.loaded (simplex_fit h)
  rw [L.direction_rank, simplex_keeps_rank h .directionRank, (prepared_outputs h).localRank_eq]

theorem direction_keeps_rank {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (side : Side) (r : BernsteinRowRegisters.Cell) :
    (directionStage L side (simplexStage L (prepared L s H) K) K).bank (L.rank.row r) =
      (simplexStage L (prepared L s H) K).bank (L.rank.row r) :=
  unrank_rank_keeps (direction_loaded h side) (L.direction_rank side)
    (fun f hf he => L.direction_outside_rank side f hf (Or.inl he)) r

theorem direction_keeps {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (side : Side) {r : R} (hr : r ∉ Set.range (L.direction side)) :
    (directionStage L side (simplexStage L (prepared L s H) K) K).bank r = (simplexStage L (prepared L s H) K).bank r :=
  BernsteinUnrankExecution.result_preservesOutside (direction_loaded h side) r (fun f hf => hr ⟨f, hf.symm⟩)

theorem direction_fit {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (side : Side) :
    BankFits K (directionStage L side (simplexStage L (prepared L s H) K) K) :=
  let hw := BernsteinUnrankExecution.result_width (direction_loaded h side)
  ⟨hw.1, hw.2⟩

theorem direction_guards {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (side : Side) :
    GuardWords L.guard (directionStage L side (simplexStage L (prepared L s H) K) K) (activeMode k l n J ordinal) := by
  intro m
  have he : (directionStage L side (simplexStage L (prepared L s H) K) K).bank (L.guard m) =
      (simplexStage L (prepared L s H) K).bank (L.guard m) := by
    cases m
    · exact direction_keeps_rank h side .tag
    · exact direction_keeps h side (L.routing_outside_direction side .plain)
    · exact direction_keeps h side (L.routing_outside_direction side .left)
    · exact direction_keeps h side (L.routing_outside_direction side .right)
  exact he.trans (simplex_guards h m)

private theorem positive_of_state {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (hm : activeMode k l n J ordinal ≠ .box) :
    0 < (prepared L s H).bank (L.rank.row .tag) := by
  rw [(prepared_outputs h).tag_eq, ← activeMode_number]
  cases he : activeMode k l n J ordinal <;> simp_all [Mode.number]

/-- For state rows the simplex words are the fixed-radix digits of the exact raw simplex rank. -/
theorem simplex_digit {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (hm : activeMode k l n J ordinal ≠ .box)
    (hb : (words k l n J ordinal).quotient < (N + 1) ^ ((k - 1) + (l - 1)))
    (i : Fin ((k - 1) + (l - 1))) :
    (simplexStage L (prepared L s H) K).bank (L.simplexDigit i) =
      ((paddedCoordinateDigitsAt N ((k - 1) + (l - 1)) (words k l n J ordinal).quotient i).val : ℚ) := by
  let rank : Fin ((N + 1) ^ ((k - 1) + (l - 1))) := ⟨(words k l n J ordinal).quotient, hb⟩
  have he := BernsteinUnrankExecution.result_digit_fin (n := rank) (simplex_loaded h) i
  change (if 0 < (prepared L s H).bank (L.rank.row .tag) then
    BernsteinUnrankExecution.result L.simplex (prepared L s H) K else prepared L s H).bank (L.simplexDigit i) =
    ((paddedCoordinateDigitsAt N ((k - 1) + (l - 1)) rank.val i).val : ℚ)
  rw [ite_eq_left (positive_of_state h hm), paddedCoordinateDigitsAt_fin]
  exact he

theorem direction_digit {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (side : Side)
    (hb : (words k l n J ordinal).localRank < (2 * J + 1) ^ side.dimension k l)
    (i : Fin (side.dimension k l)) :
    (directionStage L side (simplexStage L (prepared L s H) K) K).bank (L.directionDigit side i) =
      ((paddedCoordinateDigitsAt (2 * J) (side.dimension k l) (words k l n J ordinal).localRank i).val : ℚ) := by
  let rank : Fin ((2 * J + 1) ^ side.dimension k l) := ⟨(words k l n J ordinal).localRank, hb⟩
  change _ = ((paddedCoordinateDigitsAt (2 * J) (side.dimension k l) rank.val i).val : ℚ)
  rw [paddedCoordinateDigitsAt_fin]
  exact BernsteinUnrankExecution.result_digit_fin (n := rank) (direction_loaded h side) i

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation
