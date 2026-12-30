import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowContinuationLayout

/-! # Preparing the row mode and preserving the upstream register view -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation

open RationalRegisters

variable {R : Type} [DecidableEq R] {k l : ℕ}

/-- Prepare the three zero tests for the non-box modes. The box guard is the tag itself. -/
def routeCode (L : Layout k l R) : List (Instruction R) :=
  [⟨.sub, L.rank.row .tag, L.rank.row .one, L.routing .plain⟩,
   ⟨.sub, L.rank.row .tag, L.rank.row .two, L.routing .left⟩,
   ⟨.sub, L.rank.row .tag, L.rank.row .three, L.routing .right⟩]

def routed (L : Layout k l R) (s : RegisterState R) : RegisterState R := sequenceResult (routeCode L) s

def routeHeight (H : ℕ) : ℕ := listHeight 3 (BernsteinRowRegisters.finishHeight H)

def routeTime (solver : KhachiyanBinarySolver) (H : ℕ) : ℕ := 3 * stepBudget solver (routeHeight H) + 1

theorem routed_preserves (L : Layout k l R) (s : RegisterState R) (r : R) (hr : r ∉ Set.range L.routing) :
    (routed L s).bank r = s.bank r := by
  apply BernsteinRowValidity.result_other
  intro i hi
  simp only [routeCode, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact fun he => hr ⟨.plain, he.symm⟩
  · exact fun he => hr ⟨.left, he.symm⟩
  · exact fun he => hr ⟨.right, he.symm⟩

theorem routed_rank_preserves (L : Layout k l R) (s : RegisterState R) (r : BernsteinRowRegisters.Cell) :
    (routed L s).bank (L.rank.row r) = s.bank (L.rank.row r) :=
  routed_preserves L s _ (fun ⟨c, he⟩ => L.routing_outside_rank c (Or.inl ⟨r, he.symm⟩))

theorem routed_guards (L : Layout k l R) (s : RegisterState R) (m : Mode)
    (htag : s.bank (L.rank.row .tag) = (m.number : ℚ)) (h1 : s.bank (L.rank.row .one) = 1)
    (h2 : s.bank (L.rank.row .two) = 2) (h3 : s.bank (L.rank.row .three) = 3) : GuardWords L.guard (routed L s) m := by
  have hne (r : BernsteinRowRegisters.Cell) (g : GuardCell) : L.rank.row r ≠ L.routing g :=
    fun he => L.routing_outside_rank g (Or.inl ⟨r, he⟩)
  intro g
  cases g
  · simpa [Layout.guard, Mode.number, routed_rank_preserves] using htag
  all_goals
    simp [routed, routeCode, Layout.guard, sequenceResult_bank, Instruction.execute, AtanhOperation.eval,
      L.routing.injective.eq_iff, hne, htag, h1, h2, h3, Mode.number]

variable [Fintype R]

/-- The rank decoder reads the saved radix counts, and the unrankers have preloaded bases and reusable width words. -/
structure Loaded (L : Layout k l R) (s : RegisterState R) (n N J ordinal B H K : ℕ) : Prop where
  rank : BernsteinRowRegisters.LoadedRow L.rank s ordinal ((n + 1) ^ ((k - 1) + (l - 1)))
    ((2 * J + 1) ^ (k - 1)) ((2 * J + 1) ^ (l - 1)) B H
  unrankEnough : routeHeight H ≤ K
  simplex : UnrankLiterals L.simplex s (N + 1) K
  direction : ∀ side, UnrankLiterals (L.direction side) s (2 * J + 1) K
  validate : ValidationLiterals L s N J

def prepared (L : Layout k l R) (s : RegisterState R) (H : ℕ) : RegisterState R :=
  routed L (BernsteinRowRegisters.decoderResult L.rank s H)

/-- The numeric tags used to select the four guarded row continuations are all in range. -/
theorem rowWords_tag_lt (columns leftCount rightCount ordinal : ℕ) :
    (BernsteinRowRegisters.rowWords columns leftCount rightCount ordinal).tag < 4 := by
  simp only [BernsteinRowRegisters.rowWords]
  split
  · simp
  · simp only [BernsteinRowRegisters.stateTag]
    split
    · simp
    · split <;> simp

def words (k l n J ordinal : ℕ) : BernsteinRowRegisters.RowWords :=
  BernsteinRowRegisters.rowWords ((n + 1) ^ ((k - 1) + (l - 1))) ((2 * J + 1) ^ (k - 1))
    ((2 * J + 1) ^ (l - 1)) ordinal

def activeMode (k l n J ordinal : ℕ) : Mode := Mode.ofNumber (words k l n J ordinal).tag

theorem activeMode_number (k l n J ordinal : ℕ) : (activeMode k l n J ordinal).number = (words k l n J ordinal).tag :=
  Mode.number_ofNumber (rowWords_tag_lt ..)

theorem prepared_outputs {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) : BernsteinRowRegisters.Outputs L.rank.row (prepared L s H)
      (words k l n J ordinal) := by
  have ho := BernsteinRowRegisters.decoder_outputs h.rank
  exact ⟨(routed_rank_preserves L _ .tag).trans ho.tag_eq,
    (routed_rank_preserves L _ .quotient).trans ho.quotient_eq,
    (routed_rank_preserves L _ .remainder).trans ho.remainder_eq,
    (routed_rank_preserves L _ .directionRank).trans ho.localRank_eq⟩

theorem prepared_outside {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) {r : R} (hr : r ∉ rankFootprint L.rank) (hg : r ∉ Set.range L.routing) :
    (prepared L s H).bank r = s.bank r :=
  (routed_preserves L _ r hg).trans (BernsteinRowRegisters.decoder_preservesOutside h.rank
    (fun hx => hr (Or.inl hx)) (fun hx => hr (Or.inr hx)))

theorem prepared_rank_readonly {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) {c : BernsteinRowRegisters.Cell}
    (hc : c ∉ [.offset, .dividend, .divisor, .quotient, .remainder, .tag, .directionRank, .leftOffset, .rightOffset]) :
    (prepared L s H).bank (L.rank.row c) = s.bank (L.rank.row c) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
  have hSetup : (BernsteinRowRegisters.setup L.rank.row s).bank (L.rank.row c) = s.bank (L.rank.row c) := by
    apply BernsteinRowRegisters.setup_preserves
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, L.rank.row.injective.eq_iff]
    tauto
  have hIndex := BernsteinIndexExecution.result_preservesOutside h.rank.euclidean (L.rank.row c) (fun f he =>
    (L.rank.other (r := c) (by tauto) (by tauto) (by tauto) (by tauto)) ⟨f, he.symm⟩)
  have hFinish := BernsteinRowRegisters.finish_preserves L.rank.row
    (BernsteinIndexExecution.result L.rank.euclidean (BernsteinRowRegisters.setup L.rank.row s) H)
    (L.rank.row c) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, L.rank.row.injective.eq_iff]
      tauto)
  exact (routed_rank_preserves L _ c).trans (hFinish.trans (hIndex.trans hSetup))

theorem prepared_guards {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) : GuardWords L.guard (prepared L s H) (activeMode k l n J ordinal) := by
  have ht := (BernsteinRowRegisters.decoder_outputs h.rank).tag_eq
  apply routed_guards
  · rw [activeMode_number]
    exact ht
  · have hh := prepared_rank_readonly h (c := .one) (by decide)
    exact (routed_rank_preserves L _ .one).symm.trans (hh.trans h.rank.input.one_eq)
  · have hh := prepared_rank_readonly h (c := .two) (by decide)
    exact (routed_rank_preserves L _ .two).symm.trans (hh.trans h.rank.input.two_eq)
  · have hh := prepared_rank_readonly h (c := .three) (by decide)
    exact (routed_rank_preserves L _ .three).symm.trans (hh.trans h.rank.input.three_eq)

theorem prepared_fit {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) : BankFits K (prepared L s H) :=
  ((fixedList_bounds (routeCode L) _ (BernsteinRowRegisters.decoder_fits h.rank)).2).mono h.unrankEnough

theorem prepared_simplex {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) : UnrankLiterals L.simplex (prepared L s H) (N + 1) K :=
  h.simplex.congr (fun f hf => prepared_outside h (L.simplex_outside_rank f hf)
    (fun ⟨c, he⟩ => L.routing_outside_simplex c ⟨f, he.symm⟩))

theorem prepared_direction {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (side : Side) :
    UnrankLiterals (L.direction side) (prepared L s H) (2 * J + 1) K :=
  (h.direction side).congr (fun f hf => prepared_outside h (L.direction_outside_rank side f hf)
    (fun ⟨c, he⟩ => L.routing_outside_direction side c ⟨f, he.symm⟩))

theorem prepared_validation {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) : ValidationLiterals L (prepared L s H) N J :=
  h.validate.congr (fun c => prepared_outside h (L.validity_outside_rank c)
    (fun ⟨f, he⟩ => L.routing_outside_validity f ⟨c, he.symm⟩))

def preparationRoutine (solver : KhachiyanBinarySolver) (L : Layout k l R) : Routine (Alphabet solver R) :=
  (BernsteinRowRegisters.decoderRoutine solver L.rank).followedBy (routine solver (routeCode L))

def preparationTime (solver : KhachiyanBinarySolver) (B H : ℕ) : ℕ :=
  BernsteinRowRegisters.decoderTime solver B H + routeTime solver H

def preparationInTime (solver : KhachiyanBinarySolver) (L : Layout k l R) (s : RegisterState R)
    {n N J ordinal B H K : ℕ} (h : Loaded L s n N J ordinal B H K) :
    (preparationRoutine solver L).Runs (memory solver s) (memory solver (prepared L s H))
      (preparationTime solver B H) :=
  Routine.followedByInTime _ _ (BernsteinRowRegisters.decoderInTime solver L.rank s h.rank)
    (fixedListInTime solver (routeCode L) _ (BernsteinRowRegisters.decoder_fits h.rank))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation
