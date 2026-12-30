import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowContinuationInputs

/-! # Same-register row decoding, digit unranking, and padded validity -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation

open RationalRegisters

variable {R : Type} [DecidableEq R] [Fintype R] {k l : ℕ}

/-- A real box row always writes the accepting verdict. -/
def boxCode (L : Layout k l R) : List (Instruction R) :=
  [⟨.add, L.validity .one, L.validity .zero, L.validity .verdict⟩]

def boxResult (L : Layout k l R) (s : RegisterState R) : RegisterState R := sequenceResult (boxCode L) s

def bodyResult (L : Layout k l R) (p : RegisterState R) (K : ℕ) : Mode → RegisterState R
  | .box => boxResult L p
  | .plain => BernsteinRowValidity.result (L.validation none) false p
  | .left => BernsteinRowValidity.result (L.validation (some .left)) true (directionStage L .left p K)
  | .right => BernsteinRowValidity.result (L.validation (some .right)) true (directionStage L .right p K)

def Mode.readTag (q : ℚ) : Mode :=
  if q = 0 then .box else if q = 1 then .plain else if q = 2 then .left else .right

theorem Mode.readTag_number (m : Mode) : Mode.readTag (m.number : ℚ) = m := by
  cases m <;> decide

def result (L : Layout k l R) (s : RegisterState R) (H K : ℕ) : RegisterState R :=
  let p := simplexStage L (prepared L s H) K
  bodyResult L p K (Mode.readTag (p.bank (L.rank.row .tag)))

theorem result_active {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) :
    result L s H K = bodyResult L (simplexStage L (prepared L s H) K) K (activeMode k l n J ordinal) := by
  simp only [result, simplex_keeps_rank h .tag, (prepared_outputs h).tag_eq, ← activeMode_number,
    Mode.readTag_number]

omit [Fintype R] in
private theorem box_keeps (L : Layout k l R) (s : RegisterState R) (r : R) (hr : r ∉ Set.range L.validity) :
    (boxResult L s).bank r = s.bank r := by
  apply BernsteinRowValidity.result_other
  intro i hi
  simp only [boxCode, List.mem_singleton] at hi
  subst i
  exact fun he => hr ⟨.verdict, he.symm⟩

omit [DecidableEq R] [Fintype R] in
private theorem guard_outside_validity (L : Layout k l R) (m : Mode) : L.guard m ∉ Set.range L.validity := by
  cases m
  · rintro ⟨c, hc⟩
    exact L.validity_outside_rank c (Or.inl ⟨.tag, hc.symm⟩)
  · intro h
    obtain ⟨c, hc⟩ := h
    exact L.routing_outside_validity .plain ⟨c, hc⟩
  · intro h
    obtain ⟨c, hc⟩ := h
    exact L.routing_outside_validity .left ⟨c, hc⟩
  · intro h
    obtain ⟨c, hc⟩ := h
    exact L.routing_outside_validity .right ⟨c, hc⟩

theorem body_guards {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (m : Mode) :
    GuardWords L.guard (bodyResult L (simplexStage L (prepared L s H) K) K m) (activeMode k l n J ordinal) := by
  intro g
  let p := simplexStage L (prepared L s H) K
  have hGuard := guard_outside_validity L g
  cases m
  · exact (box_keeps L p _ hGuard).trans (simplex_guards h g)
  · exact (BernsteinRowValidity.result_other_register (L.validation none) p false _ hGuard).trans (simplex_guards h g)
  · exact (BernsteinRowValidity.result_other_register (L.validation (some .left))
      (directionStage L .left p K) true _ hGuard).trans (direction_guards h .left g)
  · exact (BernsteinRowValidity.result_other_register (L.validation (some .right))
      (directionStage L .right p K) true _ hGuard).trans (direction_guards h .right g)

private theorem body_keeps {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (m : Mode) {r : R} (hv : r ∉ Set.range L.validity)
    (hd : ∀ t, r ∉ Set.range (L.direction t)) :
    (bodyResult L (simplexStage L (prepared L s H) K) K m).bank r = (simplexStage L (prepared L s H) K).bank r := by
  let p := simplexStage L (prepared L s H) K
  cases m
  · exact box_keeps L p r hv
  · exact BernsteinRowValidity.result_other_register (L.validation none) p false r hv
  · exact (BernsteinRowValidity.result_other_register (L.validation (some .left))
      (directionStage L .left p K) true r hv).trans (direction_keeps h .left (hd .left))
  · exact (BernsteinRowValidity.result_other_register (L.validation (some .right))
      (directionStage L .right p K) true r hv).trans (direction_keeps h .right (hd .right))

private theorem body_rank_keeps {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (m : Mode) (r : BernsteinRowRegisters.Cell) :
    (bodyResult L (simplexStage L (prepared L s H) K) K m).bank (L.rank.row r) =
      (simplexStage L (prepared L s H) K).bank (L.rank.row r) := by
  let p := simplexStage L (prepared L s H) K
  have hv : L.rank.row r ∉ Set.range L.validity := by
    rintro ⟨c, hc⟩
    exact L.validity_outside_rank c (Or.inl ⟨r, hc.symm⟩)
  cases m
  · exact box_keeps L p _ hv
  · exact BernsteinRowValidity.result_other_register (L.validation none) p false _ hv
  · exact (BernsteinRowValidity.result_other_register (L.validation (some .left))
      (directionStage L .left p K) true _ hv).trans (direction_keeps_rank h .left r)
  · exact (BernsteinRowValidity.result_other_register (L.validation (some .right))
      (directionStage L .right p K) true _ hv).trans (direction_keeps_rank h .right r)

/-- Original coefficient and RHS inputs placed outside the view survive every branch. -/
theorem result_preservesOutside {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) {r : R} (hr : r ∉ L.footprint) :
    (result L s H K).bank r = s.bank r := by
  have hrank : r ∉ rankFootprint L.rank := fun he => hr (by simp [Layout.footprint, he])
  have hs : r ∉ Set.range L.simplex := fun he => hr (by simp [Layout.footprint, he])
  have hv : r ∉ Set.range L.validity := fun he => hr (by simp [Layout.footprint, he])
  have hg : r ∉ Set.range L.routing := fun he => hr (by simp [Layout.footprint, he])
  have hd (t : Side) : r ∉ Set.range (L.direction t) := by
    intro he
    have hu : r ∈ ⋃ t, Set.range (L.direction t) := Set.mem_iUnion.mpr ⟨t, he⟩
    exact hr (by simp [Layout.footprint, hu])
  rw [result_active h]
  exact (body_keeps h _ hv hd).trans ((simplex_keeps h hs).trans (prepared_outside h hrank hg))

/-- The returned bank retains the row input and the ranked row address. -/
theorem result_rank_preserved {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) (r : BernsteinRowRegisters.Cell) :
    (result L s H K).bank (L.rank.row r) = (prepared L s H).bank (L.rank.row r) := by
  rw [result_active h]
  exact (body_rank_keeps h _ r).trans (simplex_keeps_rank h r)

theorem result_ordinal {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) : (result L s H K).bank (L.rank.row .ordinal) = (ordinal : ℚ) :=
  (result_rank_preserved h .ordinal).trans ((prepared_rank_readonly h (by decide)).trans h.rank.input.ordinal_eq)

theorem result_ranks {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) : BernsteinRowRegisters.Outputs L.rank.row (result L s H K)
      (words k l n J ordinal) := by
  have hp := prepared_outputs h
  exact ⟨(result_rank_preserved h .tag).trans hp.tag_eq, (result_rank_preserved h .quotient).trans hp.quotient_eq,
    (result_rank_preserved h .remainder).trans hp.remainder_eq,
    (result_rank_preserved h .directionRank).trans hp.localRank_eq⟩

omit [Fintype R] in
private theorem validated_loaded (V : BernsteinRowValidity.Layout R) (p : RegisterState R) (required : Bool)
    {N J : ℕ} {left right direction : List ℕ} (h : BernsteinRowValidity.Loaded V p N J left right direction) :
    BernsteinRowValidity.Loaded V (BernsteinRowValidity.result V required p) N J left right direction := by
  have keep (c : BernsteinRowValidity.Cell) (hc : c ∉ BernsteinRowValidity.writtenCells) :
      (BernsteinRowValidity.result V required p).bank (V.address c) = p.bank (V.address c) := by
    apply BernsteinRowValidity.result_preserves
    intro hm
    obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
    exact hc (V.address.injective he ▸ hd)
  refine ⟨(keep .zero (by decide)).trans h.zero_eq, (keep .one (by decide)).trans h.one_eq,
    (keep .two (by decide)).trans h.two_eq, (keep .grid (by decide)).trans h.grid_eq,
    (keep .directions (by decide)).trans h.directions_eq, ?_, ?_, ?_⟩
  · exact (List.map_congr_left (fun r hr => BernsteinRowValidity.result_other_register V p required r
      (V.left_other r hr))).trans h.left_eq
  · exact (List.map_congr_left (fun r hr => BernsteinRowValidity.result_other_register V p required r
      (V.right_other r hr))).trans h.right_eq
  · exact (List.map_congr_left (fun r hr => BernsteinRowValidity.result_other_register V p required r
      (V.direction_other r hr))).trans h.direction_eq

/-- The final state-row bank still has every raw digit needed by the coefficient and RHS stages. -/
theorem result_validation_loaded {L : Layout k l R} {s : RegisterState R} {n N J B H K : ℕ}
    (i : Fin (paddedBernsteinRowCount k l n N J)) {side : Option Side}
    (h : Loaded L s n N J i.val B H K) (hm : activeMode k l n J i.val = stateMode side) :
    let w := words k l n J i.val
    BernsteinRowValidity.Loaded (L.validation side) (result L s H K)
      N J (rawLeft k l N w) (rawRight k l N w) (rawDigits k l J w side) := by
  have hv := validation_loaded i h hm
  rw [result_active h, hm]
  cases side with
  | none => exact validated_loaded _ _ false hv
  | some t => cases t <;> exact validated_loaded _ _ true hv

/-- The result bit word agrees with the serializer, including every inert padded row. -/
theorem result_verdict {L : Layout k l R} {s : RegisterState R} {n N J B H K : ℕ}
    (solver : KhachiyanBinarySolver) (i : Fin (paddedBernsteinRowCount k l n N J))
    (h : Loaded L s n N J i.val B H K) :
    memory solver (result L s H K) (slot (L.validity .verdict)) =
      encodeRational (if (paddedBernsteinRow i).isSome then 1 else 0) := by
  rw [result_active h]
  cases hm : activeMode k l n J i.val with
  | box =>
    have hb := BernsteinRowValidity.box_accepts i (boxDigitsAt i hm)
    let p := simplexStage L (prepared L s H) K
    have hl := validationStart_literals h none
    have h1 : p.bank (L.validity .one) = 1 := hl.one_eq
    have h0 : p.bank (L.validity .zero) = 0 := hl.zero_eq
    change memory solver (boxResult L p) (slot (L.validity .verdict)) = _
    simp [boxResult, boxCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, h1, h0, hb]
  | plain =>
    exact BernsteinRowValidity.plain_word solver _ _ i (validation_loaded (side := none) i h hm) (stateDigitsAt i (side := none) hm)
  | left =>
    exact BernsteinRowValidity.direction_word solver _ _ i
      (validation_loaded (side := some .left) i h hm) (stateDigitsAt i (side := some .left) hm)
  | right =>
    exact BernsteinRowValidity.direction_word solver _ _ i
      (validation_loaded (side := some .right) i h hm) (stateDigitsAt i (side := some .right) hm)

private def directionRoutine (solver : KhachiyanBinarySolver) (L : Layout k l R) (side : Side) :
    Routine (Alphabet solver R) :=
  (BernsteinUnrankExecution.routine solver (L.direction side)).followedBy
    (BernsteinRowValidity.validationRoutine solver (L.validation (some side)) true)

def bodyRoutine (solver : KhachiyanBinarySolver) (L : Layout k l R) : Mode → Routine (Alphabet solver R)
  | .box => routine solver (boxCode L)
  | .plain => BernsteinRowValidity.validationRoutine solver (L.validation none) false
  | .left => directionRoutine solver L .left
  | .right => directionRoutine solver L .right

def bodyTime (solver : KhachiyanBinarySolver) (L : Layout k l R) (K : ℕ) : Mode → ℕ
  | .box => stepBudget solver (listHeight 1 K) + 1
  | .plain => BernsteinRowValidity.validationTime solver (L.validation none) K
  | .left => BernsteinUnrankExecution.budget solver (k - 1) K +
      BernsteinRowValidity.validationTime solver (L.validation (some .left)) K
  | .right => BernsteinUnrankExecution.budget solver (l - 1) K +
      BernsteinRowValidity.validationTime solver (L.validation (some .right)) K

private def directionInTime (solver : KhachiyanBinarySolver) (L : Layout k l R) (s : RegisterState R)
    {n N J ordinal B H K : ℕ} (h : Loaded L s n N J ordinal B H K) (side : Side) :
    (directionRoutine solver L side).Runs (memory solver (simplexStage L (prepared L s H) K))
      (memory solver (BernsteinRowValidity.result (L.validation (some side)) true
        (directionStage L side (simplexStage L (prepared L s H) K) K)))
      (BernsteinUnrankExecution.budget solver (side.dimension k l) K +
        BernsteinRowValidity.validationTime solver (L.validation (some side)) K) :=
  Routine.followedByInTime _ _ (BernsteinUnrankExecution.inTime solver (L.direction side) (direction_loaded h side))
    (BernsteinRowValidity.validationInTime solver (L.validation (some side)) true _ (direction_fit h side))

def bodyInTime (solver : KhachiyanBinarySolver) (L : Layout k l R) (s : RegisterState R)
    {n N J ordinal B H K : ℕ} (h : Loaded L s n N J ordinal B H K) (m : Mode) :
    let p := simplexStage L (prepared L s H) K
    (bodyRoutine solver L m).Runs (memory solver p) (memory solver (bodyResult L p K m)) (bodyTime solver L K m) := by
  cases m
  · simpa [bodyRoutine, bodyResult, boxResult, bodyTime, boxCode] using
      fixedListInTime solver (boxCode L) _ (simplex_fit h)
  · exact BernsteinRowValidity.validationInTime solver (L.validation none) false _ (simplex_fit h)
  · exact directionInTime solver L s h .left
  · exact directionInTime solver L s h .right

/-- Continuation from a constraint row ordinal to exact raw digits and its physical validity word. -/
def continuationRoutine (solver : KhachiyanBinarySolver) (L : Layout k l R) : Routine (Alphabet solver R) :=
  ((preparationRoutine solver L).followedBy (simplexRoutine solver L)).followedBy
    (dispatch solver L.guard (bodyRoutine solver L))

def continuationTime (solver : KhachiyanBinarySolver) (L : Layout k l R) (B H K : ℕ) : ℕ :=
  (preparationTime solver B H + simplexTime solver k l K) + dispatchBudget (bodyTime solver L K)

def continuationInTime (solver : KhachiyanBinarySolver) (L : Layout k l R) (s : RegisterState R)
    {n N J ordinal B H K : ℕ} (h : Loaded L s n N J ordinal B H K) :
    (continuationRoutine solver L).Runs (memory solver s) (memory solver (result L s H K))
      (continuationTime solver L B H K) := by
  have hBody := dispatchInTime solver L.guard (bodyRoutine solver L) (bodyTime solver L K)
    (activeMode k l n J ordinal) _ _ (simplex_guards h) (body_guards h _) (bodyInTime solver L s h _)
  rw [← result_active h] at hBody
  exact Routine.followedByInTime _ _
    (Routine.followedByInTime _ _ (preparationInTime solver L s h) (simplexInTime solver L s h)) hBody

def continuationHeight (L : Layout k l R) (K : ℕ) : ℕ :=
  listHeight 1 K + BernsteinRowValidity.validationHeight (L.validation none) K +
    BernsteinRowValidity.validationHeight (L.validation (some .left)) K +
    BernsteinRowValidity.validationHeight (L.validation (some .right)) K

theorem result_fit {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) : BankFits (continuationHeight L K) (result L s H K) := by
  rw [result_active h]
  cases activeMode k l n J ordinal
  · have hb : BankFits (listHeight 1 K) (boxResult L (simplexStage L (prepared L s H) K)) :=
      (fixedList_bounds (boxCode L) _ (simplex_fit h)).2
    exact hb.mono (by unfold continuationHeight; omega)
  · exact (BernsteinRowValidity.validation_fits (L.validation none) _ false (simplex_fit h)).mono
      (by unfold continuationHeight; omega)
  · exact (BernsteinRowValidity.validation_fits (L.validation (some .left)) _ true (direction_fit h .left)).mono
      (by unfold continuationHeight; omega)
  · exact (BernsteinRowValidity.validation_fits (L.validation (some .right)) _ true (direction_fit h .right)).mono
      (by unfold continuationHeight; omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation
