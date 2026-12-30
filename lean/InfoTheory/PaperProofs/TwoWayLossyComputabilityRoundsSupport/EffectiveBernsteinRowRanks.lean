import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowRegisterStages
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPSerialization

/-! # Exact padded row metadata and its canonical register representation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowRegisters

open RationalRegisters

/-- The four output cells contain the row tag, both Euclidean outputs and the local direction rank. -/
structure RowWords where
  tag : ℕ
  quotient : ℕ
  remainder : ℕ
  localRank : ℕ

def rowWords (columns leftCount rightCount ordinal : ℕ) : RowWords :=
  let directions := 1 + (leftCount + rightCount)
  let numerator := rowDividend ordinal columns
  let divisor := rowDivisor ordinal columns directions
  let q := numerator / divisor
  let r := numerator % divisor
  if ordinal < 2 * columns then ⟨0, q, r, 0⟩
  else ⟨stateTag leftCount r, q, r, localDirectionRank leftCount r⟩

/-- Box sign is the quotient. State row directions use the result tag and local rank. -/
def RowWords.ranks (w : RowWords) : PaddedBernsteinRanks :=
  match w.tag with
  | 0 => .box (decide (w.quotient = 1)) w.remainder
  | 1 => .state w.quotient .plain
  | 2 => .state w.quotient (.left w.localRank)
  | _ => .state w.quotient (.right w.localRank)

theorem rowWords_ranks (columns leftCount rightCount ordinal : ℕ) :
    (rowWords columns leftCount rightCount ordinal).ranks =
      decodePaddedBernsteinRanks columns leftCount rightCount ordinal := by
  by_cases hbox : ordinal < 2 * columns
  · simp [rowWords, RowWords.ranks, rowDividend, rowDivisor, decodePaddedBernsteinRanks, hbox]
  · let r := (ordinal - 2 * columns) % (1 + (leftCount + rightCount))
    simp only [rowWords, decodePaddedBernsteinRanks, rowDividend, rowDivisor, if_neg hbox]
    change (RowWords.mk (stateTag leftCount r) _ r (localDirectionRank leftCount r)).ranks =
      .state _ (decodePaddedBernsteinDirection leftCount r)
    by_cases hz : r = 0
    · simp [stateTag, RowWords.ranks, decodePaddedBernsteinDirection, hz]
    · by_cases hl : r ≤ leftCount <;>
        simp [stateTag, localDirectionRank, RowWords.ranks, decodePaddedBernsteinDirection, hz, hl]

theorem rowWords_exact {k l n N J : ℕ} (i : Fin (paddedBernsteinRowCount k l n N J)) :
    (rowWords ((n + 1) ^ ((k - 1) + (l - 1))) ((2 * J + 1) ^ (k - 1))
      ((2 * J + 1) ^ (l - 1)) i.val).ranks = paddedBernsteinRanksAt i :=
  (rowWords_ranks _ _ _ _).trans (decodePaddedBernsteinRanks_eq i)

/-- Each rank has the input bound needed by its mixed-radix coordinate decoder. -/
def RowWords.Within (w : RowWords) (columns simplexCount leftCount rightCount : ℕ) : Prop :=
  match w.tag with
  | 0 => w.quotient < 2 ∧ w.remainder < columns
  | 1 => w.quotient < simplexCount ∧ w.remainder = 0
  | 2 => w.quotient < simplexCount ∧ w.localRank < leftCount
  | 3 => w.quotient < simplexCount ∧ w.localRank < rightCount
  | _ => False

theorem rowWords_within {columns simplexCount leftCount rightCount ordinal : ℕ}
    (hcolumns : 0 < columns)
    (hi : ordinal < 2 * columns + simplexCount * (1 + (leftCount + rightCount))) :
    (rowWords columns leftCount rightCount ordinal).Within columns simplexCount leftCount rightCount := by
  by_cases hb : ordinal < 2 * columns
  · simpa [rowWords, rowDividend, rowDivisor, RowWords.Within, hb] using
      And.intro ((Nat.div_lt_iff_lt_mul hcolumns).mpr hb) (Nat.mod_lt ordinal hcolumns)
  · let offset := ordinal - 2 * columns
    let directions := 1 + (leftCount + rightCount)
    let r := offset % directions
    have hd : 0 < directions := by unfold directions; omega
    have hoff : offset < simplexCount * directions := by unfold offset directions; omega
    have hq := (Nat.div_lt_iff_lt_mul hd).mpr hoff
    have hr : r < directions := Nat.mod_lt offset hd
    simp only [rowWords, rowDividend, rowDivisor, if_neg hb]
    change (RowWords.mk (stateTag leftCount r) (offset / directions) r (localDirectionRank leftCount r)).Within
      columns simplexCount leftCount rightCount
    by_cases hz : r = 0
    · simp [RowWords.Within, stateTag, hz, hq]
    · by_cases hl : r ≤ leftCount
      · have hn : r - 1 < leftCount := by omega
        simp [RowWords.Within, stateTag, localDirectionRank, hz, hl, hq, hn]
      · have hn : r - (1 + leftCount) < rightCount := by unfold directions at hr; omega
        simp [RowWords.Within, stateTag, localDirectionRank, hz, hl, hq, hn]

theorem rowWords_serializer_within {k l n N J : ℕ} (i : Fin (paddedBernsteinRowCount k l n N J)) :
    let d := (k - 1) + (l - 1)
    let columns := (n + 1) ^ d
    let X := (2 * J + 1) ^ (k - 1)
    let Y := (2 * J + 1) ^ (l - 1)
    (rowWords columns X Y i.val).Within columns ((N + 1) ^ d) X Y :=
  rowWords_within (by positivity) i.isLt

variable {R : Type} [DecidableEq R]

/-- The endpoint has an exact canonical word on each of the four published output cells. -/
structure Outputs (a : Address (R := R)) (s : RegisterState R) (w : RowWords) : Prop where
  tag_eq : s.bank (a .tag) = w.tag
  quotient_eq : s.bank (a .quotient) = w.quotient
  remainder_eq : s.bank (a .remainder) = w.remainder
  localRank_eq : s.bank (a .directionRank) = w.localRank

theorem Outputs.words {a : Address (R := R)} {s : RegisterState R} {w : RowWords}
    (h : Outputs a s w) (solver : KhachiyanBinarySolver) :
    memory solver s (slot (a .tag)) = encodeRational (w.tag : ℚ) ∧
    memory solver s (slot (a .quotient)) = encodeRational (w.quotient : ℚ) ∧
    memory solver s (slot (a .remainder)) = encodeRational (w.remainder : ℚ) ∧
    memory solver s (slot (a .directionRank)) = encodeRational (w.localRank : ℚ) := by
  simp only [memory_slot, h.tag_eq, h.quotient_eq, h.remainder_eq, h.localRank_eq, and_self]

/-- The Euclidean call shares four persistent cells and has a separate workspace. -/
structure EuclideanLayout (W : Type) (R : Type) where
  row : Address (R := R)
  euclidean : W ⊕ Fin 4 ↪ R
  input_eq : euclidean (.inr 0) = row .dividend
  divisor_eq : euclidean (.inr 1) = row .divisor
  quotient_eq : euclidean (.inr 2) = row .quotient
  remainder_eq : euclidean (.inr 3) = row .remainder
  workspace_other : ∀ w r, euclidean (.inl w) ≠ row r

/-- All row cells outside the four Euclidean data cells lie outside the physical call. -/
theorem EuclideanLayout.other {W : Type} (L : EuclideanLayout W R) {r : Cell}
    (hi : r ≠ .dividend) (hd : r ≠ .divisor) (hq : r ≠ .quotient) (hr : r ≠ .remainder) :
    L.row r ∉ Set.range L.euclidean := by
  rintro ⟨w | i, h⟩
  · exact L.workspace_other w r h
  · fin_cases i
    · exact hi (L.row.injective (h.symm.trans L.input_eq))
    · exact hd (L.row.injective (h.symm.trans L.divisor_eq))
    · exact hq (L.row.injective (h.symm.trans L.quotient_eq))
    · exact hr (L.row.injective (h.symm.trans L.remainder_eq))

theorem EuclideanLayout.setup_workspace {W : Type} (L : EuclideanLayout W R)
    (s : RegisterState R) (w : W) :
    (setup L.row s).bank (L.euclidean (.inl w)) = s.bank (L.euclidean (.inl w)) :=
  setup_preserves L.row s _ (by simp [L.workspace_other])

/-- The exact linkage required of the Euclidean stage, stated as an observation of its endpoint. -/
structure EuclideanOutput (a : Address (R := R)) (before after : RegisterState R)
    (numerator divisor : ℕ) : Prop where
  quotient_eq : after.bank (a .quotient) = (numerator / divisor : ℕ)
  remainder_eq : after.bank (a .remainder) = (numerator % divisor : ℕ)
  preserves : ∀ r : Cell, r ≠ .quotient → r ≠ .remainder →
    after.bank (a r) = before.bank (a r)

theorem EuclideanLayout.endpoint {W : Type} (L : EuclideanLayout W R)
    {before after : RegisterState R} {numerator divisor : ℕ}
    (hq : after.bank (L.euclidean (.inr 2)) = (numerator / divisor : ℕ))
    (hr : after.bank (L.euclidean (.inr 3)) = (numerator % divisor : ℕ))
    (hn : after.bank (L.euclidean (.inr 0)) = before.bank (L.euclidean (.inr 0)))
    (hd : after.bank (L.euclidean (.inr 1)) = before.bank (L.euclidean (.inr 1)))
    (hkeep : ∀ r, r ∉ Set.range L.euclidean → after.bank r = before.bank r) :
    EuclideanOutput L.row before after numerator divisor := by
  refine ⟨by simpa only [L.quotient_eq] using hq, by simpa only [L.remainder_eq] using hr, ?_⟩
  intro r hqr hrr
  by_cases hi : r = .dividend
  · subst r
    simpa only [L.input_eq] using hn
  · by_cases hj : r = .divisor
    · subst r
      simpa only [L.divisor_eq] using hd
    · exact hkeep _ (L.other hi hj hqr hrr)

theorem finish_outputs (a : Address (R := R)) (s after : RegisterState R)
    {ordinal columns leftCount rightCount : ℕ}
    (h : Inputs a s ordinal columns leftCount (1 + (leftCount + rightCount)))
    (hdiv : EuclideanOutput a (setup a s) after (rowDividend ordinal columns)
      (rowDivisor ordinal columns (1 + (leftCount + rightCount)))) :
    Outputs a (finish a after) (rowWords columns leftCount rightCount ordinal) := by
  obtain ⟨hoff, _, _, htag, hlocal⟩ := setup_values a s h
  have hoff' := (hdiv.preserves .offset (by decide) (by decide)).trans hoff
  have htag' := (hdiv.preserves .tag (by decide) (by decide)).trans htag
  have hlocal' := (hdiv.preserves .directionRank (by decide) (by decide)).trans hlocal
  have pass (r : Cell) (hr : r ∉ [.offset, .dividend, .divisor, .tag, .directionRank, .quotient, .remainder]) :
      after.bank (a r) = s.bank (a r) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hdiv.preserves r (by tauto) (by tauto)]
    apply setup_preserves
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, a.injective.eq_iff]
    tauto
  have hq := (finish_preserves a after (a .quotient) (by simp [a.injective.eq_iff])).trans hdiv.quotient_eq
  have hr := (finish_preserves a after (a .remainder) (by simp [a.injective.eq_iff])).trans hdiv.remainder_eq
  have hnonnegative : 0 ≤ after.bank (a .offset) ↔ 2 * columns ≤ ordinal := by
    rw [hoff', sub_nonneg]
    exact_mod_cast (Iff.rfl : (2 * columns ≤ ordinal) ↔ (2 * columns ≤ ordinal))
  by_cases hbox : ordinal < 2 * columns
  · have hn : ¬ 0 ≤ after.bank (a .offset) := fun hp => (not_le_of_gt hbox) (hnonnegative.mp hp)
    exact ⟨by simpa [finish, rowWords, hn, hbox] using htag',
      by simpa only [rowWords, if_pos hbox] using hq,
      by simpa only [rowWords, if_pos hbox] using hr,
      by simpa [finish, rowWords, hn, hbox] using hlocal'⟩
  · have hp := hnonnegative.mpr (Nat.le_of_not_gt hbox)
    have hd := chooseDirection_values a after ((pass .leftCount (by decide)).trans h.leftCount_eq)
      hdiv.remainder_eq ((pass .zero (by decide)).trans h.zero_eq)
      ((pass .one (by decide)).trans h.one_eq) ((pass .two (by decide)).trans h.two_eq)
      ((pass .three (by decide)).trans h.three_eq) (by simpa [hbox] using htag') hlocal'
    exact ⟨by simpa only [finish, rowWords, if_pos hp, if_neg hbox] using hd.1,
      by simpa only [rowWords, if_neg hbox] using hq,
      by simpa only [rowWords, if_neg hbox] using hr,
      by simpa only [finish, rowWords, if_pos hp, if_neg hbox] using hd.2⟩

section Timing

variable [Fintype R]

/-- The preparation, quotient/remainder and final row classification share one physical bank. -/
def rowRoutine (solver : KhachiyanBinarySolver) (a : Address (R := R))
    (euclidean : Routine (Alphabet solver R)) : Routine (Alphabet solver R) :=
  ((setupRoutine solver a).followedBy euclidean).followedBy (finishRoutine solver a)

def rowTime (solver : KhachiyanBinarySolver) (B divisionTime H : ℕ) : ℕ :=
  setupTime solver B + divisionTime + finishTime solver H

/-- The Euclidean routine is inserted between two explicitly bounded register programs. -/
def rowInTime (solver : KhachiyanBinarySolver) (a : Address (R := R))
    (euclidean : Routine (Alphabet solver R)) (start after : RegisterState R)
    {B divisionTime H : ℕ} (hstart : BankFits B start) (hafter : BankFits H after)
    (hdiv : euclidean.Runs (memory solver (setup a start)) (memory solver after) divisionTime) :
    (rowRoutine solver a euclidean).Runs (memory solver start) (memory solver (finish a after))
      (rowTime solver B divisionTime H) :=
  Routine.followedByInTime _ _
    (Routine.followedByInTime _ _ (setupInTime solver a start hstart) hdiv)
    (finishInTime solver a after hafter)

end Timing

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowRegisters
