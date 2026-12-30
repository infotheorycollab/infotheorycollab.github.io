import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPFlatFieldRanks
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPFlatFieldStages
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinIndexExecution

/-! # Timed outer addressing of every flat LP field -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPFlatField

open RationalRegisters
open BernsteinIndexExecution (IndexField)

variable {R : Type} [DecidableEq R]

/-- The index routine shares the offset, stride, row and column cells. -/
structure Layout (R : Type) where
  address : Address R
  index : IndexField ↪ R
  offset_eq : index (.inr 0) = address .offset
  stride_eq : index (.inr 1) = address .stride
  row_eq : index (.inr 2) = address .row
  column_eq : index (.inr 3) = address .column
  workspace_other : ∀ f c, index (.inl f) ≠ address c

omit [DecidableEq R] in
theorem Layout.other (L : Layout R) {c : Cell} (hOffset : c ≠ .offset) (hStride : c ≠ .stride)
    (hRow : c ≠ .row) (hColumn : c ≠ .column) : L.address c ∉ Set.range L.index := by
  rintro ⟨f | i, h⟩
  · exact L.workspace_other f c h
  · fin_cases i
    · exact hOffset (L.address.injective (h.symm.trans L.offset_eq))
    · exact hStride (L.address.injective (h.symm.trans L.stride_eq))
    · exact hRow (L.address.injective (h.symm.trans L.row_eq))
    · exact hColumn (L.address.injective (h.symm.trans L.column_eq))

/-- The width and constants of the Euclidean workspace are already installed. -/
structure Loaded (L : Layout R) (s : RegisterState R) (columnCount ordinal B H : ℕ) : Prop where
  input : Inputs L.address s columnCount ordinal
  fits : BankFits B s
  enough : prepareHeight B ≤ H
  width_eq : s.bank (L.index (.inl DyadicRounding.heightField)) = (H : ℚ)
  precision_eq : s.bank (L.index (.inl DyadicRounding.precisionField)) = 0
  zero_eq : s.bank (L.index (.inl (.inl (.inl .zero)))) = 0
  one_eq : s.bank (L.index (.inl (.inl (.inl .one)))) = 1
  two_eq : s.bank (L.index (.inl (.inl (.inl .two)))) = 2

private theorem prepared_constraint {a : Address R} {s : RegisterState R} {columnCount ordinal : ℕ}
    (h : Inputs a s columnCount ordinal) :
    0 ≤ (prepared a s).bank (a .offset) ↔ columnCount ≤ ordinal := by
  rw [(prepared_values a s h).1, sub_nonneg]
  exact_mod_cast (Iff.rfl : (columnCount ≤ ordinal) ↔ (columnCount ≤ ordinal))

private theorem workspace_preserved (L : Layout R) (s : RegisterState R) (f : DyadicRounding.InputField) :
    (prepared L.address s).bank (L.index (.inl f)) = s.bank (L.index (.inl f)) :=
  prepared_preserves L.address s _ (by simp [L.workspace_other])

private theorem flat_preserved (L : Layout R) (s : RegisterState R) {c : Cell}
    (hc : c ∉ [.offset, .stride, .row, .column, .tag]) :
    (prepared L.address s).bank (L.address c) = s.bank (L.address c) :=
  prepared_preserves L.address s _ (by simpa [L.address.injective.eq_iff] using hc)

private theorem index_loaded {L : Layout R} {s : RegisterState R} {columnCount ordinal B H : ℕ}
    (h : Loaded L s columnCount ordinal B H) (hn : columnCount ≤ ordinal) :
    BernsteinIndexExecution.Loaded L.index (prepared L.address s) (ordinal - columnCount) (columnCount + 1) H := by
  obtain ⟨hoff, hstride, _, _, _⟩ := prepared_values L.address s h.input
  have hf := (prepare_fits L.address s h.fits).mono h.enough
  refine ⟨?_, by simpa only [BernsteinIndexExecution.divisor, L.stride_eq] using hstride,
    (workspace_preserved L s _).trans h.precision_eq, (workspace_preserved L s _).trans h.width_eq,
    (workspace_preserved L s _).trans h.zero_eq, (workspace_preserved L s _).trans h.one_eq,
    (workspace_preserved L s _).trans h.two_eq, ⟨hf.values, hf.held⟩⟩
  simpa only [BernsteinIndexExecution.numerator, L.offset_eq, Nat.cast_sub hn] using hoff

variable [Fintype R]

/-- The exact endpoint when the field ordinal belongs to the constraint block. -/
def constraintResult (L : Layout R) (p : RegisterState R) (H : ℕ) : RegisterState R :=
  tagged L.address (BernsteinIndexExecution.result L.index p H)

def result (L : Layout R) (s : RegisterState R) (H : ℕ) : RegisterState R :=
  let p := prepared L.address s
  if 0 ≤ p.bank (L.address .offset) then constraintResult L p H else p

structure Outputs (L : Layout R) (s : RegisterState R) (w : Words) : Prop where
  tag_eq : s.bank (L.address .tag) = w.tag
  row_eq : s.bank (L.address .row) = w.row
  column_eq : s.bank (L.address .column) = w.column

omit [DecidableEq R] [Fintype R] in
theorem Outputs.canonical (solver : KhachiyanBinarySolver) {L : Layout R} {s : RegisterState R} {w : Words}
    (h : Outputs L s w) :
    memory solver s (slot (L.address .tag)) = encodeRational (w.tag : ℚ) ∧
    memory solver s (slot (L.address .row)) = encodeRational (w.row : ℚ) ∧
    memory solver s (slot (L.address .column)) = encodeRational (w.column : ℚ) := by
  simp [h.tag_eq, h.row_eq, h.column_eq]

private theorem after_index_preserves {L : Layout R} {p : RegisterState R} {n d H : ℕ}
    (h : BernsteinIndexExecution.Loaded L.index p n d H) {r : R} (hr : r ∉ Set.range L.index) :
    (BernsteinIndexExecution.result L.index p H).bank r = p.bank r :=
  BernsteinIndexExecution.result_preservesOutside h r (fun f he => hr ⟨f, he.symm⟩)

/-- The outgoing field address has the exact objective, coefficient, or RHS tag and indices. -/
theorem result_outputs {L : Layout R} {s : RegisterState R} {columnCount ordinal B H : ℕ}
    (h : Loaded L s columnCount ordinal B H) : Outputs L (result L s H) (words columnCount ordinal) := by
  obtain ⟨_, _, hrow, hcol, htag⟩ := prepared_values L.address s h.input
  have ho := prepared_constraint h.input
  by_cases hb : ordinal < columnCount
  · have hh : ¬ 0 ≤ (prepared L.address s).bank (L.address .offset) :=
      fun hp => (not_le_of_gt hb) (ho.mp hp)
    exact ⟨by simpa [result, words, hb, hh] using htag,
      by simpa [result, words, hb, hh] using hrow,
      by simpa [result, words, hb, hh] using hcol⟩
  · have hle := Nat.le_of_not_gt hb
    have hh := ho.mpr hle
    let p := prepared L.address s
    let q := BernsteinIndexExecution.result L.index p H
    have hi := index_loaded h hle
    have hql : q.bank (L.address .row) = ((ordinal - columnCount) / (columnCount + 1) : ℕ) := by
      simpa only [q, BernsteinIndexExecution.quotient, L.row_eq] using BernsteinIndexExecution.result_quotient hi
    have hqr : q.bank (L.address .column) = ((ordinal - columnCount) % (columnCount + 1) : ℕ) := by
      simpa only [q, BernsteinIndexExecution.remainder, L.column_eq] using BernsteinIndexExecution.result_remainder hi
    have hkeep (c : Cell) (hc : c ∉ [.offset, .stride, .row, .column, .tag]) :
        q.bank (L.address c) = s.bank (L.address c) := by
      have hr := L.other (c := c) (by simp at hc; tauto) (by simp at hc; tauto)
        (by simp at hc; tauto) (by simp at hc; tauto)
      exact (after_index_preserves hi hr).trans (flat_preserved L s hc)
    have ht := tagged_value L.address q hqr ((hkeep .columnCount (by decide)).trans h.input.variables_eq)
      ((hkeep .zero (by decide)).trans h.input.zero_eq) ((hkeep .one (by decide)).trans h.input.one_eq)
      ((hkeep .two (by decide)).trans h.input.two_eq) (Nat.mod_lt _ (Nat.succ_pos _))
    have htq := (tagged_preserves L.address q _ (L.address.injective.ne (by decide : Cell.row ≠ .columnOffset))
      (L.address.injective.ne (by decide : Cell.row ≠ .tag))).trans hql
    have htr := (tagged_preserves L.address q _ (L.address.injective.ne (by decide : Cell.column ≠ .columnOffset))
      (L.address.injective.ne (by decide : Cell.column ≠ .tag))).trans hqr
    exact ⟨by simpa [result, constraintResult, words, hb, hh, q, p] using ht,
      by simpa [result, constraintResult, words, hb, hh, q, p] using htq,
      by simpa [result, constraintResult, words, hb, hh, q, p] using htr⟩

/-- The same address obeys the serializer's input bounds and selects exactly its field value. -/
theorem result_flatEntry {L : Layout R} {s : RegisterState R} {B H : ℕ} (lp : EncodedRationalLP)
    (i : Fin (lp.numVariables + lp.numConstraints * (lp.numVariables + 1)))
    (h : Loaded L s lp.numVariables i.val B H) :
    let w := words lp.numVariables i.val
    Outputs L (result L s H) w ∧ w.Within lp.numVariables lp.numConstraints ∧ w.value lp = lp.flatEntry i :=
  ⟨result_outputs h, words_within i.isLt, words_value lp i⟩

theorem result_preserves {L : Layout R} {s : RegisterState R} {columnCount ordinal B H : ℕ}
    (h : Loaded L s columnCount ordinal B H) {r : R}
    (hr : r ∉ [L.address .offset, L.address .stride, L.address .row, L.address .column, L.address .tag,
      L.address .columnOffset]) (hi : r ∉ Set.range L.index) : (result L s H).bank r = s.bank r := by
  have hprep : (prepared L.address s).bank r = s.bank r := by
    apply prepared_preserves
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢
    tauto
  simp only [result]
  split
  · rename_i hg
    have hIndex := index_loaded h ((prepared_constraint h.input).mp hg)
    have htag := tagged_preserves L.address (BernsteinIndexExecution.result L.index (prepared L.address s) H)
      r (by simp at hr; tauto) (by simp at hr; tauto)
    exact htag.trans ((after_index_preserves hIndex hi).trans hprep)
  · exact hprep


/-- The flat decoder writes only these address cells and restores the used
Euclidean scratch cells. Its incoming canonical width and literals are retained. -/
def Layout.writes (L : Layout R) : List R :=
  [L.address .offset, L.address .stride, L.address .row, L.address .column, L.address .tag,
    L.address .columnOffset] ++ BernsteinIndexExecution.resetFields.map L.index

theorem result_preserves_unwritten {L : Layout R} {s : RegisterState R} {columnCount ordinal B H : ℕ}
    (h : Loaded L s columnCount ordinal B H) {r : R} (hr : r ∉ L.writes) :
    (result L s H).bank r = s.bank r := by
  have hCells : r ∉ [L.address .offset, L.address .stride, L.address .row, L.address .column,
      L.address .tag, L.address .columnOffset] := fun hm => hr (List.mem_append_left _ hm)
  have hReset : r ∉ BernsteinIndexExecution.resetFields.map L.index := fun hm => hr (List.mem_append_right _ hm)
  have hprep : (prepared L.address s).bank r = s.bank r := by
    apply prepared_preserves
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hCells ⊢
    tauto
  have other (c : Cell) (hc : c ∈ [.offset, .stride, .row, .column, .tag, .columnOffset]) : r ≠ L.address c :=
    fun he => hCells (he.symm ▸ List.mem_map_of_mem (f := L.address) hc)
  simp only [result]
  split
  · rename_i hg
    have index := index_loaded h ((prepared_constraint h.input).mp hg)
    have hi := BernsteinIndexExecution.result_preserves index r
      (fun f hf he => hReset (List.mem_map.mpr ⟨f, hf, he.symm⟩))
      (by simpa only [BernsteinIndexExecution.quotient, L.row_eq] using other .row (by decide))
      (by simpa only [BernsteinIndexExecution.remainder, L.column_eq] using other .column (by decide))
    have htag := tagged_preserves L.address (BernsteinIndexExecution.result L.index (prepared L.address s) H)
      r (other .columnOffset (by decide)) (other .tag (by decide))
    exact htag.trans (hi.trans hprep)
  · exact hprep

/-- The original counter and variable-count words survive the decoding. -/
theorem result_retains_inputs {L : Layout R} {s : RegisterState R} {columnCount ordinal B H : ℕ}
    (h : Loaded L s columnCount ordinal B H) : Inputs L.address (result L s H) columnCount ordinal := by
  have keep (c : Cell) (hc : c ∉ [.offset, .stride, .row, .column, .tag, .columnOffset]) :
      (result L s H).bank (L.address c) = s.bank (L.address c) := by
    have ho := L.other (c := c) (by simp at hc; tauto) (by simp at hc; tauto)
      (by simp at hc; tauto) (by simp at hc; tauto)
    exact result_preserves h (by simpa [L.address.injective.eq_iff] using hc) ho
  exact ⟨(keep .ordinal (by decide)).trans h.input.ordinal_eq, (keep .columnCount (by decide)).trans h.input.variables_eq,
    (keep .zero (by decide)).trans h.input.zero_eq, (keep .one (by decide)).trans h.input.one_eq,
    (keep .two (by decide)).trans h.input.two_eq⟩

theorem result_fits {L : Layout R} {s : RegisterState R} {columnCount ordinal B H : ℕ}
    (h : Loaded L s columnCount ordinal B H) : BankFits (tagHeight H) (result L s H) := by
  simp only [result]
  split
  · rename_i hg
    have hw := BernsteinIndexExecution.result_width (index_loaded h ((prepared_constraint h.input).mp hg))
    exact tag_fits L.address _ ⟨hw.1, hw.2⟩
  · exact (prepare_fits L.address s h.fits).mono
      (h.enough.trans ((le_listHeight 2 H).trans (le_listHeight 1 _)))

private def constraintRoutine (solver : KhachiyanBinarySolver) (L : Layout R) : Routine (Alphabet solver R) :=
  (BernsteinIndexExecution.routine solver L.index).followedBy (tagRoutine solver L.address)

private def branchRoutine (solver : KhachiyanBinarySolver) (L : Layout R) : Routine (Alphabet solver R) :=
  NonnegativeGuard.routine (constraintRoutine solver L) (slot (L.address .offset)) (Equiv.refl Bool)

/-- The objective branch stops after preparation and the constraint branch executes one Euclidean call. -/
def decoderRoutine (solver : KhachiyanBinarySolver) (L : Layout R) : Routine (Alphabet solver R) :=
  (routine solver (prepareCode L.address)).followedBy (branchRoutine solver L)

def decoderTime (solver : KhachiyanBinarySolver) (B H : ℕ) : ℕ :=
  prepareTime solver B + (BernsteinIndexExecution.budget solver H + tagTime solver H + 3)

private def constraintInTime (solver : KhachiyanBinarySolver) (L : Layout R) {p : RegisterState R} {n d H : ℕ}
    (h : BernsteinIndexExecution.Loaded L.index p n d H) :
    (constraintRoutine solver L).Runs (memory solver p) (memory solver (constraintResult L p H))
      (BernsteinIndexExecution.budget solver H + tagTime solver H) :=
  let hw := BernsteinIndexExecution.result_width h
  Routine.followedByInTime _ _ (BernsteinIndexExecution.inTime solver L.index h)
    (tagInTime solver L.address _ ⟨hw.1, hw.2⟩)

def decoderInTime (solver : KhachiyanBinarySolver) (L : Layout R) (s : RegisterState R)
    {columnCount ordinal B H : ℕ} (h : Loaded L s columnCount ordinal B H) :
    (decoderRoutine solver L).Runs (memory solver s) (memory solver (result L s H)) (decoderTime solver B H) := by
  let p := prepared L.address s
  have run := NonnegativeGuard.inTime (constraintRoutine solver L) (slot (L.address .offset)) (Equiv.refl Bool)
    (q := p.bank (L.address .offset)) (by simp [p])
    (fun hp => constraintInTime solver L (index_loaded h ((prepared_constraint h.input).mp hp)))
  have hr : (branchRoutine solver L).Runs (memory solver p) (memory solver (result L s H))
      (BernsteinIndexExecution.budget solver H + tagTime solver H + 3) := by
    change (branchRoutine solver L).Runs (memory solver p)
      (memory solver (if 0 ≤ p.bank (L.address .offset) then constraintResult L p H else p)) _
    by_cases hg : 0 ≤ p.bank (L.address .offset) <;> simpa [branchRoutine, hg] using run
  exact Routine.followedByInTime _ _ (prepareInTime solver L.address s h.fits) hr

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPFlatField
