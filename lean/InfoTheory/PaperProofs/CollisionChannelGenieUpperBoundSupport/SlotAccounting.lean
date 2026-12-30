import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.ScanBranchAccounting

/-! Pathwise accounting for an entire count-two scan and its fresh step. -/

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- The three kinds of old cell inspected during a slot, with the measures
of the piece and its remainder for a conditional Poisson cell. -/
inductive SlotAccountingCell where
  | singleton
  | atLeastOne (piece remainder : ℝ≥0)
  | atLeastTwo (piece remainder : ℝ≥0)

def SlotAccountingCell.before : SlotAccountingCell → PotentialState
  | .singleton => .singletonCell
  | .atLeastOne a b => .oneCell ((a : ℝ) + b) (add_nonneg a.property b.property)
  | .atLeastTwo a b => .twoCell ((a : ℝ) + b) (add_nonneg a.property b.property)

/-- The potential-bearing cells created by the report. A known singleton
contributes one singleton whether it is in the piece or the remainder. -/
def SlotAccountingCell.replacement (cell : SlotAccountingCell) (counter count : ℕ) :
    PotentialState :=
  match cell with
  | .singleton => .singletonCell
  | .atLeastOne a b => gOnePotentialReplacement a b a.property b.property counter count
  | .atLeastTwo a b => gTwoPotentialReplacement a b a.property b.property counter count

def SlotAccountingCell.countGains (cell : SlotAccountingCell) (c : ℝ)
    (ψ₁ ψ₂ : ℝ → ℝ) : CountBranchGain × CountBranchGain :=
  match cell with
  | .singleton => (⟨0, 0, 0⟩, ⟨0, 0, 0⟩)
  | .atLeastOne a b => gOneCountGains c ψ₁ ψ₂ a b
  | .atLeastTwo a b => (gTwoCountGain c ψ₁ ψ₂ a b, gTwoCountGain c ψ₁ ψ₂ a b)

private theorem SlotAccountingCell.replacement_gain (cell : SlotAccountingCell)
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (counter count : ℕ) :
    (cell.replacement counter count).potential c ψ₁ ψ₂ - cell.before.potential c ψ₁ ψ₂ =
      (cell.countGains c ψ₁ ψ₂).1.active 0 (counter, count) +
        (cell.countGains c ψ₁ ψ₂).2.active 1 (counter, count) := by
  cases cell with
  | singleton =>
    simp [SlotAccountingCell.replacement, SlotAccountingCell.before, SlotAccountingCell.countGains,
      CountBranchGain.active]
  | atLeastOne a b =>
    simpa [SlotAccountingCell.replacement, SlotAccountingCell.before, SlotAccountingCell.countGains,
      PotentialState.potential_append] using
      gOne_potential_gain PotentialState.empty a b a.property b.property c ψ₁ ψ₂ counter count
  | atLeastTwo a b =>
    simpa [SlotAccountingCell.replacement, SlotAccountingCell.before, SlotAccountingCell.countGains,
      PotentialState.potential_append] using
      gTwo_potential_gain PotentialState.empty a b a.property b.property c ψ₁ ψ₂ counter count

private theorem SlotAccountingCell.replacement_singleton (cell : SlotAccountingCell) :
    0 < (cell.replacement 0 1).knownSingletons := by
  cases cell <;> simp [SlotAccountingCell.replacement, gOnePotentialReplacement,
    gTwoPotentialReplacement, PotentialState.singletonCell, PotentialState.append, PotentialState.oneCell]

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- The observed count and the corresponding old cell in the accounting. -/
structure SlotAccountingPiece (ν : Measure Ω) where
  observation : OperationalCountObservation ν
  cell : SlotAccountingCell

/-- The original potential contributions of the inspected-cell list. -/
def slotOldPotential : List (SlotAccountingPiece ν) → PotentialState
  | [] => .empty
  | p :: ps => p.cell.before.append (slotOldPotential ps)

/-- Apply the report replacements up to the absorbing collision counter.
Every cell in the uninspected suffix keeps its original contribution. -/
def slotPotentialReplay (ω : Ω) : List (SlotAccountingPiece ν) → ℕ → ℕ × PotentialState
  | [], counter => (counter, .empty)
  | p :: ps, counter =>
    if 2 ≤ counter then (2, slotOldPotential (p :: ps))
    else
      let count := p.observation.count ω
      let rest := slotPotentialReplay ω ps (min (counter + count) 2)
      (rest.1, (p.cell.replacement counter count).append rest.2)

private theorem slotPotentialReplay_counter_mono (ω : Ω) (ps : List (SlotAccountingPiece ν))
    (k : ℕ) (hk : k ≤ 2) : k ≤ (slotPotentialReplay ω ps k).1 := by
  induction ps generalizing k with
  | nil => exact le_rfl
  | cons p ps ih =>
    by_cases hstop : 2 ≤ k
    · simpa only [slotPotentialReplay, ite_eq_left hstop] using hk
    · simp only [slotPotentialReplay, ite_eq_right hstop]
      exact (le_min (Nat.le_add_right _ _) hk).trans (ih _ (min_le_right _ _))

/-- Even when the replay stops early, its terminal count is the capped
total of the planned old-piece counts. -/
theorem slotPotentialReplay_counter_eq (ω : Ω) (ps : List (SlotAccountingPiece ν))
    (k : ℕ) (hk : k ≤ 2) :
    (slotPotentialReplay ω ps k).1 =
      min (k + (ps.map fun p => p.observation.count ω).sum) 2 := by
  induction ps generalizing k with
  | nil => simpa [slotPotentialReplay] using (min_eq_left hk).symm
  | cons p ps ih =>
    by_cases hstop : 2 ≤ k
    · simp only [slotPotentialReplay, ite_eq_left hstop]
      omega
    · simp only [slotPotentialReplay, ite_eq_right hstop, List.map_cons, List.sum_cons]
      rw [ih _ (min_le_right _ _)]
      omega

/-- A count-one prefix that starts from zero contains at least one known
singleton. This is the tracked packet available for a fresh-step delivery. -/
theorem slotPotentialReplay_has_singleton (ω : Ω) (ps : List (SlotAccountingPiece ν))
    (h : (slotPotentialReplay ω ps 0).1 = 1) :
    0 < (slotPotentialReplay ω ps 0).2.knownSingletons := by
  induction ps with
  | nil => simp [slotPotentialReplay] at h
  | cons p ps ih =>
    have hcontinue : ¬ 2 ≤ (0 : ℕ) := by decide
    simp only [slotPotentialReplay, ite_eq_right hcontinue, zero_add] at h ⊢
    have hle := slotPotentialReplay_counter_mono ω ps (min (p.observation.count ω) 2) (min_le_right _ _)
    rw [h] at hle
    have hm : p.observation.count ω ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with hn | hn
    · simp only [hn, Nat.zero_min] at h ⊢
      exact (ih h).trans_le (Nat.le_add_left _ _)
    · rw [hn]
      exact (p.cell.replacement_singleton).trans_le (Nat.le_add_right _ _)

private theorem observedCountScan_at_collision
    (obs : List (OperationalCountObservation ν)) (ω : Ω) (counter : Ω → ℕ) (gain : Ω → ℝ)
    (hcounter : counter ω = 2) :
    let out := observedCountScan obs counter gain
    out.1 ω = 2 ∧ out.2 ω = gain ω := by
  induction obs generalizing counter gain with
  | nil => exact ⟨hcounter, rfl⟩
  | cons o os ih =>
    have hnext : observedCountAdvance counter o.count ω = 2 := by
      simp only [observedCountAdvance, hcounter]
      omega
    obtain ⟨hk, hg⟩ := ih (observedCountAdvance counter o.count)
      (fun x => gain x + observedStepGain o.step (counter x, o.count x)) hnext
    exact ⟨hk, hg.trans (by simp [hcounter, observedStepGain, CountBranchGain.active])⟩

/-- The pathwise replacement scan reproduces the counter and the prefix
gain used by the product-count drift calculation. -/
theorem slotPotentialReplay_agrees (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (ω : Ω)
    (ps : List (SlotAccountingPiece ν)) (counter : Ω → ℕ) (gain : Ω → ℝ)
    (hk : counter ω ≤ 2)
    (hbranches : ∀ p ∈ ps, (p.observation.step.atZero, p.observation.step.atOne) =
      p.cell.countGains c ψ₁ ψ₂) :
    let out := observedCountScan (ps.map SlotAccountingPiece.observation) counter gain
    let actual := slotPotentialReplay ω ps (counter ω)
    actual.1 = out.1 ω ∧
      actual.2.potential c ψ₁ ψ₂ - (slotOldPotential ps).potential c ψ₁ ψ₂ = out.2 ω - gain ω := by
  induction ps generalizing counter gain with
  | nil => exact ⟨rfl, by simp [slotPotentialReplay, slotOldPotential, observedCountScan]⟩
  | cons p ps ih =>
    by_cases hstop : 2 ≤ counter ω
    · have he : counter ω = 2 := le_antisymm hk hstop
      obtain ⟨hout, hgain⟩ := observedCountScan_at_collision ((p :: ps).map SlotAccountingPiece.observation)
        ω counter gain he
      simp only [slotPotentialReplay, ite_eq_left hstop]
      exact ⟨hout.symm, by rw [hgain]; ring⟩
    · let next := observedCountAdvance counter p.observation.count
      let acc := fun x => gain x + observedStepGain p.observation.step (counter x, p.observation.count x)
      obtain ⟨hout, htail⟩ := ih next acc (min_le_right _ _)
        (fun q hq => hbranches q (List.mem_cons_of_mem _ hq))
      have hp := hbranches p List.mem_cons_self
      have hlocal := p.cell.replacement_gain c ψ₁ ψ₂ (counter ω) (p.observation.count ω)
      have hstep : observedStepGain p.observation.step (counter ω, p.observation.count ω) =
          (p.cell.countGains c ψ₁ ψ₂).1.active 0 (counter ω, p.observation.count ω) +
            (p.cell.countGains c ψ₁ ψ₂).2.active 1 (counter ω, p.observation.count ω) := by
        unfold observedStepGain
        rw [← hp]
      simp only [List.map_cons, observedCountScan, slotPotentialReplay, ite_eq_right hstop, slotOldPotential]
      refine ⟨hout, ?_⟩
      rw [PotentialState.potential_append, PotentialState.potential_append]
      change _ = (observedCountScan (ps.map SlotAccountingPiece.observation) next acc).2 ω - gain ω
      change (slotPotentialReplay ω ps (next ω)).2.potential c ψ₁ ψ₂ -
        (slotOldPotential ps).potential c ψ₁ ψ₂ =
          (observedCountScan (ps.map SlotAccountingPiece.observation) next acc).2 ω -
            (gain ω + observedStepGain p.observation.step (counter ω, p.observation.count ω)) at htail
      change _ + (slotPotentialReplay ω ps (next ω)).2.potential c ψ₁ ψ₂ - _ = _
      linarith only [hlocal, hstep, htail]

/-- Remove the tracked known singleton from the old cells just before
applying the fresh-step rule. Other potential contributions are untouched. -/
def slotUntrackedPotential (state : PotentialState) (counter : ℕ) : PotentialState :=
  if counter = 1 then {state with knownSingletons := state.knownSingletons - 1} else state

private theorem slotUntrackedPotential_split (state : PotentialState) (counter : ℕ)
    (h : counter = 1 → 0 < state.knownSingletons)
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    ((slotUntrackedPotential state counter).append (freshPotentialBefore counter)).potential c ψ₁ ψ₂ =
      state.potential c ψ₁ ψ₂ := by
  by_cases hc : counter = 1
  · have hn : 1 ≤ state.knownSingletons := h hc
    simp only [slotUntrackedPotential, freshPotentialBefore, ite_eq_left hc]
    rw [PotentialState.potential_append, PotentialState.potential_singletonCell]
    simp only [PotentialState.potential, Nat.cast_sub hn, Nat.cast_one]
    ring
  · simp [slotUntrackedPotential, freshPotentialBefore, hc, PotentialState.potential_append]

def slotPotentialBefore (untouched : PotentialState) (ps : List (SlotAccountingPiece ν)) : PotentialState :=
  untouched.append (slotOldPotential ps)

/-- The new potential on untouched cells, old cells updated by the scan,
and the fresh slice. At count one the fresh rule handles the tracked
singleton together with the fresh slice. -/
def slotPotentialAfter (untouched : PotentialState) (ps : List (SlotAccountingPiece ν))
    (x : ℝ≥0) (freshCount : Ω → ℕ) (ω : Ω) : PotentialState :=
  let state := slotPotentialReplay ω ps 0
  (untouched.append (slotUntrackedPotential state.2 state.1)).append
    (freshPotentialAfter x state.1 (freshCount ω))

def slotAccountingSuccesses (ps : List (SlotAccountingPiece ν)) (freshCount : Ω → ℕ) (ω : Ω) : ℝ :=
  freshSuccesses (slotPotentialReplay ω ps 0).1 (freshCount ω)

/-- A success occurs exactly when the planned old pieces and the fresh
slice contain one transmitting packet in total. -/
theorem slot_accounting_successes_eq_total (ps : List (SlotAccountingPiece ν))
    (freshCount : Ω → ℕ) (ω : Ω) :
    slotAccountingSuccesses ps freshCount ω =
      if (ps.map fun p => p.observation.count ω).sum + freshCount ω = 1 then 1 else 0 := by
  unfold slotAccountingSuccesses freshSuccesses
  rw [slotPotentialReplay_counter_eq ω ps 0 (by decide), zero_add]
  have he : (min (ps.map fun p => p.observation.count ω).sum 2 = 0 ∧ freshCount ω = 1) ∨
      (min (ps.map fun p => p.observation.count ω).sum 2 = 1 ∧ freshCount ω = 0) ↔
        (ps.map fun p => p.observation.count ω).sum + freshCount ω = 1 := by omega
  simp only [he]

/-- The slot success plus the total potential change is exactly the gain
computed by the observed old-count scan and the independent fresh step. -/
theorem slot_accounting_gain
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (untouched : PotentialState) (ps : List (SlotAccountingPiece ν))
    (x : ℝ≥0) (freshCount : Ω → ℕ) (ω : Ω)
    (hbranches : ∀ p ∈ ps, (p.observation.step.atZero, p.observation.step.atOne) =
      p.cell.countGains c ψ₁ ψ₂) :
    let out := observedCountScan (ps.map SlotAccountingPiece.observation) (fun _ => 0) (fun _ => 0)
    slotAccountingSuccesses ps freshCount ω +
      (slotPotentialAfter untouched ps x freshCount ω).potential c ψ₁ ψ₂ -
      (slotPotentialBefore untouched ps).potential c ψ₁ ψ₂ =
      out.2 ω + freshGainAt c ψ₁ ψ₂ x (out.1 ω, freshCount ω) := by
  let state := slotPotentialReplay ω ps 0
  let rest := untouched.append (slotUntrackedPotential state.2 state.1)
  obtain ⟨hcounter, hprefix⟩ := slotPotentialReplay_agrees c ψ₁ ψ₂ ω ps (fun _ => 0) (fun _ => 0)
    (by decide) hbranches
  have hsplit : (rest.append (freshPotentialBefore state.1)).potential c ψ₁ ψ₂ =
      untouched.potential c ψ₁ ψ₂ + state.2.potential c ψ₁ ψ₂ := by
    have h := slotUntrackedPotential_split state.2 state.1 (slotPotentialReplay_has_singleton ω ps) c ψ₁ ψ₂
    dsimp only [rest]
    simp only [PotentialState.potential_append] at h ⊢
    linarith only [h]
  have hfinish := fresh_potential_gain rest x c ψ₁ ψ₂ state.1 (freshCount ω)
  rw [hsplit] at hfinish
  dsimp only [slotAccountingSuccesses, slotPotentialAfter, slotPotentialBefore]
  rw [← hcounter, PotentialState.potential_append untouched (slotOldPotential ps)]
  change _ + (rest.append (freshPotentialAfter x state.1 (freshCount ω))).potential c ψ₁ ψ₂ - _ = _
  linarith only [hprefix, hfinish]

/-- Comparing the actual endpoint potentials and success with their
pathwise replay suffices to supply the gain identity on a conditioned
history atom. -/
theorem operationalSlotGain_eq_slot_accounting
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (untouched : PotentialState) (ps : List (SlotAccountingPiece ν))
    (x : ℝ≥0) (freshCount : Ω → ℕ) (J Ψ : ℕ → Ω → ℝ) (t : ℕ)
    (hbranches : ∀ p ∈ ps, (p.observation.step.atZero, p.observation.step.atOne) =
      p.cell.countGains c ψ₁ ψ₂)
    (hbefore : Ψ t =ᵐ[ν] fun _ => (slotPotentialBefore untouched ps).potential c ψ₁ ψ₂)
    (hafter : Ψ (t + 1) =ᵐ[ν] fun ω => (slotPotentialAfter untouched ps x freshCount ω).potential c ψ₁ ψ₂)
    (hsuccess : (fun ω => J (t + 1) ω - J t ω) =ᵐ[ν] fun ω =>
      if (ps.map fun p => p.observation.count ω).sum + freshCount ω = 1 then 1 else 0) :
    let out := observedCountScan (ps.map SlotAccountingPiece.observation) (fun _ => 0) (fun _ => 0)
    operationalSlotGain J Ψ t =ᵐ[ν] fun ω => out.2 ω + freshGainAt c ψ₁ ψ₂ x (out.1 ω, freshCount ω) := by
  filter_upwards [hbefore, hafter, hsuccess] with ω hb ha hs
  unfold operationalSlotGain
  rw [hb, ha, hs, ← slot_accounting_successes_eq_total ps freshCount ω]
  linarith only [slot_accounting_gain c ψ₁ ψ₂ untouched ps x freshCount ω hbranches]

open Lean Elab Command in
run_cmd do
  for name in [``slotPotentialReplay_counter_eq, ``slotPotentialReplay_has_singleton,
      ``slotPotentialReplay_agrees, ``slot_accounting_successes_eq_total,
      ``slot_accounting_gain, ``operationalSlotGain_eq_slot_accounting] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
