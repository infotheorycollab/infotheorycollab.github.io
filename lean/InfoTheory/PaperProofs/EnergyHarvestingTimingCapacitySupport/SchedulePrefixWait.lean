import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleArrival

/-! The visited bits of a finite schedule prefix determine all its capped waits. -/

noncomputable section

open Classical

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private def admissiblePrefixWait {N : ℕ} (B : Fin N → Bool) (g : Fin (N + 1)) (t : ℕ) : Prop :=
  (g : ℕ) ≤ t ∧ (t = N + 1 ∨ ∃ j : Fin N, B j = true ∧ t = j.val + 1)

private theorem admissiblePrefixWait_exists {N : ℕ} (B : Fin N → Bool) (g : Fin (N + 1)) :
    ∃ t, admissiblePrefixWait B g t := ⟨N + 1, g.isLt.le, Or.inl rfl⟩

/-- Decode a visit prefix into first attempts below the cutoff, supplying a
terminal attempt when there is no available visited slot in the prefix. -/
def decodeVisitPrefix {N : ℕ} (B : Fin N → Bool) (g : Fin (N + 1)) : ℕ :=
  if g.val = 0 then 0 else Nat.find (admissiblePrefixWait_exists B g)

namespace Continuation

/-- The positive visit decisions of the finite prefix of an infinite schedule. -/
def visitPrefix (C : Continuation 0) (N : ℕ) (j : Fin N) : Bool :=
  decide (∃ k, C.s (k + 1) = j.val + 1)

private theorem firstAttempt_le_visited (C : Continuation 0) {g j k : ℕ}
    (hg : 1 ≤ g) (hgj : g ≤ j) (hj : C.s (k + 1) = j) : C.firstAttempt g ≤ j := by
  obtain ⟨l, hlo, _, hSend⟩ := C.exists_edge_firstAttempt hg
  have hlt : l < k + 1 := C.strictMono.lt_iff_lt.mp (by omega : C.s l < C.s (k + 1))
  rw [hSend, ← hj]
  exact C.strictMono.monotone (by omega)

/-- The profile decoder reproduces each capped first attempt of the actual
schedule. The zero-arrival coordinate is constant across all schedules. -/
theorem decodeVisitPrefix_eq (C : Continuation 0) (N : ℕ) (g : Fin (N + 1)) :
    decodeVisitPrefix (C.visitPrefix N) g =
      if g.val = 0 then 0 else min (C.firstAttempt g.val) (N + 1) := by
  unfold decodeVisitPrefix
  split_ifs with hg
  · rfl
  let B := C.visitPrefix N
  let h := admissiblePrefixWait_exists B g
  let t := min (C.firstAttempt g.val) (N + 1)
  change Nat.find h = t
  have hgPos : 1 ≤ g.val := by omega
  have hT : admissiblePrefixWait B g t := by
    refine ⟨le_min (C.firstAttempt_ge g.val) g.isLt.le, ?_⟩
    by_cases hEarly : C.firstAttempt g.val ≤ N
    · have hSend := C.firstAttempt_ge g.val
      let j : Fin N := ⟨C.firstAttempt g.val - 1, by omega⟩
      have hj : j.val + 1 = C.firstAttempt g.val := by dsimp only [j]; omega
      obtain ⟨k, _, _, hk⟩ := C.exists_edge_firstAttempt hgPos
      exact Or.inr ⟨j, decide_eq_true ⟨k, hk.symm.trans hj.symm⟩,
        (min_eq_left (hEarly.trans (Nat.le_succ N))).trans hj.symm⟩
    · exact Or.inl (min_eq_right (by omega))
  refine le_antisymm (Nat.find_min' h hT) ?_
  obtain ⟨hG, hSlot⟩ := Nat.find_spec h
  rcases hSlot with hEnd | ⟨j, hj, ht⟩
  · rw [hEnd]
    exact min_le_right _ _
  · have hj' : ∃ k, C.s (k + 1) = j.val + 1 := of_decide_eq_true hj
    obtain ⟨k, hk⟩ := hj'
    rw [ht]
    exact (min_le_left _ _).trans (C.firstAttempt_le_visited hgPos (ht ▸ hG) hk)

end Continuation

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``Continuation.decodeVisitPrefix_eq
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "Continuation.decodeVisitPrefix_eq depends on disallowed axioms: {extra}"
